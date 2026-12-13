/-
Alien build driver for Lean 4.36.0. The CLI adapter uses Lake's own option
parser, including its private definitions. Keep version-specific code here.
-/
module
import all Lake.CLI.Main
import Lake.CLI.Build
import Lake
import LeanExport.Basic

open Lake

namespace Alien

/-- Preserve the exact paths Lake selected, including split and cached artifacts. -/
def importParts (a : ModuleOutputArtifacts) : Lean.ImportArtifacts :=
  let paths := fun (xs : Array (Option Artifact)) => xs.filterMap (·.map (·.path))
  let oleans := paths #[some a.olean, a.oleanServer?, a.oleanPrivate?]
  let ir := paths #[a.irSig?, a.ir?]
  .ofArrays (if ir.isEmpty then #[oleans] else #[oleans, ir])

abbrev Modules := Lean.NameMap Lean.ImportArtifacts

/-- Read the store after the requested jobs finish, including dynamically discovered imports. -/
def buildModules (specs : Array BuildSpec) : FetchM (Job Modules) := do
  let targets ← buildSpecs specs
  targets.mapM fun _ => do
    let mut modules : Modules := {}
    for ⟨key, job⟩ in ← getThe BuildStore do
      match key, job with
      | .packageModuleFacet _ name facet, job =>
        if h : facet = Module.elabArtsFacet then
          let job : Job ModuleOutputArtifacts := cast (by simp [BuildData, h]) job
          let some arts ← job.wait? | error s!"missing elaboration artifacts for {name}"
          if modules.contains name then error s!"ambiguous module {name} in build"
          modules := modules.insert name (importParts arts)
      | _, _ => pure ()
    return modules

/-- Include private declarations of the selected modules. LeanExport follows dependencies. -/
def dump (env : Lean.Environment) (imports : Array Lean.Import) (file : System.FilePath) : IO Unit := do
  let mut roots := #[]
  for i in imports do
    let some idx := env.getModuleIdx? i.module | throw <| IO.userError s!"missing module {i.module}"
    roots := roots ++ env.header.moduleData[idx.toNat]!.constNames
  IO.eprintln s!"alien: exporting {imports.size} module(s), {roots.size} declaration roots"
  IO.FS.withFile file .write fun h => do
    IO.withStdout (IO.FS.Stream.ofHandle h) <| LeanExport.dumpEnv env (some roots.toList)
    h.flush

/--
Independent executables can each declare `main`. Try one shared environment first.
If importing the union fails, split it into disjoint groups. A failed singleton
import is always an error. Never retry or ignore a failed export or checker verdict.
-/
partial def exportGroups (mods : Modules) (imports : Array Lean.Import)
    (dir : System.FilePath) (offset : Nat := 0) : IO Unit := do
  let env ← try
    Lean.importModules imports {} (arts := mods)
  catch e =>
    if imports.size ≤ 1 then throw e
    let mid := imports.size / 2
    exportGroups mods (imports.extract 0 mid) dir offset
    exportGroups mods (imports.extract mid imports.size) dir (offset + mid)
    return
  dump env imports (dir / s!"{offset}.ndjson")

/-- Retain Lake's package selection for output mappings. -/
def outputPackage (ws : Workspace) (opts : LakeOptions) : CliM (Option Package) := do
  match opts.outputsFile?, opts.package? with
  | some _, some pkg => return some (← parsePackageSpec ws pkg)
  | some _, none => return some ws.root
  | none, some _ => error "`--package` requires `-o`"
  | none, none => return none

def build (dir : System.FilePath) : CliM PUnit := do
  processOptions lakeOption
  let opts ← getThe LakeOptions
  let ws ← loadWorkspace (← opts.mkLoadConfig)
  let specs ← parseTargetSpecs ws (← takeArgs)
  if specs.isEmpty && !opts.allowEmpty then
    logWarning "no targets specified and no default targets configured"
    if opts.failLv ≤ .warning then exit 1
  for spec in specs do
    unless spec.buildable do throw <| .invalidBuildTarget spec.info.key.toSimpleString
  let cfg := opts.mkBuildConfig (out := .stdout) (outputsPackage? := ← outputPackage ws opts)
  let modules ← ws.runBuild (buildModules specs) cfg
  Lean.initSearchPath ws.lakeEnv.lean.sysroot ws.augmentedLeanPath
  let imports := modules.toList.toArray.map fun (name, _) => {module := name : Lean.Import}
  exportGroups modules imports dir

end Alien

public def main (args : List String) : IO UInt32 := do
  let dir :: args := args | throw (IO.userError "missing export directory")
  (Alien.build dir).run args
