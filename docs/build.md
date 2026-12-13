# Building Lean projects with Alien

## What runs today

The first implementation follows the [slean B1 plan](https://github.com/vjeux/slean/blob/main/PLAN.md)
of using the reference frontend per file. It keeps the official kernel
enabled. Alien has an independent veto after the build. This adds work,
including when nothing needs recompiling.

Use the official Lean 4.36.0 toolchain on Linux. Run the command in the
project directory so that elan reads the project's `lean-toolchain`.
The executable embeds [Build.lean](../src/cli/Build.lean) and runs it with
the selected `lean` and that installation's Lake shared library. It uses
the [Lake CLI implementation](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Main.lean)
for option parsing, including private APIs that can change with Lean releases.

1. Lake loads the workspace, resolves default or explicit build targets and
   runs its build graph. The project retains its usual build directories,
   trace files, executable names and native artifacts.
2. After the requested jobs succeed, the driver collects the module
   elaboration jobs in that graph. It uses the actual artifact paths,
   including the private parts of split modules. It does not scan the
   output directory, which may contain stale targets.
3. The driver imports those modules together. Independent programs may
   both define `main`. If a group cannot be imported, it is divided into
   smaller groups until each imports successfully or a single module fails.
   Every group must pass. Export and checker failures are final.
4. The official [LeanExport](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanExport/Basic.lean)
   library exports the selected modules' constant names and their transitive
   declaration dependencies. The Common Lisp kernel checks each NDJSON
   export in a fresh environment. A nonzero exit from either phase fails
   the build. Temporary files live under `TMPDIR` and are removed on return.

## Feature inventory

Before this command, Alien accepted NDJSON files and had no project build
path. The table separates the implemented integration from features that
a standalone toolchain would have to provide.

| Build step | Available through `alien build` | Remaining work in Alien |
| --- | --- | --- |
| Project configuration | Lake reads TOML, Lean DSL, package options and manifests | Independent configuration evaluator and dependency resolver |
| Target resolution | Lake handles default targets, packages, libraries, executables, modules, paths and facets | Independent target graph and custom job execution |
| Scheduling | Lake handles parallel jobs, traces, cached artifacts and invalidation | Resident workers and declaration-level invalidation |
| Module import | Official reader loads the selected artifacts and imported modules | Direct binary reader, persistent environment and extension replay |
| Frontend | Official Lean handles parsing, macros, notation, elaboration, type class search, tactics and diagnostics | Replacement implementations of these stages and the metaprogram runtime |
| Kernel | Lean checks during elaboration. Alien checks exported declarations afterwards | Live `addDecl` integration, kernel queries, error parity and rollback |
| Code generation | Lean and Lake emit module data, editor data, IR, C, objects, libraries and executables | Independent serializers, compiler and linker driver |
| Validation | Fresh Alien check of each build, including cache hits | Reuse of verified declarations with dependency and toolchain tracking |

## Limits

- The command assumes a trusted workspace, like `lake build`. Configuration,
  build scripts and plugins may execute arbitrary code. There is no sandbox.
- Validation covers LeanExport's logical declarations. It excludes unsafe
  implementations, native code, metaprogram effects and the correctness of
  serialization. Axioms and `sorry` have the same policy as in Alien's file
  checker. Targets without elaboration jobs have no Lean declarations to check.
- Lake may have written artifacts before Alien reports a rejection. A
  subsequent `alien build` checks cached artifacts again. A plain `lake build`
  does not consult Alien's verdict.
- Export and replay require temporary disk space and memory proportional
  to the declaration closure. This implementation has no persistent Alien
  cache and makes no speedup claim. The existing Mathlib benchmarks measure
  only the NDJSON checker.
