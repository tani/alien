"""End-to-end tests of the saved Alien executable with the Lean 4.36.0 toolchain."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest


ALIEN = Path(__file__).resolve().parents[1] / "build" / "alien"


class ProjectBuild(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="alien build ")
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name)
        self.scratch = self.project / "temp files"
        self.scratch.mkdir()
        self.env = dict(os.environ, TMPDIR=str(self.scratch))

    def write(self, path, contents):
        path = self.project / path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents, encoding="utf-8")

    def command(self, *args, status=0, cwd=None):
        proc = subprocess.run(args, cwd=cwd or self.project, env=self.env, timeout=180,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        self.assertEqual(proc.returncode, status, proc.stdout)
        self.assertFalse(list(self.scratch.glob("alien-build-*")), proc.stdout)
        return proc.stdout

    def build(self, *args, **options):
        return self.command(ALIEN, "build", *args, **options)

    def test_executable_dependency_and_rebuild(self):
        self.write("support/lakefile.toml", """
name = "support"
[[lean_lib]]
name = "Support"
""")
        self.write("support/Support.lean", 'def greeting := "first"\n')
        self.write("lakefile.toml", """
name = "app"
defaultTargets = ["hello"]
[[require]]
name = "support"
path = "support"
[[lean_exe]]
name = "hello"
root = "Main"
""")
        self.write("Main.lean", "import Support\ndef main : IO Unit := IO.println greeting\n")
        exe = self.project / ".lake/build/bin/hello"
        out = self.build()
        self.assertIn("exporting 2 module", out)
        self.assertIn("0 failed", out)
        self.assertEqual(self.command(exe).strip(), "first")
        before = exe.stat().st_mtime_ns
        self.command("lake", "build", "--no-build")
        self.assertIn("0 failed", self.build("--no-build"))
        self.assertEqual(before, exe.stat().st_mtime_ns)
        self.write("support/Support.lean", 'def greeting := "second"\n')
        self.assertIn("0 failed", self.build("hello"))
        self.assertEqual(self.command(exe).strip(), "second")

    def test_lean_config_selection_and_errors(self):
        self.write("lakefile.lean", """import Lake
open Lake DSL
package sample where
  srcDir := "src"
@[default_target]
lean_lib Good
lean_lib Broken
""")
        self.write("src/Good.lean", """module
private def hidden : Nat := 7
public theorem result : 3 + 4 = 7 := by decide
""")
        self.write("src/Broken.lean", 'def bad : Nat := "oops"\n')
        out = self.build("-d", self.project, "+Good:olean", cwd=self.project.parent)
        self.assertIn("2 declaration roots", out)
        self.assertIn("0 failed", out)
        self.assertTrue((self.project / ".lake/build/lib/lean/Good.olean.private").is_file())
        self.assertIn("0 failed", self.build("src/Good.lean", "Good:elabArts"))
        self.assertNotIn("alien: exporting", self.build("+Missing", status=1))
        self.assertNotIn("alien: exporting", self.build("Broken", status=1))
        self.assertIn("0 failed", self.build())

    def test_alien_rejects_reserved_operation_after_lake_success(self):
        self.write("lakefile.toml", """
name = "sample"
defaultTargets = ["Bad"]
[[lean_lib]]
name = "Bad"
""")
        # Well-typed axioms in an empty prelude, but not the literal family Alien requires.
        self.write("Bad.lean", "prelude\naxiom Nat : Type\naxiom Nat.add : Nat → Nat → Nat\n")
        self.command("lake", "build")
        out = self.build("--no-build", status=1)
        self.assertIn("error: Nat.add:", out)
        self.assertIn("1 failed", out)

    def test_independent_entry_points(self):
        self.write("lakefile.toml", """
name = "two"
defaultTargets = ["one", "two"]
[[lean_exe]]
name = "one"
root = "One"
[[lean_exe]]
name = "two"
root = "Two"
""")
        for name in ["One", "Two"]:
            self.write(name + ".lean", f'def main : IO Unit := IO.println "{name}"\n')
        out = self.build()
        self.assertEqual(out.count("0 failed"), 2, out)
        for name in ["One", "Two"]:
            self.assertEqual(self.command(".lake/build/bin/" + name.lower()).strip(), name)


if __name__ == "__main__":
    unittest.main()
