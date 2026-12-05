#!/usr/bin/env python3
"""Smoke-test the executable's Lean Kernel Arena process contract."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests" / "fixtures"
CHECKER = Path(os.environ.get("ALIEN_BIN", ROOT / "build" / "alien")).resolve()


class ArenaCLITest(unittest.TestCase):
    """Exercise public exit statuses and their stable diagnostic prefixes."""

    def run_cli(self, *args: str | Path) -> subprocess.CompletedProcess[str]:
        """Run the real checker without invoking a shell or splitting paths."""
        return subprocess.run(
            [os.fspath(CHECKER), *(os.fspath(arg) for arg in args)],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )

    def assert_result(
        self, result: subprocess.CompletedProcess[str], status: int, diagnostic: str | None = None
    ) -> None:
        """Require STATUS and, when given, a line beginning with DIAGNOSTIC."""
        details = f"stdout:\n{result.stdout}\nstderr:\n{result.stderr}"
        self.assertEqual(result.returncode, status, details)
        if diagnostic is not None:
            lines = result.stderr.splitlines()
            self.assertTrue(any(line.startswith(diagnostic) for line in lines), details)

    def test_accepts_path_containing_spaces(self) -> None:
        """An accepting checked-in fixture is valid at an absolute spaced path."""
        with tempfile.TemporaryDirectory(prefix="alien arena ") as directory:
            spaced = Path(directory) / "accepting export.ndjson"
            shutil.copyfile(FIXTURES / "proof-arguments.ndjson", spaced)
            self.assert_result(self.run_cli(spaced), 0)

    def test_rejects_invalid_declaration(self) -> None:
        """A checked-in bad declaration is rejected, not declined or fatal."""
        result = self.run_cli(FIXTURES / "proof-arguments-bad.ndjson")
        self.assert_result(result, 1, "error: ProofArgs.witness:")

    def test_rejects_loose_bvar_in_definition_value(self) -> None:
        """The official loose bound variable export is rejected by declaration name."""
        result = self.run_cli(FIXTURES / "loose-bvar-value.ndjson")
        self.assert_result(result, 1, "error: f:")

    def test_rejects_loose_bvar_after_skipping_definition(self) -> None:
        """Skipping the bad definition must not crash its later checked reduction."""
        result = self.run_cli("--skip", "1", FIXTURES / "loose-bvar-value.ndjson")
        self.assert_result(result, 1, "error: T:")

    def test_accepts_loose_bvar_value_with_restored_lambda(self) -> None:
        """The official inductive declaration accepts the intended identity function."""
        source = FIXTURES / "loose-bvar-value.ndjson"
        records = [json.loads(line) for line in source.read_text(encoding="utf-8").splitlines()]
        definition_index = next(
            index for index, record in enumerate(records)
            if record.get("def", {}).get("name") == 1
        )
        expression_id = 1 + max(record["ie"] for record in records if "ie" in record)
        records.insert(definition_index, {
            "ie": expression_id,
            "lam": {"binderInfo": "default", "body": 2, "name": 3, "type": 0},
        })
        records[definition_index + 1]["def"]["value"] = expression_id
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "restored-lambda.ndjson"
            path.write_text(
                "\n".join(json.dumps(record, separators=(",", ":")) for record in records) + "\n",
                encoding="utf-8",
            )
            result = self.run_cli(path)
        self.assert_result(result, 0)

    def test_declines_unsupported_format_version(self) -> None:
        """A well-formed future format version produces a typed decline."""
        source = FIXTURES / "proof-arguments.ndjson"
        metadata = json.loads(source.read_text(encoding="utf-8").splitlines()[0])
        metadata["meta"]["format"]["version"] = "99.0.0"
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "unsupported.ndjson"
            path.write_text(json.dumps(metadata, separators=(",", ":")) + "\n", encoding="utf-8")
            result = self.run_cli(path)
        self.assert_result(result, 2, "declined:")
        self.assertIn("unsupported format version", result.stderr)

    def test_reports_malformed_format_version_as_fatal(self) -> None:
        """A non-string version is malformed input, not an unsupported export."""
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "malformed.ndjson"
            path.write_text('{"meta":{"format":{"version":99}}}\n', encoding="utf-8")
            result = self.run_cli(path)
        self.assert_result(result, 3, "fatal:")

    def test_usage_has_its_own_status(self) -> None:
        """Invalid invocations are usage errors rather than checker declines."""
        valid = FIXTURES / "proof-arguments.ndjson"
        for args in ((), (valid, valid), ("--profile-mode", "invalid", valid)):
            with self.subTest(args=args):
                self.assert_result(self.run_cli(*args), 64, "usage: alien")


if __name__ == "__main__":
    unittest.main()
