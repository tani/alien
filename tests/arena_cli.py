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

    def run_variant(self, source, transform, *args):
        """Run a mutation of an issue reproducer without changing the checked-in export."""
        rows = [json.loads(line) for line in (FIXTURES / source).read_text(encoding="utf-8").splitlines()]
        transform(rows)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / source
            path.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows), encoding="utf-8")
            return self.run_cli(*args, path)

    def test_forged_add(self):
        """Reject the projection at its definition, even without the subsequent false claim."""
        path = FIXTURES / "forged-add.ndjson"
        for args in ((), ("--limit", "3")):
            self.assert_result(self.run_cli(*args, path), 1, "error: Nat.add: invalid defining equations")

    def test_forged_add_via_helper(self):
        """The candidate mentions both arguments, but its helper discards the second."""
        def indirect(rows):
            index = next(i for i, r in enumerate(rows) if "def" in r)
            rows[index:index] = [
                {"in": 22, "str": {"pre": 0, "str": "helper"}},
                {"def": dict(rows[index]["def"], name=22, all=[22])},
                {"ie": 91, "const": {"name": 22, "us": []}},
                {"ie": 92, "app": {"fn": 91, "arg": 12}},
                {"ie": 93, "app": {"fn": 92, "arg": 5}},
                {"ie": 94, "lam": {"binderInfo": "default", "name": 20, "type": 1, "body": 93}},
                {"ie": 95, "lam": {"binderInfo": "default", "name": 4, "type": 1, "body": 94}},
            ]
            rows[index + 7]["def"]["value"] = 95

        result = self.run_variant("forged-add.ndjson", indirect)
        self.assert_result(result, 1, "error: Nat.add: invalid defining equations")

    def test_ordinary_projection(self):
        """An ordinary projection can ignore the second argument and validate the same claim."""
        def rename(rows):
            next(r for r in rows if r.get("in") == 19)["str"]["str"] = "first"

        self.assert_result(self.run_variant("forged-add.ndjson", rename), 0)

    def test_unrecognized_division(self):
        """An unrecognized Nat.div must compute by its body, including on literals."""
        def projection(rows, expected):
            next(r for r in rows if r.get("in") == 19)["str"]["str"] = "div"
            by_id = {r["ie"]: r for r in rows if "ie" in r}
            by_id[85]["natVal"] = str(expected)
            by_id[87]["app"]["arg"] = 85

        source = "forged-add.ndjson"
        self.assert_result(self.run_variant(source, lambda rows: projection(rows, 1)), 0)
        self.assert_result(self.run_variant(source, lambda rows: projection(rows, 0)), 1, "error: claim:")

    def test_recursive_add(self):
        """Accept an independent implementation by Nat.rec and compute a large literal by folding."""
        def repair(rows):
            index = next(i for i, r in enumerate(rows) if "def" in r)
            # fun x y => Nat.rec (fun _ => Nat) x (fun _ ih => Nat.succ ih) y
            def lam(body):
                return {"lam": {"binderInfo": "default", "name": 4, "type": 1, "body": body}}

            def app(fn, arg):
                return {"app": {"fn": fn, "arg": arg}}

            nodes = [
                {"const": {"name": 5, "us": [1]}}, lam(1), app(11, 5), lam(93), lam(94),
                app(91, 92), app(96, 12), app(97, 95), app(98, 5), lam(99), lam(100),
            ]
            rows[index]["def"]["value"] = 101
            rows[index:index] = [dict(node, ie=i) for i, node in enumerate(nodes, 91)]
            # Eq.refl (Nat.add 1 n) : Nat.add 1 n = n+1
            by_id = {r["ie"]: r for r in rows if "ie" in r}
            by_id[82]["natVal"] = str(2**64)
            by_id[85]["natVal"] = str(2**64 + 1)
            by_id[87]["app"]["arg"] = 85

        def batched(rows):
            repair(rows)
            # Cross the batch threshold and keep the large equality in the worker.
            for i in range(100, 8300):
                rows.append({"in": i, "num": {"pre": 0, "i": i}})
                rows.append({"axiom": {"isUnsafe": False, "levelParams": [], "name": i, "type": 0}})

        for transform in (repair, batched):
            self.assert_result(self.run_variant("forged-add.ndjson", transform), 0)

    def test_bad_constructor_parameter(self):
        """The constructor must retain its own binder domain through elimination."""
        source = "box-parameter-bad.ndjson"
        self.assert_result(self.run_cli(FIXTURES / source), 1, "error: Box:")

        def repair(rows):
            next(r for r in rows if r.get("ie") == 30)["forallE"]["type"] = 0

        self.assert_result(self.run_variant(source, repair), 0)

    def test_erased_nested_argument(self):
        """Sum2.pair uses only its second parameter. The erased first argument must still typecheck."""
        source = "nested-recursor-bad.ndjson"
        self.assert_result(self.run_cli(FIXTURES / source), 1, "error: T: unknown constant 'T.rec'")

        def replace_first(rows, name):
            next(r for r in rows if r.get("ie") == 89)["const"] = {"name": name, "us": []}

        # Nat.zero is visible but ill-typed here. Nat is a valid argument.
        self.assert_result(self.run_variant(source, lambda rows: replace_first(rows, 9)), 1, "error: T:")
        self.assert_result(self.run_variant(source, lambda rows: replace_first(rows, 7)), 0)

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
