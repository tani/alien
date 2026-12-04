"""Replay a published Lean Kernel Arena results.json against local exports."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def run_case(checker, inputs, case):
    name = Path(case["name"])
    path = inputs / name.parent / (name.name + ".ndjson")
    if not path.is_file() and case["outcome"] in ("accept", "reject"):
        group = "good" if case["outcome"] == "accept" else "bad"
        path = path.parent / group / path.name
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    if digest != case["sha256"]:
        raise ValueError(f"input SHA-256 mismatch for {path}")

    expected = {"accept": (0,), "reject": (1,), "either": (0, 1)}[case["outcome"]]
    try:
        result = subprocess.run(
            [checker, "-j", "1", path],
            env={**os.environ, "GC_THREADS": "0"},
            capture_output=True,
            timeout=case.get("timeout"),
        )
    except subprocess.TimeoutExpired:
        return False, "timeout"
    if result.returncode not in expected:
        sys.stderr.buffer.write(result.stderr)
        return False, f"exit {result.returncode}, expected {expected}"
    return True, "accepted" if result.returncode == 0 else "rejected"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path, help="published results.json")
    parser.add_argument("inputs", type=Path, help="Arena's _build/tests directory")
    parser.add_argument("--checker", type=Path, default=Path("build/clean"))
    args = parser.parse_args()
    checker = args.checker.resolve(strict=True)
    tests = json.loads(args.manifest.read_text())["tests"]
    passed = 0
    for case in tests:
        start = time.monotonic()
        try:
            ok, verdict = run_case(checker, args.inputs, case)
        except (OSError, ValueError) as error:
            ok, verdict = False, str(error)
        passed += ok
        print("PASS" if ok else "FAIL", case["name"], verdict,
              f"{time.monotonic() - start:.2f}s", flush=True)
    print(f"{passed}/{len(tests)} Arena cases passed")
    return int(not tests or passed != len(tests))


if __name__ == "__main__":
    sys.exit(main())
