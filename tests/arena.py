"""Replay a published Lean Kernel Arena results.json against local exports."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


EXPECTED = {"accept": (0,), "reject": (1,), "either": (0, 1)}
BUNDLE_DIRS = {"accept": "good", "reject": "bad"}
BUNDLE_SIZE_LIMIT = 10 * 1024 * 1024


def input_path(inputs, case, bundle):
    name = Path(case["name"] + ".ndjson")
    group = BUNDLE_DIRS.get(case["outcome"])
    if bundle:
        return inputs / group / name
    path = inputs / name
    if not path.is_file() and group:
        # Locally built families of tests can have a per-group directory.
        return path.parent / group / path.name
    return path


def run_case(checker, inputs, case, bundle):
    path = input_path(inputs, case, bundle)
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    if digest != case["sha256"]:
        raise ValueError(f"input SHA-256 mismatch for {path}")

    expected = EXPECTED[case["outcome"]]
    try:
        result = subprocess.run(
            [checker, path],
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
    parser.add_argument("inputs", type=Path, help="Arena's _build/tests directory or extracted bundle")
    parser.add_argument("--checker", type=Path, default=Path("build/clean"))
    parser.add_argument("--bundle", action="store_true", help="run the published test tarball's cases")
    args = parser.parse_args()
    checker = args.checker.resolve(strict=True)
    tests = json.loads(args.manifest.read_text())["tests"]
    if args.bundle:
        bundled = [
            case for case in tests
            if case["outcome"] in BUNDLE_DIRS and case["size"] <= BUNDLE_SIZE_LIMIT
        ]
        print(f"{len(bundled)} bundled tests ({len(tests) - len(bundled)} outside the bundle)", flush=True)
        tests = bundled
    passed = 0
    for case in tests:
        start = time.monotonic()
        try:
            ok, verdict = run_case(checker, args.inputs, case, args.bundle)
        except (OSError, ValueError) as error:
            ok, verdict = False, str(error)
        passed += ok
        print("PASS" if ok else "FAIL", case["name"], verdict,
              f"{time.monotonic() - start:.2f}s", flush=True)
    print(f"{passed}/{len(tests)} Arena cases passed")
    return int(not tests or passed != len(tests))


if __name__ == "__main__":
    sys.exit(main())
