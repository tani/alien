"""Replay a published Lean Kernel Arena round against local exports."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import time


# The official downloadable archive contains accept/reject inputs up to 10 MiB.
ARCHIVE_SIZE_LIMIT = 10 * 1024 * 1024
EXPECTED_EXITS = {"accept": (0,), "reject": (1,), "either": (0, 1)}


def archive_name(case):
    group = "good" if case["outcome"] == "accept" else "bad"
    return f"{group}/{case['name']}.ndjson"


def downloadable_cases(tests):
    return [case for case in tests
            if case["outcome"] in ("accept", "reject")
            and case["size"] <= ARCHIVE_SIZE_LIMIT]


def archive_members(archive, cases):
    expected = {archive_name(case) for case in cases}
    if len(expected) != len(cases):
        raise ValueError("duplicate downloadable case names in manifest")
    members = {}
    for member in archive.getmembers():
        if member.name not in expected:
            continue
        if member.name in members:
            raise ValueError(f"duplicate archive input: {member.name}")
        if not member.isfile():
            raise ValueError(f"archive input is not a regular file: {member.name}")
        members[member.name] = member
    missing = expected - members.keys()
    if missing:
        raise ValueError("archive is missing expected inputs: " + ", ".join(sorted(missing)))
    return members


def execute_case(checker, path, case):
    expected = EXPECTED_EXITS[case["outcome"]]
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
    return execute_case(checker, path, case)


def run_archive_case(checker, archive, staging, members, index, case):
    name = archive_name(case)
    member = members[name]
    if member.size != case["size"]:
        raise ValueError(f"input size mismatch for {name}")
    source = archive.extractfile(member)
    if source is None:
        raise ValueError(f"cannot read archive input: {name}")
    path = staging / f"{index}.ndjson"
    digest = hashlib.sha256()
    size = 0
    with source, path.open("xb") as output:
        while chunk := source.read(1024 * 1024):
            size += len(chunk)
            digest.update(chunk)
            output.write(chunk)
    if size != member.size:
        raise ValueError(f"truncated archive input: {name}")
    if digest.hexdigest() != case["sha256"]:
        raise ValueError(f"input SHA-256 mismatch for {name}")
    return execute_case(checker, path, case)


def replay(checker, cases, inputs, archive=None, staging=None, members=None):
    passed = 0
    for index, case in enumerate(cases):
        start = time.monotonic()
        try:
            if archive is None:
                ok, verdict = run_case(checker, inputs, case)
            else:
                ok, verdict = run_archive_case(
                    checker, archive, staging, members, index, case)
        except (OSError, ValueError) as error:
            ok, verdict = False, str(error)
        passed += ok
        print("PASS" if ok else "FAIL", case["name"], verdict,
              f"{time.monotonic() - start:.2f}s", flush=True)
    print(f"{passed}/{len(cases)} Arena cases passed")
    return int(not cases or passed != len(cases))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path, help="published results.json")
    parser.add_argument("inputs", type=Path, nargs="?",
                        help="Arena's _build/tests directory")
    parser.add_argument("--tarball", type=Path,
                        help="official test archive; omit INPUTS and replay every "
                             "downloadable accept/reject case (up to 10 MiB)")
    parser.add_argument("--checker", type=Path, default=Path("build/alien"))
    args = parser.parse_args()
    if (args.inputs is None) == (args.tarball is None):
        parser.error("specify exactly one of INPUTS and --tarball")
    checker = args.checker.resolve(strict=True)
    cases = json.loads(args.manifest.read_text())["tests"]
    if args.tarball is not None:
        cases = downloadable_cases(cases)
        print(f"Selected {len(cases)} official downloadable accept/reject cases")
        with tarfile.open(args.tarball, "r:gz") as archive, \
                tempfile.TemporaryDirectory(prefix="alien-arena-") as directory:
            members = archive_members(archive, cases)
            return replay(checker, cases, None, archive, Path(directory), members)
    return replay(checker, cases, args.inputs)


if __name__ == "__main__":
    sys.exit(main())
