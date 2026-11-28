#!/usr/bin/env python3
"""Run clean against the pinned Arena corpus or a pinned Lean release."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tarfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".clean-cache"
LEAN = "leanprover/lean4:v4.35.0"
LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ARENA_URL = "https://arena.lean-lang.org/round/2026-09/lean-arena-tests.tar.gz"
ARENA_SHA = "98a69742b538296c5f413d0527dfeef8c4d1815fe64b12c8623cd33de63bee0d"


def checked(args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def arena_files(profile):
    archive = CACHE / "arena-2026-09.tar.gz"
    if archive.exists():
        data = archive.read_bytes()
    else:
        with urlopen(ARENA_URL, timeout=45) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != ARENA_SHA:
        raise ValueError("Arena archive SHA-256 does not match")
    if not archive.exists():
        archive.with_suffix(".tmp").write_bytes(data)
        archive.with_suffix(".tmp").replace(archive)
    directory = CACHE / "arena-2026-09"
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        files = sorted(tar.getmembers(), key=lambda m: m.name)
        if len(files) != 193:
            raise ValueError("expected all 193 Arena cases")
        for member in files:
            path = Path(member.name)
            if (
                not member.isfile() or path.is_absolute() or ".." in path.parts
                or path.suffix != ".ndjson" or path.parts[0] not in ("good", "bad")
            ):
                raise ValueError(f"unexpected Arena member {member.name}")
            is_perf = path.parts[1] == "perf"
            if (profile == "arena" and is_perf) or (profile == "perf" and not is_perf):
                continue
            dest = directory / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(member) as source:
                dest.write_bytes(source.read())
            yield str(path), dest, int(path.parts[0] == "bad")


def lean_tools():
    prefix = Path(checked(["elan", "run", LEAN, "lean", "--print-prefix"],
                          text=True, capture_output=True).stdout.strip())
    lean = prefix / "bin" / "lean"
    version = checked([lean, "--version"], text=True, capture_output=True).stdout
    if LEAN_COMMIT not in version:
        raise ValueError(f"unexpected Lean build: {version}")
    env = dict(os.environ, LEAN_SYSROOT=str(lean.parent.parent))
    env.pop("LEAN_PATH", None)
    env["PATH"] = f"{lean.parent}:{env['PATH']}"
    return lean.parent, env


def export(dest, command, env, cwd=None):
    if dest.exists():
        with dest.open("rb") as cached:
            try:
                meta = json.loads(cached.readline())["meta"]
                if meta["lean"]["githash"] == LEAN_COMMIT and meta["format"]["version"] == "3.1.0":
                    return
            except (ValueError, KeyError, TypeError):
                pass
    temp = dest.with_suffix(".tmp")
    with temp.open("wb") as output:
        checked(command, env=env, cwd=cwd, stdout=output)
    temp.replace(dest)


def lean_files(bin_dir, env, profile):
    directory = CACHE / "lean-4.35.0"
    directory.mkdir(exist_ok=True)
    if profile == "mathlib":
        repo = directory / "mathlib"
        if not repo.exists():
            checked(["git", "clone", "--depth", "1", "--branch", "v4.35.0",
                     "https://github.com/leanprover-community/mathlib4.git", repo])
        if checked(["git", "rev-parse", "HEAD"], cwd=repo, text=True,
                   capture_output=True).stdout.strip() != MATHLIB:
            raise ValueError("unexpected Mathlib revision")
        checked([bin_dir / "lake", "exe", "cache", "get"], cwd=repo, env=env)
        checked([bin_dir / "lake", "build", "Mathlib"], cwd=repo, env=env)
        dest = directory / "Mathlib.ndjson"
        export(dest, [bin_dir / "lake", "env", bin_dir / "leanexport", "Mathlib"], env, repo)
        yield "Mathlib", dest, 0
        return
    utf8 = "_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.assemble₄._proof_3"
    char_succ = "_private.Init.Data.Char.Ordinal.0.Char.succ?_eq._proof_1_9"
    char_ordinal = "_private.Init.Data.Char.Ordinal.0.Char.ofOrdinal_ordinal._proof_1_5"
    http_name = "_private.Std.Http.Data.Headers.Name.0.Std.Http.Header.Name.contentLength._proof_1"
    http_date = "_private.Std.Http.Data.Headers.Name.0.Std.Http.Header.Name.ifModifiedSince._proof_1"
    for label, args in [
        ("Nat.add", ["Init.Prelude", "--", "Nat.add"]),
        ("Eq.rec", ["Init.Prelude", "--", "Eq.rec"]),
        ("Int16.toBitVec_abs", ["Init", "--", "Int16.toBitVec_abs"]),
        ("Int64.toBitVec_div", ["Init", "--", "Int64.toBitVec_div"]),
        ("Int32.zero_div", ["Init", "--", "Int32.zero_div"]),
        ("Rat.maybeNormalize.congr_simp", ["Std", "--", "Rat.maybeNormalize.congr_simp"]),
        ("Rat.neg_normalize", ["Init", "--", "Rat.neg_normalize"]),
        ("Rat.add_assoc", ["Init", "--", "Rat.add_assoc"]),
        ("Rat.mul_assoc", ["Init", "--", "Rat.mul_assoc"]),
        ("well-founded-partial-extrinsic", ["Init", "--", "WellFounded.partialExtrinsicFix₃_eq_partialExtrinsicFix"]),
        ("Array.extract_append", ["Init", "--", "Array.extract_append"]),
        ("bvdecide-blastAdd-go", ["Std", "--", "Std.Tactic.BVDecide.BVExpr.bitblast.blastAdd.go._unary"]),
        ("bvdecide-blastAdd-go-eq", ["Std", "--", "Std.Tactic.BVDecide.BVExpr.bitblast.blastAdd.go._unary.eq_def"]),
        ("bvdecide-blastAdd-go-denote", ["Std", "--",
         "Std.Tactic.BVDecide.BVExpr.bitblast.blastAdd.go_denote_eq._unary"]),
        ("bvdecide-blastUdiv-remainder", ["Std", "--",
         "Std.Tactic.BVDecide.BVExpr.bitblast.blastUdiv.denote_blastDivSubtractShift_r"]),
        ("bvdecide-cache-insert", ["Std", "--", "Std.Tactic.BVDecide.BVExpr.Cache.Inv_insert"]),
        ("utf8DecodeChar-assemble4-proof3", ["Init", "--", utf8]),
        ("char-succ-ordinal", ["Init", "--", char_succ]),
        ("char-ofOrdinal-ordinal", ["Init", "--", char_ordinal]),
        ("http-content-length", ["Std", "--", http_name]),
        ("http-if-modified-since", ["Std", "--", http_date]),
        ("Init", ["Init"]),
        ("Std", ["Std"]),
    ]:
        dest = directory / f"{label}.ndjson"
        export(dest, [bin_dir / "leanexport", *args], env)
        yield label, dest, 0


def verdict(command, limit, env=None):
    try:
        run = subprocess.run(command, timeout=limit, capture_output=True, text=True,
                             errors="replace", env=env)
        return run.returncode, (run.stderr or run.stdout).strip().splitlines()[:3]
    except subprocess.TimeoutExpired:
        return "timeout", []


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    checkers = parser.add_mutually_exclusive_group(required=True)
    checkers.add_argument("--clean", type=Path)
    checkers.add_argument("--official", action="store_true",
                          help="run the pinned Lean checker on the Arena corpus")
    parser.add_argument("--profile", choices=["arena", "perf", "lean", "mathlib"], default="arena")
    parser.add_argument("--timeout", type=float)
    parser.add_argument("--jobs", type=int, default=1, help="number of cases to check concurrently")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    profile = args.profile
    differential = profile in ("lean", "mathlib")
    if args.official and differential:
        parser.error("--official requires the arena or perf profile")
    CACHE.mkdir(exist_ok=True)
    timeout = args.timeout or (3600 if differential else 120)
    if differential or args.official:
        bins, env = lean_tools()
        official = [bins / "leanchecker", "--from-export"]
    command, check_env, name = ((official, env, "official") if args.official
                                else ([args.clean.resolve()], None, "clean"))
    if differential:
        cases = lean_files(bins, env, profile)
    else:
        cases = arena_files(profile)
    def verify(case):
        label, dest, expected = case
        oracle, detail = verdict([*official, dest], timeout, env) if differential else (expected, [])
        status, diagnostic = verdict([*command, dest], timeout, check_env)
        if oracle != expected:
            result = "oracle failure"
        elif status == expected:
            result = "pass"
        else:
            result = {0: "false acceptance", 1: "false rejection", 2: "unsupported",
                      "timeout": "timeout"}.get(status, "process error")
        return label, result, expected, status, oracle, diagnostic + detail

    def report(results):
        counts = Counter()
        for label, result, expected, status, oracle, detail in results:
            counts[result] += 1
            if result != "pass":
                print(f"{label}: {result} (expected {expected}, {name} {status}, oracle {oracle})",
                      *detail, sep="\n  ", flush=True)
            elif differential:
                print(f"{label}: pass", flush=True)
        return counts

    if args.jobs == 1:
        counts = report(map(verify, cases))
    else:
        cases = sorted(cases, key=lambda case: case[0] not in {"Init", "Std"})
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            pending = [workers.submit(verify, case) for case in cases]
            counts = report(job.result() for job in as_completed(pending))
    print(dict(sorted(counts.items())))
    return 0 if counts and counts["pass"] == counts.total() else 1


if __name__ == "__main__":
    raise SystemExit(main())
