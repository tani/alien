# Alien

Alien takes its name from ILEAN, short for **Independent Lean Kernel**.
It is written in Common Lisp and checks Lean 4 declarations from
`leanexport` NDJSON using normalization by evaluation.

It has checked the complete Lean 4.36.0 Mathlib export, including all
721,845 declaration groups (739,167 constants) without failures, as well
as Init and Std exports.

## Quick start

Use SBCL 2.6.4 and the Lean 4.36.0 toolchain with `leanexport` (NDJSON
format 3.1.0). On Linux, `nix develop` provides the pinned build and test
tools on x86-64 and ARM64.

```sh
elan run --install leanprover/lean4:v4.36.0 leanexport Init > Init.ndjson
sbcl --dynamic-space-size 16GB --control-stack-size 64MB
```

```lisp
(require :asdf)
(asdf:load-asd (truename "alien.asd"))
(asdf:load-system :alien)
(alien:check "Init.ndjson")
```

`alien:check` returns `T` if the export is accepted and `NIL` if it is rejected.
It prints diagnostics, progress, and a summary to `*error-output*`. Use
`(describe 'alien:check)` for details. ASDF compiles the system on first load
and reuses the compiled files afterwards.

```sh
make build
build/alien Init.ndjson
```

The CLI requires an input filename. It exits `0` for acceptance, `1` for
rejection, or `2` if it declines to check an unsupported export or runs out
of resources. A malformed invocation exits `64`; fatal input or checker
errors use other nonzero statuses.

## Experimental file-backed imports

On Linux x86-64 and AArch64, Alien reserves an unnamed temporary file for
exports of at least 64 MiB. It backs the first import block with a shared
mapping, up to the input size rounded down to 64 KiB or 6 GiB, whichever
is smaller. The worker drops the mapping's resident pages at the start of
each batch and every 8,192 declarations. Later reads fault the data back
in, including any memo updates. The kernel can reclaim the file cache
under memory pressure. The active worker and indexes still use RAM.

Set `TMPDIR` to a writable directory on a local disk if the default
temporary directory is on tmpfs. Look for `file-backed import arena` on
stderr to confirm the reservation. On tmpfs, ramfs, unsupported filesystems
or insufficient space the checker uses its ordinary in-memory arena.
There is no persistent cache. The mapping releases its file on process exit
or when the REPL destroys the arena. This experiment depends on the pinned
SBCL arena layout and can increase disk traffic and checking time.

### Mathlib measurements

The [Linux ARM64 comparison](https://github.com/tani/alien/actions/runs/49101369240/job/151040077666)
used the same Neoverse-V3 core and Arena export for all three runs.
Both Alien builds checked 721,845 declaration groups (739,167 constants)
with zero failures. The import mapping covered 6,326,124,544 bytes.
The figures include startup, import and checking, with `perf stat -e instructions:u`
and `/usr/bin/time -v`. Each build ran once, with file-backed Alien first.

| Checker | User instructions (billions) | Peak RSS | Wall time | Major faults |
| --- | ---: | ---: | ---: | ---: |
| [File-backed Alien](https://github.com/tani/alien/commit/a278c66f010b361b5f73c98d4ff1223d9d4995cd) | 298.947 | 12.33 GiB | 358.34 s | 56,284 |
| [In-memory Alien](https://github.com/tani/alien/commit/92945503cb5a5b665a3be22d947c8a9c2448ca4f) | 299.596 | 14.60 GiB | 109.64 s | 8,696 |
| nano-lean 0.4.7, one thread, cache disabled | 338.125 | 4.98 GiB | 86.73 s | 26 |

Peak RSS fell by 2.27 GiB (15.6%). The file-backed run took 3.27 times as
long and recorded 232,411,248 filesystem output blocks. The temporary
file has a bounded size, but memo updates can dirty the same pages
repeatedly. Use this branch where memory pressure justifies the I/O.
RSS excludes file cache pages that the process has unmapped, and it does
not impose an upper bound on system memory use.

The [x86-64 job](https://github.com/tani/alien/actions/runs/49101369240/job/151040077729)
also checked the full export with zero failures in both runs. Its hardware
instruction counter was unavailable. With the default runner limits, peak
RSS was 12.49 GiB and wall time was 556.56 s. With a systemd cgroup
configured for `MemoryMax=12G` and `MemorySwapMax=0`, peak RSS was
11.51 GiB and wall time was 776.93 s. Major faults rose from 9,486 to
668,183. Both RSS measurements come from GNU time.

## Native Nat reduction

The checker verifies the defining equations of `Nat.add`, `sub`, `mul`,
`pow`, `beq`, `ble`, `shiftLeft` and `shiftRight` on fresh variables before
enabling their literal reductions. Right shift requires verified division.
A reserved operation that fails its equation check is rejected. When
`--only` or `--skip` leaves a prerequisite unchecked, dependent operations
are typechecked without enabling the corresponding shortcut.

For `div`, `mod`, `gcd`, `land`, `lor` and `xor`, the checker recognizes the
fuel-based and well-founded implementations from Lean 4.36.0 and 4.29.1
by SHA-256 of their computational dependency graphs. These fingerprints
are trusted data. Unknown graphs and right shifts without verified division
use ordinary reduction, which can be very expensive for large literals.

To inspect the fingerprints of a trusted export offline, run
`sbcl --dynamic-space-size 16GB --script tools/primitive-digests.lisp Init.ndjson`.
The tool only prints digests. Review the definitions and their dependencies
before adding any new fingerprint to `src/inductive/primitive.lisp`.

## Checking Mathlib

From the Alien checkout, download the matching Mathlib release and its
compiled modules, then export and check it.

```sh
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git
(cd mathlib4 && lake exe cache get)
(cd mathlib4 && lake env leanexport Mathlib) > Mathlib.ndjson
build/alien Mathlib.ndjson
```

## Single-core benchmark before file-backed imports

[Alien `22dfec4`][optimized] verified all 721,845 declaration groups
(739,167 constants) in the [Lean Kernel Arena Mathlib export][arena-mathlib].
The [paired run][paired] used one core of an Arm Neoverse-N2 on Linux ARM64
with SBCL 2.6.4. Each checker ran once on the same file and core. The command
`perf stat -e instructions:u` counted user instructions for startup, import
and checking, including the small `setpriv` and `env` wrappers used to run
the checkers as the unprivileged runner user. nano-lean used its release
PGO script and ran with caching disabled and one thread for each phase.

| Checker | Instructions (billions) | Wall time | Peak RSS |
| --- | ---: | ---: | ---: |
| Alien `22dfec4` | 299.565 | 189.90 s | 14.35 GiB |
| [Alien `cc41e88`][baseline] | 324.051 | 148.17 s | 12.32 GiB |
| [nano-lean 0.4.7][nano-release] | 337.113 | 103.09 s | 5.03 GiB |

Alien retired 7.56% fewer instructions than `cc41e88` and 11.14% fewer than
nano-lean. Wall time increased by about 42 s over the previous Alien run.
The runner recorded 183,404 major page faults for the optimized binary
and 283 for the baseline. The margin below 300 billion instructions was
0.435 billion in this run. Counts can vary across builds and hosts.

The checker reuses the inferred types of shared application prefixes
and specializes evaluation of constant-headed applications. Most
application nodes store the arity and memo row token in a single slot.

The worker retains values across declarations and resets its memo tables
between batches. The budget scales from 2 to 5 GiB with the number of
queued declarations. It excludes the imported terms and the Lisp heap.
A declaration can take the worker past its budget.

The [x86-64 check][x86-check] verified the same file in 139.60 s with
14.40 GiB peak RSS. That runner did not expose the hardware instruction
counter. Both runs used more memory than the [earlier 12 GB
configuration][low-memory].

[arena-mathlib]: https://github.com/leanprover/lean-kernel-arena/blob/215fcdc44eb1cbb871a580e2221575608044eb18/tests/mathlib.yaml
[low-memory]: https://github.com/tani/alien/tree/13cd627417c91985ff593a705c3945602a09f19d#single-core-benchmark
[optimized]: https://github.com/tani/alien/commit/22dfec4d739d79f1076c34ef45c47e3421c58085
[baseline]: https://github.com/tani/alien/commit/cc41e889ac7517d1284d40a811d3018bedef40c4
[paired]: https://github.com/tani/alien/actions/runs/49092318295/job/151011445024
[x86-check]: https://github.com/tani/alien/actions/runs/49092318295/job/151011444987
[nano-release]: https://github.com/sdiehl/nano-lean/tree/e2ebd9740da8b5e83b4acae5ab4323d4652c1087

To repeat the comparison on a Linux host with user access to the hardware
counters, run the following from the Alien checkout after preparing
`Mathlib.ndjson` as above. Select one available CPU for all runs.

```sh
echo 'f749dfd084fc0727d107c7aaded7d492cebfc0b517cfaa7337d8a7578a6c0dec  Mathlib.ndjson' | sha256sum -c -
nix develop -c make build
git worktree add --detach baseline cc41e889ac7517d1284d40a811d3018bedef40c4
nix develop -c make -C baseline build
git clone --depth 1 --branch v0.4.7 https://github.com/sdiehl/nano-lean.git nano-lean
(cd nano-lean && scripts/pgo.sh)
core=$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')
export GC_THREADS=0 LC_ALL=C
taskset -c "$core" perf stat --no-big-num -e instructions:u -- build/alien Mathlib.ndjson
taskset -c "$core" perf stat --no-big-num -e instructions:u -- baseline/build/alien Mathlib.ndjson
taskset -c "$core" perf stat --no-big-num -e instructions:u -- \
  nano-lean/target/release/nl-fast --no-cache -q --import-threads 1 -j 1 Mathlib.ndjson
```

## Development

```sh
make fixtures
elan run --install leanprover/lean4:v4.36.0 leanexport Std > Std.ndjson
make mutate STD=Std.ndjson
make profile-std STD=Std.ndjson
```

`make fixtures` checks expected verdicts. `make mutate` uses Python to corrupt
declarations from a Std export and checks that each mutation is rejected.
`make profile-std` writes an SBCL CPU profile to `out/alien-std.sprof.txt`.

## Lean Kernel Arena

The [Lean Kernel Arena](https://arena.lean-lang.org/) provides reference
workloads. For a matching published result file and downloadable archive,
run:

```sh
python3 tests/arena.py results.json --tarball lean-arena-tests.tar.gz
```

For an unpacked set of all exports, pass the input directory instead of
`--tarball`.

[`arena/alien.yaml`](arena/alien.yaml) is the checker declaration template.
The [Arena submission branch][arena-branch] pins the published Alien revision
and adds the declaration to the Arena. It builds with `nix develop -c make build`
and passes the Arena's `$IN` filename directly to `build/alien`.

The [CI workflow](.github/workflows/ci.yml) builds on x86-64 Linux and
checks local fixtures, CLI exit statuses, Std mutations, and the complete
downloadable accept/reject suite from Arena round 2026-09. It does not run
the full Mathlib export or measure instructions on the Arena's runner.

[arena-branch]: https://github.com/tani/lean-kernel-arena/tree/add-alien-checker
