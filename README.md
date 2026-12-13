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

In checker mode, the CLI requires an input filename. It exits `0` for acceptance, `1` for
rejection, or `2` if it declines to check an unsupported export or runs out
of resources. A malformed invocation exits `64`; fatal input or checker
errors use other nonzero statuses.

## Build a Lean project

Use the official Lean 4.36.0 toolchain. From the Alien checkout, run

```sh
make build
export PATH="$PWD/build:$PATH"
cd /path/to/your/lean-project
alien build
```

`alien build` uses Lake to build the selected targets with the official
elaborator and compiler. It then checks the resulting declarations and
their dependencies with Alien, including on cache hits. A failure in
either phase fails the command. Run this only in trusted workspaces.

```sh
alien build MyLib
alien build +MyLib.Basic:olean
alien build --no-build
alien build --help
```

The [build implementation and feature inventory](docs/build.md) describe
what runs in Lake, which declarations Alien checks, and the remaining
work for an in-process elaborator. Run `make test-build` with Lean 4.36.0
on the path to exercise the project workflow.

## Native Nat reduction

The checker verifies the defining equations of `Nat.add`, `sub`, `mul`,
`pow`, `beq`, `ble`, `shiftLeft` and `shiftRight` on fresh variables before
enabling their literal reductions. Right shift requires verified division.
A reserved operation that fails its equation check is rejected. When
`--only` or `--skip` leaves a prerequisite unchecked, dependent operations
are typechecked without enabling the corresponding shortcut.

For `div`, `mod`, `gcd`, `land`, `lor` and `xor`, the checker symbolically
executes the checked body up to a fuel recursion and inspects its successor
branch. It checks all required cases on rigid operands. Only operators
already certified in the current environment can act as primitives.
A recursive call must use the same recursor with the same motive, base,
step and state representation, applied to the previous fuel and the
expected smaller state. A fresh neutral represents the trailing proof.
Forcing it, exceeding the search budget, or missing a case disables the
shortcut. Ordinary reduction can be expensive for large literals.

The initial fuel is the first operand plus one. With fuel `k+1 > a`,
each recursive edge must have next state `a' < a`, so `k > a'`.
This makes zero fuel unreachable. Division and modulus use `a-d` for
`0 < d <= a`, Euclid uses `b % a` for positive `a`, and binary operations
use `a / 2` for positive `a`. The latter also check the four low-bit cases.
These induction schemas and the symbolic evaluator are trusted checker
code. A new algorithm may require a new schema. Skipping or failing any
earlier declaration disables these six shortcuts for the remaining input.

Run the targeted regression suite with Lean 4.36.0 and SBCL:

```sh
leanexport Init -- Nat.pred Nat.add Nat.sub Nat.mul Nat.pow Nat.beq Nat.ble \
  Nat.div Nat.mod Nat.gcd Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight > nat.ndjson
python3 tests/nat_variants.py nat.ndjson
```

For other exports use `--claims-only` to skip the 4.36-specific helper
mutations. The tests check installation of the shortcuts separately from
the verdict on large and deliberately wrong equations.

## Checking Mathlib

From the Alien checkout, download the matching Mathlib release and its
compiled modules, then export and check it.

```sh
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git
(cd mathlib4 && lake exe cache get)
(cd mathlib4 && lake env leanexport Mathlib) > Mathlib.ndjson
build/alien Mathlib.ndjson
```

## Single-core benchmark before structural Nat verification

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

For statistics on speculative comparisons in the inductive checker,
run `ALIEN_SPECLOG=trials.jsonl build/alien Std.ndjson` and then
`python3 tools/speclog.py Std=trials.jsonl`. Regular checks use the
argument budgets without allocating the diagnostic table.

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
downloadable accept/reject suite from Arena round 2026-09. It also checks
the Lean 4.34.1 Reachability export against the Arena input checksum and
runs the checker with the 220-second limit. The full Mathlib benchmark
runs separately.

[arena-branch]: https://github.com/tani/lean-kernel-arena/tree/add-alien-checker
