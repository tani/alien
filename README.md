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

## Single-core benchmark

Both checkers verified the same [Lean Kernel Arena Mathlib export][arena-mathlib]
in one single-threaded run each on the same ARM64 Linux core. Both checked
739,167 constants with no failures. `perf stat -e instructions:u` counted
retired user-space instructions from startup through import and verification.
[nano-lean main `c0b4239`][nano-main] was built with the Arena's [PGO script][nano-pgo]
and ran with `--no-cache --import-threads 1 -j 1`. Both processes ran under a
12,000,000,000-byte cgroup memory limit with no swap. These are local
measurements, not results from the Arena's x86-64 runner.

[arena-mathlib]: https://github.com/leanprover/lean-kernel-arena/blob/215fcdc44eb1cbb871a580e2221575608044eb18/tests/mathlib.yaml
[nano-main]: https://github.com/sdiehl/nano-lean/commit/c0b4239d0ab38f9e2bbaad3ef1cd75a782c98c03
[nano-pgo]: https://github.com/sdiehl/nano-lean/blob/c0b4239d0ab38f9e2bbaad3ef1cd75a782c98c03/scripts/pgo.sh

| Checker | Instructions (billions) | Wall time | Peak RSS |
| --- | ---: | ---: | ---: |
| Alien | 323.003 | 90.07 s | 10.76 GiB |
| nano-lean main `c0b4239` | 338.495 | 68.26 s | 5.04 GiB |

Alien retired 4.58% fewer instructions; nano-lean finished sooner and used less memory.
Alien's cgroup peaked at 11.55 GB (11,548,950,528 bytes), with no OOM events.
The previous Alien revision on the same core, under a 16 GB cap, retired
310.255G instructions at 13.90 GiB peak RSS.

[Alien `76b6f97` passed full Mathlib on Arena's x86-64 runner][arena-alien-run]
with peak RSS of 13.08 GiB. The local ARM64 result does not establish the
current revision's x86-64 peak.
Arena marks full Mathlib `skip-on-ci`, so a correctness CI pass is not
evidence of full Mathlib fitting on the benchmark runner.

[arena-alien-run]: https://github.com/leanprover/lean-kernel-arena/actions/runs/47503897364/job/145624064039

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
