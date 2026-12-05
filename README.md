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
in one run each on the same ARM64 Linux core. Wall time and retired user-space
instructions include startup, NDJSON import, and kernel verification.
[nano-lean v0.4.6][nano-release] was built with the Arena's [PGO script][nano-pgo]
and ran with `--no-cache --import-threads 1 -j 1`. Alien reuses checks in
equivalent environments and learns which dependent function applications
to reuse from its memo or process without allocating intermediate types.
Both checkers ran under a 16,000,000,000-byte memory limit with no swap.
These are local measurements, not results from the Arena's x86-64 runner.

[arena-mathlib]: https://github.com/leanprover/lean-kernel-arena/blob/215fcdc44eb1cbb871a580e2221575608044eb18/tests/mathlib.yaml
[nano-release]: https://github.com/sdiehl/nano-lean/releases/tag/v0.4.6
[nano-pgo]: https://github.com/sdiehl/nano-lean/blob/c0b4239d0ab38f9e2bbaad3ef1cd75a782c98c03/scripts/pgo.sh

```mermaid
---
config:
  xyChart:
    height: 220
    showDataLabel: true
    showDataLabelOutsideBar: true
---
xychart-beta horizontal
    x-axis ["Alien", "nano-lean"]
    y-axis "Mathlib instructions (billions; lower is better)" 0 --> 500
    bar [337.623, 338.512]
```

| Checker | Wall time | Peak RSS |
| --- | ---: | ---: |
| Alien | 94.52 s | 13.01 GiB |
| nano-lean | 65.04 s | 5.02 GiB |

Alien retired 0.26% fewer instructions than nano-lean in this run. Nano-lean finished sooner.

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

[`arena/alien.yaml`](arena/alien.yaml) is the proposed checker declaration.
It builds with `nix develop -c make build` and passes the Arena's `$IN`
filename directly to `build/alien`. To prepare a submission, copy the
declaration to `checkers/alien.yaml` in the Arena repository and add `rev:`
with the full SHA of the pushed Alien revision to benchmark.

The [current Arena schema][arena-schema] does not list Common Lisp. Apply
[`arena/common-lisp.patch`](arena/common-lisp.patch) in the Arena checkout
to add the upstream schema entry, display name, and icon before submitting
the declaration.

The [CI workflow](.github/workflows/ci.yml) builds on x86-64 Linux and
checks local fixtures, CLI exit statuses, Std mutations, and the complete
downloadable accept/reject suite from Arena round 2026-09. It does not run
the full Mathlib export or measure instructions on the Arena's runner.

[arena-schema]: https://github.com/leanprover/lean-kernel-arena/blob/215fcdc44eb1cbb871a580e2221575608044eb18/schemas/checker.json
