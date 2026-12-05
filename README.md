# clean

clean is a Lean 4 kernel checker written in Common Lisp. It checks declarations
from `leanexport` NDJSON using normalization by evaluation.

It has checked the complete Lean 4.36.0 Mathlib export, including all
721,845 declaration groups (739,167 constants) without failures, as well
as Init and Std exports.

## Quick start

Use SBCL 2.6.4 and the Lean 4.36.0 toolchain with `leanexport` (NDJSON format
3.1.0).

```sh
elan run leanprover/lean4:v4.36.0 leanexport Init > Init.ndjson
sbcl --dynamic-space-size 16GB --control-stack-size 64MB
```

```lisp
(require :asdf)
(asdf:load-asd (truename "clean.asd"))
(asdf:load-system :clean)
(lean:check "Init.ndjson")
```

`lean:check` returns `T` if the export is accepted and `NIL` if it is rejected.
It prints diagnostics, progress, and a summary to `*error-output*`. Use
`(describe 'lean:check)` for details. ASDF compiles the system on first load
and reuses the compiled files afterwards.

```sh
make build
build/clean Init.ndjson
```

The CLI requires an input filename. Exit codes `0`, `1`, `2`, and `3`
indicate acceptance, rejection, a usage error, and a fatal export error,
respectively.

## Checking Mathlib

From the `clean` checkout, download the matching Mathlib release and its
compiled modules, then export and check it.

```sh
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git
(cd mathlib4 && lake exe cache get)
(cd mathlib4 && lake env leanexport Mathlib) > Mathlib.ndjson
build/clean Mathlib.ndjson
```

## Single-core benchmark

Both checkers verified the same [Lean Kernel Arena Mathlib export][arena-mathlib]
in one run each on the same ARM64 Linux core. Wall time and retired user-space
instructions include startup, NDJSON import, and kernel verification.
[nano-lean](https://github.com/sdiehl/nano-lean) v0.4.4 ran with its cache
disabled (`--no-cache --import-threads 1 -j 1`). `clean` ran under a
16,000,000,000-byte memory limit with no swap. These are local measurements,
not results from the Arena's x86-64 runner.

[arena-mathlib]: https://github.com/leanprover/lean-kernel-arena/blob/215fcdc44eb1cbb871a580e2221575608044eb18/tests/mathlib.yaml

```mermaid
---
config:
  xyChart:
    height: 220
    showDataLabel: true
    showDataLabelOutsideBar: true
---
xychart-beta horizontal
    x-axis ["clean", "nano-lean"]
    y-axis "Mathlib instructions (billions; lower is better)" 0 --> 500
    bar [402.207, 414.357]
```

| Checker | Wall time | Peak RSS |
| --- | ---: | ---: |
| clean | 110.49 s | 13.14 GiB |
| nano-lean | 71.43 s | 4.99 GiB |

`clean` retired 2.93% fewer instructions, but nano-lean finished sooner and used
less memory.

## Development

```sh
make fixtures
elan run leanprover/lean4:v4.36.0 leanexport Std > Std.ndjson
make mutate STD=Std.ndjson
make profile-std STD=Std.ndjson
```

`make fixtures` checks expected verdicts. `make mutate` uses Python to corrupt
declarations from a Std export and checks that each mutation is rejected.
`make profile-std` writes an SBCL CPU profile to `out/clean-std.sprof.txt`.

The [Lean Kernel Arena](https://arena.lean-lang.org/) provides reference
workloads. Use `tests/arena.py` to replay published verdicts against local
exports.
