# clean

clean is a Lean 4 kernel checker written in Common Lisp. It checks declarations
from `leanexport` NDJSON using normalization by evaluation.

It has checked the complete Lean 4.35.0 Init, Std, and Mathlib exports,
including all 712,205 Mathlib declaration groups (729,263 constants) without
failures.

## Quick start

Use SBCL 2.6.4 and the Lean 4.35.0 toolchain with `leanexport` (NDJSON format
3.1.0).

```sh
elan run leanprover/lean4:v4.35.0 leanexport Init > Init.ndjson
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
compiled modules, then export and check it. In the run below, `clean` peaked
at about 22 GiB of resident memory.

```sh
git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git
(cd mathlib4 && lake exe cache get)
(cd mathlib4 && lake env leanexport Mathlib) > Mathlib.ndjson
build/clean Mathlib.ndjson
```

## Single-core benchmark

Both checkers verified the same complete Lean 4.35.0 Mathlib NDJSON export,
each in one run pinned to the same ARM64 core. Wall time and retired user-space
instructions include startup, NDJSON import, and kernel verification.
[nano-lean](https://github.com/sdiehl/nano-lean) used one worker with its cache
disabled (`--no-cache -j 1`).
[Benchmark revision](https://github.com/tani/clean/commit/5720fa3a574cbb4ace2daba92ffb8d2a03d05bb6).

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
    bar [343.361, 382.983]
```

| Checker | Wall time | Peak RSS |
| --- | ---: | ---: |
| clean | 82.46 s | 21.7 GiB |
| nano-lean | 57.05 s | 5.0 GiB |

`clean` retired fewer instructions, but nano-lean finished sooner and used
less memory.

## Development

```sh
make fixtures
elan run leanprover/lean4:v4.35.0 leanexport Std > Std.ndjson
make mutate STD=Std.ndjson
make profile-std STD=Std.ndjson
```

`make fixtures` checks expected verdicts. `make mutate` uses Python to corrupt
declarations from a Std export and checks that each mutation is rejected.
`make profile-std` writes an SBCL CPU profile to `out/clean-std.sprof.txt`.

The [Lean Kernel Arena](https://arena.lean-lang.org/) provides reference
workloads. Use `tests/arena.py` to replay published verdicts against local
exports.
