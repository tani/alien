# clean

clean is a Lean 4 kernel checker written in Common Lisp. It checks declarations
from `leanexport` NDJSON using normalization by evaluation.

It has checked the complete Lean 4.35.0 Init, Std, and Mathlib exports. In one
single-core run, it checked all 712,205 Mathlib declarations without failures
in about 2 minutes, including NDJSON import.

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
compiled modules, then export and check it. Checking Mathlib requires about
23 GiB of memory.

```sh
git clone --depth 1 --branch v4.35.0 https://github.com/leanprover-community/mathlib4.git
(cd mathlib4 && lake exe cache get)
(cd mathlib4 && lake env leanexport Mathlib) > Mathlib.ndjson
build/clean Mathlib.ndjson
```

## Single-core benchmark

Both checkers verified the same complete Lean 4.35.0 Mathlib NDJSON export on
one ARM64 core. Counts are retired user-space CPU instructions, including
startup, NDJSON import, and kernel verification. [nano-lean](https://github.com/sdiehl/nano-lean)
used one worker with its cache disabled.
[Benchmark revision](https://github.com/tani/clean/commit/ec3a532129e157a6326b9c8c48ee104836a55071).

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
    bar [348.454, 382.930]
```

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
