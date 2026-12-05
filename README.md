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

The CLI requires one input filename. Exit codes `0` and `1` indicate
acceptance and rejection. Operational errors use `3`, and usage errors
use `64`. Exit code `2` is reserved for Arena's declined verdict.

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

## Lean Kernel Arena

The Arena can build Clean with `make build` using SBCL 2.6.4 and run it with
`./build/clean "$IN"`, where `IN` names the NDJSON file.

Replay the tests in a published [Arena](https://arena.lean-lang.org/) bundle
using Python 3.11 or later. Use the manifest and tarball from the same Arena
build or archived round.

```sh
make build
mkdir -p out/arena-inputs
curl -fL https://arena.lean-lang.org/results.json -o out/arena-results.json
curl -fL https://arena.lean-lang.org/lean-arena-tests.tar.gz -o out/arena-tests.tar.gz
tar -xzf out/arena-tests.tar.gz -C out/arena-inputs
python3 tests/arena.py --bundle out/arena-results.json out/arena-inputs
```

The bundle excludes inputs larger than 10 MiB and tests with no prescribed
verdict. For a full replay, build the tests in an Arena checkout at the
revision recorded in the manifest and pass its `_build/tests` directory
without `--bundle`. To measure Mathlib separately, run
`./lka.py build-test mathlib` in the Arena checkout, then run Clean on
`_build/tests/mathlib.ndjson` with GNU `time -v` on the target Linux host.
