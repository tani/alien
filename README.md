# clean

clean (CL-Lean) is a Lean kernel checker written in Common Lisp. It checks
declarations from `leanexport` NDJSON using hash-consed terms and a
Krivine-style machine for weak head normalization.

It has checked the complete Lean 4.35.0 Init, Std, and Mathlib exports. In one
single-core run, it checked Mathlib's 729,263 constants in 1 minute and 8 seconds,
including SBCL startup. [Benchmark revision](https://github.com/tani/clean/commit/b172e1c).

## Quick start

Use SBCL (developed with 2.6.4) and the Lean 4.35.0 toolchain with `leanexport`
(NDJSON format 3.1.0). Checking Mathlib takes about 10 GB of memory.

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

`lean:check` returns `T` when it accepts every declaration and `NIL` when it
rejects any, and prints the reasons, progress, and a summary to
`*error-output*`. `lean` is a nickname of the `clean` package. Use
`(describe 'lean:check)` for details. ASDF compiles the system on first load
and reuses the compiled files afterwards.

```sh
make build
build/clean Init.ndjson
```

Exit codes `0`, `1`, `2`, and `3` indicate acceptance, rejection, a usage
error, and a malformed export, respectively.

## Single-thread benchmarks

At the benchmark revision, both checkers verified the same Lean 4.35.0 NDJSON files on one ARM64 core.
Times are medians of three fresh processes and include startup, NDJSON parsing,
and kernel verification. clean ran as `build/clean -j 1`.
The official kernel ran via [`leanchecker --from-export`](https://github.com/leanprover/lean4/blob/v4.35.0/src/LeanChecker.lean).

```mermaid
---
config:
  xyChart:
    height: 400
    showDataLabel: true
    showDataLabelOutsideBar: true
---
xychart-beta horizontal
    x-axis ["Init / Lean kernel", "Init / clean", "Std / Lean kernel", "Std / clean", "Mathlib / Lean kernel", "Mathlib / clean"]
    y-axis "Elapsed time (s)" 0 --> 1700
    bar [33.30, 3.32, 55.38, 5.43, 1485.47, 67.81]
```

| Export | Lean kernel CPU time | clean CPU time |
| --- | ---: | ---: |
| Init | 33.28 s | 3.32 s |
| Std | 55.34 s | 5.42 s |
| Mathlib | 1463.12 s | 67.75 s |

## Development

```sh
make fixtures
make mutate
```

`make fixtures` compares verdicts with golden fixtures, including those of
[nano-lean](https://github.com/sdiehl/nano-lean) when it is cloned into
`reference/nano-lean`. `make mutate` corrupts Std declarations one at a time
and expects each to be rejected; set `STD` to a Std export.

`lean:check` and `build/clean` check declarations on up to 8 threads by
default. Use `:jobs 1` or `-j 1` for performance measurements.

`tests/arena.py` replays the published results of the
[Lean Kernel Arena](https://arena.lean-lang.org/) against local exports.
