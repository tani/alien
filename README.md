# clean

clean (CL-Lean) is a Lean 4 kernel checker written in Common Lisp. It reads
`leanexport` NDJSON and checks ordinary declarations using normalization by
evaluation (NbE). Inductive declarations and quotient primitives use the
shared kernel checks.

The checker runs on one thread. It has checked the complete Lean 4.35.0 Init,
Std, and Mathlib exports.

## Quick start

Use SBCL (developed with 2.6.4) and the Lean 4.35.0 toolchain with `leanexport`
(NDJSON format 3.1.0). Checking Mathlib requires about 23 GiB of memory.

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

## Source layout

`src/nbe/` checks ordinary declarations; `src/inductive/` checks inductive
declarations and quotient primitives. `src/shared/` holds the term model and
environment. The command-line driver and NDJSON importer live in `src/cli/`
and `src/io/`. ASDF infers dependencies between packages.

## Development

```sh
make fixtures
make mutate
```

`make fixtures` compares verdicts with golden fixtures, including those of
[nano-lean](https://github.com/sdiehl/nano-lean) when it is cloned into
`reference/nano-lean`. `make mutate` corrupts Std declarations one at a time
and expects each to be rejected; set `STD` to a Std export.

`tests/arena.py` replays the published results of the
[Lean Kernel Arena](https://arena.lean-lang.org/) against local exports.
