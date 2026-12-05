# Performance policy

`clean` must use strictly fewer retired user-space CPU instructions than `nano-lean` to check Mathlib.

Compare successful full checks of the same NDJSON export, including import and checking, using `perf stat -e instructions:u` on the same machine and CPU core. Run both checkers single-threaded and disable `nano-lean`'s cache. Use smaller inputs during development; only the full Mathlib comparison establishes whether the target is met.

Choose one generally applicable implementation based on correctness and measured
performance. Do not use environment variables to switch between checking or
execution strategies. Environment variables may control diagnostics.

## Packages

Declare and enter the package named by each file's ASDF inferred system, for
example `clean/src/shared/expr`. Declare dependencies explicitly in `defpackage`.

## Common Lisp: 20–16–120 rule

- **20:** Function and macro definitions may contain at most 20 lines. Do not
  count blank or comment-only lines.
- **16:** Indentation may use at most 16 characters. A tab counts as four spaces.
- **120:** A line may contain at most 120 characters, including indentation.
- Use a nonempty docstring to describe the contract of each `defun`,
  `defmacro`, and `defmethod`. Docstring lines count toward the 20-line limit.

Use named top-level helpers or loops instead of large local functions. Do not
meet the limits by splitting functions unnaturally, compressing expressions, or
shortening identifiers.

Set up the checker from the repository root with Python 3.10 or later.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
find src tests -name '*.lisp' -exec .venv/bin/python check.py {} +
find src tests -name '*.lisp' -exec .venv/bin/python check.py --fix {} +
```

`check.py` uses Parinfer's paren mode to infer leading indentation within the
column limits. With `--fix` it writes that indentation before reporting style
violations. It checks `defun`, `defmethod`, `defmacro`, `lambda`, and local
definitions in `flet`, `labels`, and `macrolet`. It reports each violation with
its file and line and exits 1 if any are found. The checker works lexically.
Quoted forms and custom readtables can produce false positives.

# Compilation policy

A clean build must produce zero optimization notes, warnings (including style warnings), and compilation errors. Resolve diagnostics at their source rather than suppressing them globally.
