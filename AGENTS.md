# Performance policy

`clean` must use strictly fewer retired user-space CPU instructions than `nano-lean` to check Mathlib.

Compare successful full checks of the same NDJSON export, including import and checking, using `perf stat -e instructions:u` on the same machine and CPU core. Run both checkers single-threaded and disable `nano-lean`'s cache. Use smaller inputs during development; only the full Mathlib comparison establishes whether the target is met.

# Compilation policy

A clean build must produce zero optimization notes, warnings (including style warnings), and compilation errors. Resolve diagnostics at their source rather than suppressing them globally.
