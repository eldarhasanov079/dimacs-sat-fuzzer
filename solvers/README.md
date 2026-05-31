# Sample Solvers

This directory contains SAT solvers that can be used as local fuzzing targets.
They provide a convenient way to exercise the fuzzer against C programs built
with sanitizer and coverage instrumentation.

Each solver directory follows the same interface:

- `sat.c` - the main SAT solver entry point.
- `*.c`, `*.h` - supporting source files.
- `Makefile` - builds the solver with `make ub`, producing an instrumented `./sat` executable.
- `runsat.sh` - runs the solver with the sanitizer environment configured.

Use the wrapper script rather than invoking `./sat` directly, as the fuzzer
expects that interface when testing a target.

