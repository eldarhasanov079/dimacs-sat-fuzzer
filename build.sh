#!/usr/bin/env bash
set -x # Display every executed instruction
set -e # Fail script as soon as instruction fails

# The fuzzer is implemented in Python and has no external runtime dependencies.
# This script keeps the executable wrapper ready for use.
chmod +x fuzz-sat
exit 0
