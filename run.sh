#!/usr/bin/env bash
# One command: installs Lean, downloads Mathlib's cache, runs every check.
# Use:  bash run.sh 2>&1 | tee run.log      (then share run.log if anything fails)
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v elan >/dev/null; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  sh /tmp/elan-init.sh -y --default-toolchain none
fi
echo "== Lean =="; lake env lean --version 2>/dev/null || true
echo "== Mathlib cache (large download) =="; lake exe cache get 2>&1 | tr '\r' '\n' | grep -v '^Downloaded:'
echo "== Lean checks =="; bash verify.sh
echo "== Python compiler tests =="
python3 lattice_compiler.py
python3 compile_qubits.py
if python3 -c 'import numpy' 2>/dev/null; then python3 sim_gates.py; else echo "numpy missing: skipped sim_gates.py"; fi
echo "== Verified Lean compiler: example, then 3000 independent output tests =="
lake env lean --run Main.lean 2 "2,1;0,2"
python3 test_lean_compiler.py 3000
python3 benchmark.py
python3 steane_demo.py
python3 test_constraints.py 1500
python3 constraint_demo.py
python3 optimality_q1.py
echo "RUN COMPLETE"
