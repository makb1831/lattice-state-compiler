#!/usr/bin/env bash
# Run inside the project after `lake exe cache get`.
export PATH="$HOME/.elan/bin:$PATH"
set -euo pipefail
lake build Q3329Facts LatticeFourier LatticePure LatticeGates LatticeScorecard LatticeQubits LatticeCompiler LatticeConstraints
if grep -rnwE 'sorry|admit|axiom|native_decide|unsafe|implemented_by' Q3329Facts *.lean; then
  echo "FAIL: placeholder found"; exit 1; fi
echo "PASS: no placeholders"
printf 'import LatticeConstraints\n#print axioms LatticeConstraints.compileKer_correct\n#print axioms LatticeConstraints.compileEq_correct\n#print axioms LatticeConstraints.compileEq_resources\n#print axioms LatticeCompiler.compile_correct\n#print axioms LatticeCompiler.compile_resources\n#print axioms LatticeCompiler.compile_q_one\n#print axioms LatticeQubits.lattice_qubit_circuit\n#print axioms LatticeQubits.dec_bijective\n#print axioms LatticeQubits.MCX.act_involutive\n#print axioms Scorecard.final_check\n#print axioms Scorecard.mass_is_one\n#print axioms Scorecard.leakage_is_zero\n#print axioms Scorecard.tv_distance_is_zero\n#print axioms LatticeGates.Hg_unitary\n#print axioms LatticeGates.RY_unitary\n#print axioms LatticeGates.valid3_encodes\n#print axioms LatticeGates.pt4_bijective\n' > _Audit.lean
trap 'rm -f _Audit.lean' EXIT
out=$(lake env lean _Audit.lean); echo "$out"
# Each audited theorem must depend only on a SUBSET of {propext, Classical.choice, Quot.sound}.
# (Equality would wrongly FAIL a theorem that needs fewer axioms, which is a stronger result.)
printf '%s\n' "$out" | awk '
  /does not depend on any axioms/ { n++; next }
  /depends on axioms:/ {
    n++
    match($0, /\[.*\]/); inner = substr($0, RSTART+1, RLENGTH-2)
    gsub(/[ \t]/, "", inner); cnt = split(inner, a, ",")
    for (i = 1; i <= cnt; i++)
      if (a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") {
        printf "FAIL: unexpected axiom %s in: %s\n", a[i], $0; bad = 1
      }
  }
  END {
    if (n != 17) { printf "FAIL: axiom audit saw %d theorems, expected 17\n", n; bad = 1 }
    exit bad ? 1 : 0
  }' || exit 1
echo "PASS: axiom audit (each theorem within {propext, Classical.choice, Quot.sound})"
for m in Q3329Facts.Smoke Q3329Facts.Arithmetic Q3329Facts.Ring Q3329Facts.Roots LatticeFourier LatticePure LatticeGates LatticeScorecard LatticeQubits LatticeCompiler LatticeConstraints; do
  lake env leanchecker "$m"; echo "PASS: kernel replay $m"; done
echo "ALL CHECKS PASSED"
