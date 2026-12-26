# Lattice-aware superposition: final check

## Question
Given basis b_1..b_k in (Z/m)^d, build the lattice distribution / state from the basis and modulus,
without a hand-written list of points.

## Mathematics
**A. Fourier circuit.** |0,0> -> QFT -> |y, B^T y> -> QFT on y. Fibres of y -> B^T y are cosets of
L^perp. Since (L^perp)^perp = L and |L||L^perp| = m^d, P(x) = 1/|L| on L and 0 elsewhere.

**B. Pure state.** Let Lambda = {w in Z^d : w mod m in L}. It contains mZ^d, so it has full rank.
Smith normal form gives a basis b'_i of Z^d with a_i b'_i a basis of Lambda. As m b'_i is in Lambda,
a_i divides m. U = [b'_1..b'_d] mod m is invertible, and L = U (a_1 Z_m x ... x a_d Z_m).
Therefore |L> = P_U (|a_1 Z_m> tensor ... tensor |a_d Z_m>), P_U|z> = |Uz>. No helper register.

**C. Mod 4, (2,1),(0,2):** H(q2), H(q3), CNOT(q3 -> q0).
**D. Mod 3, (2,1),(0,1):** per coordinate RY(2 arccos sqrt(2/3)) on the high bit, then H on the low
bit when the high bit is 0. Qubit order: q0 q1 = x (high, low), q2 q3 = y.

## Scorecard
| Item | Status | Evidence |
|---|---|---|
| Fourier circuit gives exact distribution, all m, d, k | Proved (Lean) | prob_eq |
| Pure state exists as product states + basis permutation | Proved (Lean), non-constructive | pure_lattice_state |
| QFT of the pure annihilator state is the pure lattice state (interference) | Proved (Lean) | fourier_annihilator_state |
| Mod 3 on 4 qubits, 7 invalid codes exactly 0 | Proved (Lean) | circ3_correct |
| Mod 4 sublattice on 4 qubits | Proved (Lean) | circ4_correct |
| Mod 3: mass 1, leakage 0, TV distance 0 | Proved (Lean) | Scorecard |
| Automatic compilation from any basis | Tested only (5000 random cases) | lattice_compiler.py |
| Fourier circuit output is NOT the pure state if |L|>1 | Proved (Lean) | fourier_not_pure |
| Same distribution is available classically | Proved (Lean) | classical_sampling |
| "Start from 16 uniform" can be added to any circuit | Proved (Lean) | all16_is_free |
| Qubit circuit for EVERY lattice with m = 2^q, no helper qubit | Proved (Lean), non-constructive choice of row operations | lattice_qubit_circuit |
| At most d*q H and d(d+1)q^3 multi-controlled X | Proved (Lean) | lattice_qubit_circuit |
| Gate list from a concrete basis, m = 2^q | Tested only (3000 random cases) | compile_qubits.py |
| Cost after decomposing MCX into 1- and 2-qubit gates | OPEN in this project | |
| Qubit circuits for general m that is not a power of 2 | OPEN in this project | |
| Classical running time of the compiler | Not proved | |
| Quantum advantage, security, hardware noise | Not addressed | |
| Novelty | Not claimed. Built from standard tools (Smith normal form, Fourier sampling) | |

## E. Every modulus 2^q
Row-reduce the invertible U over the local ring Z/2^q (some entry of each pivot column is odd).
Each row addition is a set of controlled constant additions; each odd scaling 1+w (w even) is done
in place from the high bit down. A constant addition is a cascade of controlled increments, each a
cascade of MCX gates. At most d(d+1) row operations, each at most q^3 gates.
H on bits t >= r_i prepares the multiples of 2^{r_i}.
The earlier scorecard theorem predates this and its 'NOT PROVED' comment about qubit gates is
superseded for m = 2^q by LatticeQubits.lean.

## F. Runnable compiler (LatticeCompiler.lean)
This section supersedes the rows above about compile_qubits.py and about the
existence-only (non-constructive) qubit theorem.

`LatticeCompiler.compile` is an ordinary Lean function: basis over Z/2^q -> Hadamard targets
and multi-controlled-X gates. Theorem `compile_correct`, for all q, d, k and every basis:
- applied to |0...0>, the output circuit gives exactly the pure lattice state;
- Hadamard targets are distinct and at most d*q;
- at most d^2 * q^3 multi-controlled X gates.
Axioms: propext, Classical.choice, Quot.sound. (Classical.choice appears in the PROOF and
library dependencies; the compiler definition is not marked noncomputable and it runs.)

Method: choose a nonzero entry with the fewest factors of 2. It divides all remaining
entries. Row operations clear its column and their inverses become gates. Column operations
clear its row and produce no gates. Recurse on the other rows.

Run:  lake env lean --run Main.lean 2 "2,1;0,2"     (output qubit i.t = bit t of coordinate i)

Trusted, NOT covered by the theorem: the definitions of the gate semantics and of the target
state (a reviewer must read them), Main.lean parsing/printing (inputs are reduced mod 2^q),
and the Lean interpreter that runs the function.

Measured (tests, not proofs):
- test_lean_compiler.py (seed 20261128): checker accepted all 3000 outputs (q<=5, d<=4,
  q*d<=14). Only 2269 are non-trivial: 587 have q=0 and 144 more are the zero lattice.
- benchmark.py (seed 7, a different 3000-case sample):
  - comparison: 3000 = 605 excluded (q=0) + 995 new fewer MCX + 644 new MORE + 756 equal.

        |  MCX  | total controls | max controls | Toffoli ESTIMATE
    new | 21811 |     34150      |      5       |     15722
    old | 42726 |     69777      |      5       |     35409

    The Toffoli column uses the textbook count 2k-3 per k-control gate (k>=2) with k-2 clean
    extra qubits. That decomposition is NOT formalized or verified here. Depth not measured.
  - mutation: 3000 = 741 empty circuits (includes the 605) + 2259 mutated. Deleting one H:
    rejected 2259/2259. Deleting any one line: rejected 1469/2259. A surviving mutant passed
    the same exact-state check, so those circuits had a removable gate: not minimal.
    (An earlier note said 1457 from a script that was not in the package.)
- (2,1),(0,2) mod 4: 2 H + 1 CNOT (old: 2 H + 12 MCX).
- q=1: at most one control per gate is now PROVED (compile_q_one, section F3).

## F2. Resource bounds, reconciled
All bounds count the same gate type (structure MCX, positive controls).
| Theorem | Circuit it is about | MCX bound |
| lattice_qubit_circuit | older, existence only; full row reduction of a matrix U, up to d(d+1) row operations | d(d+1) q^3 |
| compile_correct | LatticeCompiler.compile | d^2 q^3 |
| compile_resources | LatticeCompiler.compile | 12*N <= d(d+1) * q(q+1)(q+2) |
Why compile is smaller: an elimination round with r rows left emits at most r operations
(1 scaling + r-1 row additions), so at most d(d+1)/2 operations in total (older: d(d+1)).
One operation uses at most q(q+1)(q+2)/6 gates: adding a multiple of 2^t starts no
increment below bit t. compile_resources is the sharpest; it implies the d^2 q^3 one.
It is an upper bound and is not claimed to be tight. For large d, q it is about d^2 q^3 / 12.
compile_resources also proves: every MCX has at most q controls.

Qubits: the circuit type acts on exactly d*q qubits, so no extra qubits are used WHEN MCX
is a primitive. Breaking MCX into 1- and 2-qubit gates may need extra qubits or more gates.
NOT proved: elementary gate count, depth, optimality, compiler running time.

## F3. Stabilizer-code case (q = 1)
compile_q_one (proved): for q = 1 every gate has at most one control (X or CNOT).
steane_demo.py: input = the three Hamming [7,4] check rows. Output: 3 H + 9 CNOT. An
independent check confirmed exactly 8 basis states, invariant under the X-checks, all
Z-checks +1, logical Z = +1: the Steane [[7,1,3]] logical |0>.
This is the standard CSS encoder shape; nothing here beats existing methods. Not yet compared
with published CSS state-preparation circuits (gate count, depth).

## F4. Constraints: A x = 0 and A x = rhs (LatticeConstraints.lean)
compileKer A: same elimination on the rows of A, but the gates implement the TRANSPOSED
operations (solutions = annihilator of the row span). compileEq A x0: compileKer, then add x0.
Proved for all q, d, k, every A (axioms: the standard three):
- compileKer_correct: exact uniform state on {x | A x = 0}; distinct H targets;
  12*N <= d(d+1)q(q+1)(q+2); at most q controls per gate.
- compileEq_correct: if A x0 = rhs, exact uniform state on {x | A x = rhs},
  amplitude 1/sqrt(number of solutions).
- compileKer_correct also bounds the Hadamard layer: hadamards.length <= d*q (added after
  review, to match compile_correct).
- compileEq_resources (added after review): compileEq has the same Hadamard layer (distinct,
  <= d*q), gates.length <= (compileKer A).gates.length + d*tri q (via shiftGates_length; the
  d*tri q part is attained when every coordinate of x0 is 2^q - 1, which is checked by hand,
  not proved), and EVERY gate of compileEq -- the appended shift included -- has at
  most q controls (via shiftGates_controls / addConst_controls). Previously compileEq had no
  proved gate bound at all.
Outside the theorem: finding x0 (the tool only CHECKS a given x0), parsing, printing.
Tests: test_constraints.py, 1500 random systems (seed 20261202), all exact.
Demo (constraint_demo.py): x in (Z/8)^3, 3x1+5x2+2x3=4, x1+x2+x3=6 (mod 8):
8 of 512 points feasible; 3 H + 26 MCX; state checked uniform on exactly those 8.
Only modular equalities; inequalities (x <= 5 etc.) are NOT handled. No optimizer was run,
and no speedup is claimed (classically, solutions of linear congruences are easy to list).

## F5. Optimality (q = 1, exact search, optimality_q1.py)
Exact minimum over all H + CNOT circuits by breadth-first search (small n only).
- Steane [[7,1,3]] |0>: ours 9 CNOT, depth 5. Minimum: 8 CNOT, depth 3.
  (Peham et al. 2408.11894 Example III.1 also cites an optimal 8-CNOT preparation.)
- 300 random binary codes, n = 3..6: ours optimal in 168/300; total 838 vs minimum 538
  (+56%); worst case +8 CNOT.
So the compiler is correct but NOT optimal. SAT-based tools (Peham et al.) target optimal
circuits and add fault-tolerant verification; Weilandt, Peham, Wille (2601.13313) extend
fault-tolerant synthesis to arbitrary CSS codes with heuristics. Neither reports a formal
(proof-assistant) correctness proof, per their text; their checks are by simulation.

## G. Closest earlier work (brief searches, excerpts only; not a literature review)
- quant-ph/0011023: preparing uniform superpositions over subgroups.
- arXiv 1409.3208, 1201.4867: normalizer circuits over abelian groups and their simulation.
- Patel, Markov, Hayes, quant-ph/0302002: CNOT synthesis by row reduction over F_2.
- arXiv 1603.01635 (ReVerC): formally verified reversible-circuit compiler in F*.
- arXiv 1912.02250 (VOQC): verified quantum circuit optimizer in Coq.
- arXiv 2605.16523 (Lean-QEC): stabilizer-code theory in Lean 4.
- arXiv 2610.31694: Lean-verified Pauli-product measurement compilation.
- arXiv 2610.17708 (QEDIA), 2607.14082 (Shor in Lean): quantum program verification in Lean.
For q=1 the states are standard CSS-type states preparable with H and CNOT. Nothing here is
claimed as new. These searches did not turn up a Lean-verified compiler for this exact task;
that is NOT evidence that none exists.

## H2. Scope notes added after review
- `Q3329Facts/` (formerly `MLKEMVerify/`, renamed so the name no longer suggests an ML-KEM
  verification) is NOT an ML-KEM verification. It contains: 3329 prime, zeta = 17 a primitive
  256th root, Phi = X^256+1 monic of degree 256 with no root in F_q and reducible, plus
  field/ring commutativity and distributivity that are direct re-exports of Mathlib. There is
  no NTT, no compression, no Encaps/Decaps, no security claim. Nothing in the scorecard
  depends on it.
- `compile_q_one` is a one-line corollary, literally `(compile_resources B).2` specialised to
  q = 1. It is a restatement of the control bound, not an independent result; "X or CNOT" is
  the reader's translation of `ctrl.card <= 1` together with `tgt` not in `ctrl`.
- The three mod-3 Scorecard metrics (`mass_is_one`, `leakage_is_zero`, `tv_distance_is_zero`)
  all follow in one rewrite from `P3_eq`. They confirm the circuit theorem is self-consistent;
  they are not independent measurements.
- `compile_qubits.py` samples q <= 4, d <= 3 (3000 cases). `test_lean_compiler.py` samples
  q <= 5, d <= 4 with q*d <= 14 (also 3000 cases). The two 3000s are different samples.

## H. Trust boundary
Statement checked by Lean (no hypotheses besides the basis B; d, q, k arbitrary):
    (compile B).hadamards.Nodup, length <= d*q, gates.length <= d*d*q^3, and for all b
    applyX (compile B).gates (hlayer (compile B).hadamards zeroState) b
      = latticeState (L B) (dec b)

Definitions that give the statement its MEANING (a reviewer must read these):
| Definition | File | Meaning |
| V m d | LatticeFourier | vectors in (Z/m)^d |
| gen, L | LatticeFourier | L B = all sums of c_j * B_j, c_j in Z/m |
| latticeState H | LatticePure | amplitude 1/sqrt|H| on H, 0 elsewhere |
| Bits, dec | LatticeQubits | 2^(d*q) basis labels; bit t of coordinate i has weight 2^t |
| MCX, MCX.act | LatticeQubits | flip target iff all controls are 1; target not a control |
| s2, Hg | LatticeGates | s2 = sqrt(1/2); Hadamard matrix |
| hgate, hlayer | LatticeQubits | apply Hg to one qubit; to each qubit in a list |
| zeroState | LatticeQubits | amplitude 1 on all-zero label |
| applyX | LatticeQubits | apply MCX list to amplitudes, HEAD OF LIST FIRST |

How the output gets its meaning: compile returns two lists (hadamards, gates). The theorem
interprets them as: start in zeroState, apply hlayer, then applyX. This is a state-vector
model written in this project; it is not linked to an external quantum-circuit library.

Inside the theorem: compile, the two lists, and the semantics above.
Outside it: Main.lean (reading text; building B; entries reduced mod 2^q; printing control
sets and "i.t" names), the Lean interpreter that executes compile, the Python scripts,
and any mapping to real hardware or to another framework's qubit ordering.
Also trusted: the Lean kernel, imported Mathlib, and the axioms propext, Classical.choice,
Quot.sound.

## Notes
- Circuits B, C, D are direct preparations from the lattice structure; interference is not what
  removes non-lattice states in C and D. Interference does so in A (mixed point register) and in
  QFT|L^perp> = |L> (pure). The latter first needs |L^perp>, itself prepared by construction B.
- All16: H applied twice is the identity, so C = (C o H^4) o H^4. This is why the requirement
  needs a stricter definition if it is meant to say something about mechanism.
- Lean models registers as complex amplitude vectors. The gate definitions in LatticeGates.lean
  are part of what a reviewer must check. Mod-3 and mod-4 gates were also simulated in NumPy.
- Kernel replay uses Lean's own kernel on this project's modules; it trusts imported Mathlib.

## Verified run (2026-12-27, Google Colab, Lean 4.36.0, pinned Mathlib)
`bash verify.sh`: build completed (18281 jobs), no placeholders, all 17 audited theorems within
{propext, Classical.choice, Quot.sound}, kernel replay passed for all 11 modules,
ALL CHECKS PASSED. Tests: test_lean_compiler 3000/3000, test_constraints 1500/1500,
constraint_demo 8 of 512 feasible (3 H + 26 MCX), steane_demo 3 H + 9 CNOT.
benchmark.py and optimality_q1.py reproduced every number in sections F and F5 exactly; these
were run on the previous package, whose Lean and Python files are byte-identical to this one.

## Reproduce
Lean v4.36.0, Mathlib v4.36.0 (pinned in lake-manifest.json).
Do NOT run `lake update`: the manifest already pins every package by git rev, and `lake update`
re-resolves through Reservoir, which fails if that host is unreachable and can break the pin.
`lake exe cache get` needs cache.mathlib.org; `elan` needs release.lean-lang.org (the Lean
toolchain is also downloadable from github.com/leanprover/lean4/releases if that host is blocked).
    bash run.sh 2>&1 | tee run.log
    lake env lean --run Main.lean 2 "2,1;0,2"
