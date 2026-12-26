# Lattice State Compiler

[![verify](https://github.com/makb1831/lattice-state-compiler/actions/workflows/verify.yml/badge.svg)](https://github.com/makb1831/lattice-state-compiler/actions/workflows/verify.yml)

A **formally verified compiler**, written and proved in Lean 4, that turns a description of a
subgroup of (ℤ/2^q)^d into a quantum circuit preparing the **exact uniform superposition** over it.

- **Lattice mode:** given generators b₁…b_k, it prepares the uniform state over their span.
- **Constraint mode:** given A over ℤ/2^q, it prepares the uniform state over {x : Ax = 0},
  or over {x : Ax = rhs} given one solution x₀.

Correctness is a theorem for **every** input (all q, d, k), not a test result. The compiler
is an ordinary Lean function: you can run it, and the theorem covers exactly the circuit it
returns. (Printing that circuit as text, in `Main.lean`, is outside the theorem.)

| | |
|---|---|
| Lean | 4.36.0, Mathlib pinned in `lake-manifest.json` |
| Size | ~3,900 lines, 189 theorems and lemmas |
| Placeholders | none (`sorry`, `admit`, `native_decide`, `axiom`: checked by `verify.sh`) |
| Axioms | only `propext`, `Classical.choice`, `Quot.sound` (audited for 17 headline theorems) |
| Kernel replay | all 11 modules re-checked by `leanchecker` |
| Gates | Hadamard + multi-controlled X, on exactly d·q qubits |

## The main theorems

`LatticeCompiler.compile_correct`: for every basis `B`, starting from |0…0⟩, applying the
compiled Hadamards and then the compiled gates gives exactly `latticeState (L B)`, the state
with amplitude 1/√|L| on every lattice point and 0 elsewhere. The Hadamard targets are
distinct, at most d·q of them, with at most d²q³ gates.

`LatticeConstraints.compileKer_correct` / `compileEq_correct`: the same for the solution set of
A x = 0, and of A x = rhs (amplitude 1/√(number of solutions)).

Resource bounds (`compile_resources`, `compileKer_correct`, `compileEq_resources`):
12·N ≤ d(d+1)·q(q+1)(q+2) gates for the lattice and kernel compilers, plus at most d·q(q+1)/2
for the shift in `compileEq`; every gate has at most q controls; for q = 1 every gate is X or
CNOT.

The full scorecard, the definitions a reviewer must read, and the trust boundary are in
[RESULTS.md](RESULTS.md).

## Quick start

```bash
# install elan (Lean's version manager), then, inside this folder:
lake exe cache get            # downloads prebuilt Mathlib (several GB)
bash verify.sh                # build + no-placeholder check + axiom audit + kernel replay
```

Do **not** run `lake update`; the manifest pins every dependency.

Run the compiler (qubit `i.t` = bit t of coordinate i):

```bash
lake env lean --run Main.lean 2 "2,1;0,2"                 # lattice spanned by (2,1),(0,2) mod 4
lake env lean --run Main.lean ker 3 "3,5,2;1,1,1"          # solutions of A x = 0 mod 8
lake env lean --run Main.lean eq 3 "3,5,2;1,1,1" "4,6" "0,0,6"   # A x = (4,6), x0 = (0,0,6)
```

## What this is not

Please read this before citing or building on it.

- **No quantum advantage.** The measurement distribution can be sampled classically, and this
  repo proves it (`classical_sampling`). Solving linear congruences is classically easy. For
  q = 1 the states are CSS / stabilizer states, which are classically simulable. The point of
  the project is a *verified* compiler, not a faster algorithm.
- **Multi-controlled X is counted as one gate.** Breaking it into 1- and 2-qubit gates needs
  extra qubits or more gates; that decomposition is **not** formalized here.
- **Not gate-optimal.** Exhaustive search at q = 1 shows the output is optimal in 168 of 300
  random codes and +56% CNOTs in total (Steane |0⟩: 9 CNOT vs the minimum 8). SAT-based tools
  produce smaller circuits; they are not proof-assistant verified.
- **Only m = 2^q.** Other moduli are open.
- **Only modular equalities.** Inequalities are not handled, and the tool checks a given x₀
  rather than finding one.
- **Gate semantics are this project's own state-vector model**, not linked to an external
  quantum-circuit library. Command-line parsing and printing (`Main.lean`) are outside the
  theorem. See "Trust boundary" in RESULTS.md.
- `Q3329Facts/` holds small facts about ℤ/3329 and X²⁵⁶+1. It is **not** an ML-KEM
  verification.
- No novelty is claimed beyond the verified, executable compiler; the methods (row reduction
  over the local ring ℤ/2^q, duality with the annihilator) are standard. Related work is listed
  in RESULTS.md, section G.

## Repository layout

| File | Contents |
|---|---|
| `LatticeFourier.lean` | lattices, annihilators, Fourier sampling theorem |
| `LatticePure.lean` | the pure lattice state, existence via Smith normal form |
| `LatticeGates.lean`, `LatticeScorecard.lean` | small mod-3 / mod-4 circuits and checks |
| `LatticeQubits.lean` | qubit encoding, MCX semantics, controlled additions |
| `LatticeCompiler.lean` | the executable compiler and `compile_correct` |
| `LatticeConstraints.lean` | constraint mode: `compileKer`, `compileEq` |
| `Main.lean` | command-line wrapper (not covered by the theorem) |
| `Q3329Facts/` | small facts about ℤ/3329 and X²⁵⁶+1; independent of the compiler, not ML-KEM |
| `*.py` | independent checkers, benchmarks, demos |
| `verify.sh`, `run.sh` | full verification and the full test run |

## License

Apache-2.0, the same license as Mathlib. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
