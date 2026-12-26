import LatticeConstraints

/-! Command-line wrapper. Parsing and printing here are NOT covered by the theorem;
the circuit itself is produced by the verified `LatticeCompiler.compile`.
Usage:  lake env lean --run Main.lean q "2,1;0,2"
        lake env lean --run Main.lean batch cases.txt    (one "q basis" per line)
        lake env lean --run Main.lean ker q "A rows"             (solutions of A x = 0)
        lake env lean --run Main.lean eq q "A rows" "rhs" "x0"   (solutions of A x = rhs;
            x0 must be one solution; it is checked before anything is printed) -/

open LatticeCompiler LatticeQubits

def qname {d q : ℕ} (x : Qubit d q) : String := s!"{x.1.val}.{x.2.val}"

def printCircuit {d q : ℕ} (c : Circuit d q) : IO Unit := do
  for h in c.hadamards do
    IO.println s!"H {qname h}"
  let all : List (Qubit d q) := (List.finRange d) ×ˢ (List.finRange q)
  for g in c.gates do
    let ctrls := (all.filter (fun x => decide (x ∈ g.ctrl))).map qname
    IO.println s!"MCX {",".intercalate ctrls} {qname g.tgt}"

def runCompile (q d : ℕ) (rows : List (List ℕ)) : IO Unit := do
  let B : Fin rows.length → LatticeFourier.V (2 ^ q) d :=
    fun j i => (((rows.getD j.val []).getD i.val 0 : ℕ) : ZMod (2 ^ q))
  printCircuit (LatticeCompiler.compile B)

def parseRows (s : String) : Option (List (List ℕ)) :=
  (s.splitOn ";").mapM (fun r => (r.splitOn ",").mapM String.toNat?)

def toVec (q d : ℕ) (r : List ℕ) : LatticeFourier.V (2 ^ q) d :=
  fun i => ((r.getD i.val 0 : ℕ) : ZMod (2 ^ q))

def constraints (args : List String) : IO UInt32 := do
  let qs := args.getD 0 ""
  match qs.toNat?, parseRows (args.getD 1 "") with
  | some q, some (r :: rs) =>
    let rows := r :: rs
    let d := r.length
    if !(rows.all (fun x => x.length == d)) then
      IO.eprintln "all rows need the same length"; return 2
    let A : Fin rows.length → LatticeFourier.V (2 ^ q) d :=
      fun j => toVec q d (rows.getD j.val [])
    match args.drop 2 with
    | [] => printCircuit (LatticeConstraints.compileKer A); return 0
    | [rhsS, x0S] =>
      match parseRows rhsS, parseRows x0S with
      | some [rhs], some [x0l] =>
        if rhs.length != rows.length || x0l.length != d then
          IO.eprintln "wrong length for rhs or x0"; return 2
        let x0 := toVec q d x0l
        let ok := (List.finRange rows.length).all (fun j =>
          decide (LatticeFourier.dot (A j) x0 = ((rhs.getD j.val 0 : ℕ) : ZMod (2 ^ q))))
        if !ok then IO.eprintln "x0 is not a solution"; return 2
        printCircuit (LatticeConstraints.compileEq A x0); return 0
      | _, _ => IO.eprintln "could not read rhs or x0"; return 2
    | _ => IO.eprintln "usage: ker q A  |  eq q A rhs x0"; return 2
  | _, _ => IO.eprintln "could not read the input"; return 2

def one (qs basis : String) : IO UInt32 := do
  let parsed : Option (ℕ × List (List ℕ)) := do
    let q ← qs.toNat?
    let rows ← (basis.splitOn ";").mapM (fun r => (r.splitOn ",").mapM String.toNat?)
    pure (q, rows)
  match parsed with
  | some (q, r :: rs) =>
    if (r :: rs).all (fun x => x.length == r.length) then
      runCompile q r.length (r :: rs)
      return 0
    else
      IO.eprintln "all basis vectors need the same length"; return 2
  | _ => IO.eprintln "could not read the input"; return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["batch", path] =>
    for line in (← IO.FS.lines path) do
      match line.splitOn " " with
      | "ker" :: rest =>
        let code ← constraints rest
        if code != 0 then return code
        IO.println "END"
      | "eq" :: rest =>
        let code ← constraints rest
        if code != 0 then return code
        IO.println "END"
      | [qs, basis] =>
        let code ← one qs basis
        if code != 0 then return code
        IO.println "END"
      | _ => IO.eprintln "bad line"; return 2
    return 0
  | "ker" :: rest => constraints rest
  | "eq" :: rest => constraints rest
  | [qs, basis] => one qs basis
  | _ => IO.eprintln "usage: q \"2,1;0,2\"   or   batch cases.txt"; return 2
