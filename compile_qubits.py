"""Basis over Z/2^q -> explicit H + multi-controlled-X gate list, following the steps of
LatticeQubits.lean. This Python is TESTED here, not verified in Lean.
Usage: python3 compile_qubits.py              (self-test)
       python3 compile_qubits.py 2 "2,1;0,2"  (q=2: print gates for this basis)"""
import itertools as it, random, sys
from lattice_compiler import compile_lattice

def compile_qubits(basis, q):
    m, d = 2**q, len(basis[0])
    g, U = compile_lattice(basis, m)
    r = [gi.bit_length() - 1 for gi in g]
    hs = [(i, t) for i in range(d) for t in range(r[i], q)]
    A = [row[:] for row in U]; ops = []          # elimination steps taking U to I
    def add(i, j, c):
        c %= m
        if c:
            A[i] = [(a + c*b) % m for a, b in zip(A[i], A[j])]; ops.append(("add", i, j, c))
    def scale(i, u):
        if u % m != 1 % m:
            A[i] = [(u*a) % m for a in A[i]]; ops.append(("scale", i, u % m))
    for p in range(d):
        if A[p][p] % 2 == 0:
            add(p, next(k for k in range(p+1, d) if A[k][p] % 2), 1)
        scale(p, pow(A[p][p], -1, m))
        for k in range(d):
            if k != p: add(k, p, -A[k][p])
    assert A == [[int(i == j) % m for j in range(d)] for i in range(d)]
    gates = []                                    # (controls, target)
    def inc(i, s, C):
        if s < q:
            inc(i, s+1, C | {(i, s)})
            if (i, s) not in C: gates.append((C, (i, s)))
    def add_const(i, C, c):
        for s in range(q):
            if (c % m) >> s & 1: inc(i, s, C)
    for op in reversed(ops):                      # apply the inverses in reverse order
        if op[0] == "add":
            _, i, j, c = op
            for t in range(q): add_const(i, frozenset({(j, t)}), ((-c) % m) << t)
        else:
            _, i, u = op
            w = (pow(u, -1, m) - 1) % m
            for t in reversed(range(q)): add_const(i, frozenset({(i, t)}), w << t)
    return hs, gates

def check(basis, q):
    m, d, k = 2**q, len(basis[0]), len(basis)
    hs, gates = compile_qubits(basis, q)
    assert len(hs) <= d*q and len(gates) <= d*(d+1)*q**3, "gate bound violated"
    out = []
    for bits in it.product([0, 1], repeat=len(hs)):
        b = {(i, t): 0 for i in range(d) for t in range(q)}
        b.update(zip(hs, bits))
        for C, x in gates:
            if all(b[c] for c in C): b[x] ^= 1
        out.append(tuple(sum(b[i, t] << t for t in range(q)) for i in range(d)))
    L = {tuple(sum(c[j]*basis[j][i] for j in range(k)) % m for i in range(d))
         for c in it.product(range(m), repeat=k)}
    # H^n gives 2^n equal amplitudes; gates permute them. So bijection onto L = correct state.
    assert len(out) == len(set(out)) and set(out) == L, (basis, q)
    return hs, gates

if __name__ == "__main__":
    if len(sys.argv) == 3:
        q = int(sys.argv[1])
        B = [tuple(map(int, v.split(","))) for v in sys.argv[2].split(";")]
        hs, gates = check(B, q)
        name = lambda x: f"c{x[0]}.bit{x[1]}"
        for x in hs: print("H  ", name(x))
        for C, x in gates: print("MCX", sorted(map(name, C)), "->", name(x))
        print(f"{len(hs)} H, {len(gates)} MCX; output checked = exact lattice state")
    else:
        random.seed(2); N = 3000
        for _ in range(N):
            q = random.randint(1, 4); d = random.randint(1, 3 if q < 4 else 2)
            k = random.randint(1, 3)
            check([tuple(random.randrange(2**q) for _ in range(d)) for _ in range(k)], q)
        print(f"PASS: {N} random lattices (q<=4, d<=3): exact state and gate bound")
