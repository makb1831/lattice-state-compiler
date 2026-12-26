"""Basis + modulus -> (g, U) with L = U * (g_1 Z_m x ... x g_d Z_m).
TESTED numerically here; this Python code is NOT verified in Lean."""
import itertools as it, math, random

def diagonalise(A):
    """Integer row/column operations. Returns (diag, Pinv) with P*A*Q diagonal."""
    A = [r[:] for r in A]; d, n = len(A), len(A[0])
    Pinv = [[int(i == j) for j in range(d)] for i in range(d)]
    def row_swap(i, j):
        A[i], A[j] = A[j], A[i]
        for r in Pinv: r[i], r[j] = r[j], r[i]
    def row_add(i, j, c):            # row_i += c * row_j
        A[i] = [a + c*b for a, b in zip(A[i], A[j])]
        for r in Pinv: r[j] -= c * r[i]
    for t in range(min(d, n)):
        while True:
            nz = [(abs(A[i][j]), i, j) for i in range(t, d) for j in range(t, n) if A[i][j]]
            if not nz: break
            _, i, j = min(nz)
            row_swap(t, i)
            for r in A: r[t], r[j] = r[j], r[t]
            for i in range(t+1, d): row_add(i, t, -(A[i][t] // A[t][t]))
            for j in range(t+1, n):
                q = A[t][j] // A[t][t]
                for r in A: r[j] -= q * r[t]
            if all(A[i][t] == 0 for i in range(t+1, d)) and all(A[t][j] == 0 for j in range(t+1, n)):
                break
    return [A[i][i] if i < n else 0 for i in range(d)], Pinv

def compile_lattice(basis, m):
    d = len(basis[0])
    # columns: basis vectors, then m*I
    A = [[b[i] for b in basis] + [m*int(i == j) for j in range(d)] for i in range(d)]
    diag, Pinv = diagonalise(A)
    g = [math.gcd(s, m) for s in diag]
    return g, [[x % m for x in r] for r in Pinv]

def check(basis, m):
    d, k = len(basis[0]), len(basis)
    g, U = compile_lattice(basis, m)
    ap = lambda z: tuple(sum(U[i][j]*z[j] for j in range(d)) % m for i in range(d))
    L = {tuple(sum(c[j]*basis[j][i] for j in range(k)) % m for i in range(d))
         for c in it.product(range(m), repeat=k)}
    assert len({ap(z) for z in it.product(range(m), repeat=d)}) == m**d, "U not invertible"
    built = [ap(z) for z in it.product(*[range(0, m, gi) for gi in g])]
    assert len(built) == len(set(built)) and set(built) == L, (basis, m, g, U)

if __name__ == "__main__":
    for B, m in [([(2,1),(0,1)],3), ([(2,1),(0,2)],4)]:
        print(B, "mod", m, "-> g, U =", compile_lattice(B, m)); check(B, m)
    random.seed(1); N = 5000
    for _ in range(N):
        m = random.randint(2, 12); d = random.randint(1, 3); k = random.randint(1, 3)
        check([tuple(random.randrange(m) for _ in range(d)) for _ in range(k)], m)
    print(f"PASS: {N} random lattices (m<=12, d<=3, k<=3), checked exhaustively")
