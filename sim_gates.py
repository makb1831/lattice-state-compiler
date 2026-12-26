"""NumPy simulation of the two 4-qubit circuits, written independently of the Lean code."""
import numpy as np
H = np.array([[1,1],[1,-1]])/np.sqrt(2); I = np.eye(2)
a, b = np.sqrt(2/3), np.sqrt(1/3); RY = np.array([[a,-b],[b,a]])
P0, P1, X = np.diag([1,0]), np.diag([0,1]), np.array([[0,1],[1,0]])
def kron(ops):
    M = np.eye(1)
    for i in range(4): M = np.kron(M, ops.get(i, I))
    return M
one = lambda G,i: kron({i:G})
c0  = lambda G,c,t: kron({c:P0, t:G}) + kron({c:P1})
cx  = lambda c,t: kron({c:P0}) + kron({c:P1, t:X})
def run(gates):
    v = np.zeros(16); v[0] = 1
    for G in gates: v = G @ v
    return v**2
for name, gates, basis, m in [
  ("mod3", [one(RY,0), c0(H,0,1), one(RY,2), c0(H,2,3)], [(2,1),(0,1)], 3),
  ("mod4", [one(H,2), one(H,3), cx(3,0)],              [(2,1),(0,2)], 4)]:
    L = {tuple((c*basis[0][i]+e*basis[1][i])%m for i in range(2)) for c in range(m) for e in range(m)}
    P = run(gates)
    ideal = np.array([1/len(L) if (n>>2, n&3) in L else 0 for n in range(16)])
    assert np.allclose(P, ideal, atol=1e-12)
    print(name, "PASS:", [format(n,"04b") for n in range(16) if P[n]>1e-12], "each", round(1/len(L),4))
