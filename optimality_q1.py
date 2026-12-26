"""q = 1: compare the Lean compiler's CNOT count and depth with the EXACT minimum,
found by breadth-first search over all H + CNOT circuits (any H positions).
State = uniform superposition over the row space of a binary matrix; a CNOT c->t adds
column c to column t. Exhaustive, so feasible only for small n."""
import os
os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ.get('PATH', '')
import itertools, random, subprocess, tempfile, os
from collections import deque

def rref(rows, n):
    rows = [r for r in rows if r]
    out, col = [], n - 1
    rows = list(rows)
    basis = []
    for c in range(n - 1, -1, -1):
        piv = next((r for r in rows if (r >> c) & 1), None)
        if piv is None: continue
        rows.remove(piv)
        rows = [r ^ piv if (r >> c) & 1 else r for r in rows]
        basis = [b ^ piv if (b >> c) & 1 else b for b in basis]
        basis.append(piv)
    return tuple(sorted(basis))

def cnot(sub, c, t, n):
    return rref([r ^ (((r >> c) & 1) << t) for r in sub], n)

def layers(n):
    """All non-empty sets of disjoint CNOTs (for depth search)."""
    res = []
    def rec(free, cur):
        if cur: res.append(list(cur))
        if not free: return
        f = min(free)
        rec(free - {f}, cur)          # f idle
        for g in free - {f}:
            for c, t in ((f, g), (g, f)):
                rec(free - {f, g}, cur + [(c, t)])
    rec(frozenset(range(n)), [])
    return res

def exact(target, n, r, by_depth=False):
    starts = {rref([1 << i for i in S], n) for S in itertools.combinations(range(n), r)}
    if target in starts: return 0
    moves = layers(n) if by_depth else [[(c, t)] for c in range(n) for t in range(n) if c != t]
    dist = {s: 0 for s in starts}
    dq = deque(starts)
    while dq:
        s = dq.popleft()
        for mv in moves:
            u = s
            for c, t in mv: u = cnot(u, c, t, n)
            if u not in dist:
                dist[u] = dist[s] + 1
                if u == target: return dist[u]
                dq.append(u)
    raise RuntimeError

def ours(rows_list, n):
    tmp = tempfile.mkdtemp(); p = os.path.join(tmp, 'c.txt')
    with open(p, 'w') as f:
        for rows in rows_list:
            f.write("1 " + ";".join(",".join(str((r >> i) & 1) for i in range(n)) for r in rows) + "\n")
    out = subprocess.run(['lake','env','lean','--run','Main.lean','batch',p],
                         capture_output=True, text=True, check=True).stdout
    res, cur = [], []
    for ln in out.splitlines():
        if ln == 'END': res.append(cur); cur = []
        else: cur.append(ln)
    stats = []
    for ls in res:
        g = [(int(l.split()[1].split('.')[0]), int(l.split()[2].split('.')[0])) for l in ls if l[0] == 'M']
        busy = [0] * n; depth = 0
        for c, t in g:
            lv = max(busy[c], busy[t]) + 1; busy[c] = busy[t] = lv; depth = max(depth, lv)
        stats.append((len(g), depth))
    return stats

if __name__ == '__main__':
    n = 7
    steane = [int(s[::-1], 2) for s in ["1010101", "0110011", "0001111"]]
    (cn, dp), = ours([steane], n)
    T = rref(steane, n)
    print(f"Steane [[7,1,3]] |0>: ours {cn} CNOT, depth {dp};  exact minimum "
          f"{exact(T, n, 3)} CNOT, minimum depth {exact(T, n, 3, by_depth=True)}")
    rng = random.Random(1202)
    cases = []
    for _ in range(300):
        nn = rng.randint(3, 6); r = rng.randint(1, nn - 1)
        while True:
            rows = [rng.randrange(1, 2 ** nn) for _ in range(r)]
            if len(rref(rows, nn)) == r: break
        cases.append((nn, r, rows))
    tot_o = tot_e = opt = 0; worst = 0
    for nn in range(3, 7):
        sub = [c for c in cases if c[0] == nn]
        st = ours([c[2] for c in sub], nn)
        for (_, r, rows), (cn, _) in zip(sub, st):
            e = exact(rref(rows, nn), nn, r)
            tot_o += cn; tot_e += e; opt += cn == e; worst = max(worst, cn - e)
            assert cn >= e
    print(f"300 random binary codes (n = 3..6): ours optimal in {opt}/300; "
          f"total CNOT ours {tot_o} vs minimum {tot_e} (+{100*(tot_o-tot_e)/tot_e:.0f}%); "
          f"worst case +{worst}")
