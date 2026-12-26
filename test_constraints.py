"""Independent check of the constraint compilers (shares no code with Lean).
Random A, q, d; x0 random so A x = rhs is solvable. Brute-force all solutions; simulate the
printed circuit on every H-pattern; require the outputs to be exactly the solution set,
each once (so the state is uniform over the solutions)."""
import os
os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ.get('PATH', '')
import itertools, random, subprocess, sys, tempfile, os

def sim(q, d, lines):
    qb = lambda s: tuple(map(int, s.split('.')))
    had, gates = [], []
    for ln in lines:
        p = ln.split(' ')
        if p[0] == 'H':
            assert not gates; had.append(qb(p[1]))
        else:
            gates.append(([qb(c) for c in p[1].split(',') if c], qb(p[2])))
    assert len(set(had)) == len(had)
    out = []
    for bits in itertools.product((0, 1), repeat=len(had)):
        on = {h for h, b in zip(had, bits) if b}
        for c, t in gates:
            if all(x in on for x in c): on ^= {t}
        out.append(tuple(sum(2 ** j for j in range(q) if (i, j) in on) for i in range(d)))
    return out, gates

def main(n, seed):
    rng = random.Random(seed)
    cases = []
    while len(cases) < n:
        q, d, k = rng.randint(1, 4), rng.randint(1, 4), rng.randint(1, 4)
        if q * d > 12: continue
        m = 2 ** q
        A = [[rng.randrange(m) << rng.choice([0, 0, 1]) for _ in range(d)] for _ in range(k)]
        A = [[a % m for a in r] for r in A]
        x0 = [rng.randrange(m) for _ in range(d)]
        rhs = [sum(a * x for a, x in zip(r, x0)) % m for r in A]
        mode = rng.choice(['ker', 'eq'])
        cases.append((mode, q, d, A, rhs, x0))
    tmp = tempfile.mkdtemp()
    path = os.path.join(tmp, 'c.txt')
    with open(path, 'w') as f:
        for mode, q, d, A, rhs, x0 in cases:
            rows = ';'.join(','.join(map(str, r)) for r in A)
            f.write(f"ker {q} {rows}\n" if mode == 'ker' else
                    f"eq {q} {rows} {','.join(map(str, rhs))} {','.join(map(str, x0))}\n")
    r = subprocess.run(['lake', 'env', 'lean', '--run', 'Main.lean', 'batch', path],
                       capture_output=True, text=True, check=True)
    blocks, cur = [], []
    for ln in r.stdout.splitlines():
        if ln == 'END': blocks.append(cur); cur = []
        else: cur.append(ln)
    assert len(blocks) == n
    for (mode, q, d, A, rhs, x0), ls in zip(cases, blocks):
        m = 2 ** q
        target = rhs if mode == 'eq' else [0] * len(A)
        sols = {x for x in itertools.product(range(m), repeat=d)
                if all(sum(a * v for a, v in zip(row, x)) % m == t for row, t in zip(A, target))}
        out, gates = sim(q, d, ls)
        assert len(out) == len(set(out)) and set(out) == sols, (mode, q, A, rhs)
        assert all(len(c) <= q for c, _ in gates)
    print(f"{n} random constraint systems (seed {seed}): every circuit gives exactly the "
          f"uniform superposition over the solutions")

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1500, 20261202)
