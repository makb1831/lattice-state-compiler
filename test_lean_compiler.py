"""Independent check of the circuits printed by the Lean compiler (shares no code with it).
H gates act once each on distinct qubits of |0...0>, giving an equal superposition of the
2^h strings supported on those qubits. MCX gates permute basis strings. So the final state
is the uniform state on L exactly when the images of those strings are precisely L."""
import os
os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ.get('PATH', '')
import itertools, random, subprocess, sys

def lattice(q, d, basis):
    m = 2 ** q
    L = {(0,) * d}
    frontier = list(L)
    while frontier:
        x = frontier.pop()
        for b in basis:
            y = tuple((a + c) % m for a, c in zip(x, b))
            if y not in L:
                L.add(y); frontier.append(y)
    return L

def check(q, d, basis, lines):
    qb = lambda s: tuple(map(int, s.split('.')))
    had, gates = [], []
    for ln in lines:
        p = ln.split(' ')
        if p[0] == 'H':
            assert not gates, 'H after MCX'
            had.append(qb(p[1]))
        else:
            assert p[0] == 'MCX'
            ctr = [qb(c) for c in p[1].split(',') if c]
            gates.append((ctr, qb(p[2])))
    assert len(set(had)) == len(had)
    for c, t in gates:
        assert t not in c
        assert all(0 <= i < d and 0 <= j < q for i, j in c + [t])
    assert len(had) <= d * q and len(gates) <= d * d * q ** 3
    assert 12 * len(gates) <= d * (d + 1) * q * (q + 1) * (q + 2)
    assert all(len(c) <= q for c, _ in gates)
    out = []
    for bits in itertools.product((0, 1), repeat=len(had)):
        on = {h for h, b in zip(had, bits) if b}
        for c, t in gates:
            if all(x in on for x in c):
                on ^= {t}
        out.append(tuple(sum(2 ** j for j in range(q) if (i, j) in on) for i in range(d)))
    L = lattice(q, d, basis)
    assert len(out) == len(set(out)) and set(out) == L, (q, basis, lines)
    return len(had), len(gates)

def random_case(rng):
    while True:
        q, d, k = rng.randint(0, 5), rng.randint(1, 4), rng.randint(1, 5)
        if q * d <= 14:
            break
    shift = rng.choice([0, 0, 1, 2])   # force many even entries sometimes
    basis = [[(rng.randrange(2 ** q) << rng.randint(0, shift)) % 2 ** q for _ in range(d)]
             for _ in range(k)]
    return q, d, basis

def run_lean(cases, path):
    with open(path, 'w') as f:
        for q, d, B in cases:
            f.write(f"{q} {';'.join(','.join(map(str, v)) for v in B)}\n")
    r = subprocess.run(['lake', 'env', 'lean', '--run', 'Main.lean', 'batch', path],
                       capture_output=True, text=True, check=True)
    blocks, cur = [], []
    for ln in r.stdout.splitlines():
        if ln == 'END':
            blocks.append(cur); cur = []
        else:
            cur.append(ln)
    assert len(blocks) == len(cases) and not cur
    return blocks

if __name__ == '__main__':
    import tempfile, os
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(20261128)
    cases = [random_case(rng) for _ in range(n)]
    with tempfile.TemporaryDirectory() as tmp:
        blocks = run_lean(cases, os.path.join(tmp, 'cases.txt'))
    tot = 0
    for (q, d, B), lines in zip(cases, blocks):
        tot += check(q, d, B, lines)[1]
    print(f"{n} random lattices: every Lean-compiled circuit gives exactly the lattice state "
          f"and respects the gate bounds ({tot} MCX gates simulated)")
