"""Reproduces the mutation test and the old-vs-new comparison, accounting for every case.
Measurements on random samples, not proofs.
Usage: python3 benchmark.py      (seed 7, 3000 cases)"""
import os
os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ.get('PATH', '')
import os, random, tempfile
from test_lean_compiler import check, random_case, run_lean
import compile_qubits as old

SEED, N = 7, 3000

def toffoli_estimate(controls):
    """Textbook V-chain estimate (NOT verified here): k>=2 controls cost 2k-3 Toffolis,
    using k-2 extra clean qubits. 0 or 1 control (X / CNOT) costs no Toffoli."""
    return sum(2 * k - 3 for k in controls if k >= 2)

def main():
    rng = random.Random(SEED)
    cases = [random_case(rng) for _ in range(N)]
    with tempfile.TemporaryDirectory() as tmp:
        blocks = run_lean(cases, os.path.join(tmp, 'c.txt'))
    for (q, d, B), ls in zip(cases, blocks):
        check(q, d, B, ls)
    print(f"sample: seed {SEED}, {N} cases, all outputs accepted by the checker")

    # comparison
    q0 = sum(q == 0 for q, _, _ in cases)
    fewer = more = equal = 0
    tot = {'new': [], 'old': []}
    for (q, d, B), ls in zip(cases, blocks):
        if q == 0:
            assert not ls
            continue
        new = [len(l.split(' ')[1].split(',')) for l in ls if l.startswith('MCX')]
        ref = [len(c) for c, _ in old.compile_qubits([tuple(v) for v in B], q)[1]]
        fewer += len(new) < len(ref); more += len(new) > len(ref); equal += len(new) == len(ref)
        tot['new'] += new; tot['old'] += ref
    print(f"comparison: {N} = {q0} excluded (q=0: no qubits, old script not run) + "
          f"{fewer} new fewer MCX + {more} new MORE MCX + {equal} equal")
    assert q0 + fewer + more + equal == N
    for name, ks in tot.items():
        print(f"  {name}: MCX {len(ks)}, total controls {sum(ks)}, max controls {max(ks)}, "
              f"Toffoli estimate {toffoli_estimate(ks)}")

    # mutation: delete one printed line
    empty = tried = rejected = h_tried = h_rejected = 0
    for (q, d, B), ls in zip(cases, blocks):
        if not ls:
            empty += 1
            continue
        for only_h in (False, True):
            idx = [i for i, l in enumerate(ls) if not only_h or l.startswith('H')]
            if not idx:
                continue
            i = rng.choice(idx)
            try:
                check(q, d, B, ls[:i] + ls[i + 1:]); bad = False
            except AssertionError:
                bad = True
            if only_h:
                h_tried += 1; h_rejected += bad
            else:
                tried += 1; rejected += bad
    print(f"mutation: {N} = {empty} with empty circuit (nothing to delete) + {tried} mutated")
    print(f"  delete any one line: rejected {rejected}/{tried}")
    print(f"  delete one H:        rejected {h_rejected}/{h_tried} "
          f"(circuits with no H skipped: {tried - h_tried})")
    assert empty + tried == N

if __name__ == '__main__':
    main()
