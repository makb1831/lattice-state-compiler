"""Toy use case: restrict a search space with modular constraints.
Variables x1, x2, x3 in {0..7} (mod 8). Constraints:
    3*x1 + 5*x2 + 2*x3 = 4 (mod 8)
    x1 + x2 + x3       = 6 (mod 8)
The verified compiler (eq mode) prepares the equal superposition over ONLY the feasible points.
An optimizer (e.g. Grover-type search or QAOA mixing) could start from this state instead of
all 512 points. This demo only prepares and checks the state; it does not run an optimizer."""
import os
os.environ['PATH'] = os.path.expanduser('~/.elan/bin') + os.pathsep + os.environ.get('PATH', '')
import itertools, subprocess
from test_constraints import sim
q, d = 3, 3
A, rhs = [[3, 5, 2], [1, 1, 1]], [4, 6]
m = 2 ** q
sols = sorted(x for x in itertools.product(range(m), repeat=d)
              if all(sum(a * v for a, v in zip(r, x)) % m == t for r, t in zip(A, rhs)))
x0 = sols[0]   # one solution, found here by brute force (outside the theorem)
args = ['lake', 'env', 'lean', '--run', 'Main.lean', 'eq', str(q),
        ';'.join(','.join(map(str, r)) for r in A), ','.join(map(str, rhs)), ','.join(map(str, x0))]
lines = subprocess.run(args, capture_output=True, text=True, check=True).stdout.splitlines()
out, gates = sim(q, d, lines)
assert len(out) == len(set(out)) and sorted(out) == sols
nh = sum(l.startswith('H') for l in lines)
print(f"feasible points: {len(sols)} of {m ** d}; circuit: {nh} H + {len(gates)} MCX "
      f"(max controls {max(len(c) for c, _ in gates)}); checked: state is uniform over exactly the feasible set")
print("feasible:", sols)
