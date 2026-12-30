"""Minimum-depth CSS CNOT schedules via SAT. A budget timeout means unknown."""
import argparse
from itertools import combinations
import json
from pathlib import Path
import random
import sys
from time import perf_counter
from pysat.solvers import Solver


def minimum(rows):
    columns = {q: [] for r in rows for q in r}
    for i, row in enumerate(rows):
        for q in row:
            columns[q].append(i)
    return max(map(len, rows + list(columns.values())))


def attempt(x, z, depth, seed=0, budget=10000, name='cadical195', fixed_order=None):
    """Construct a schedule or return None. fixed_order gives additional precedence chains."""
    rows = x + z
    columns = {q: [] for row in rows for q in row}
    for i, row in enumerate(rows):
        for q in row:
            columns[q].append(i)
    randomizer = random.Random(seed)
    edges = [(i, q) for i, row in enumerate(rows) for q in sorted(row)]
    if seed:
        randomizer.shuffle(edges)
    cnf = []
    indices = {}
    done = {}
    next_id = 0

    def fresh():
        nonlocal next_id
        next_id += 1
        return next_id

    def amo(group):
        cnf.extend([-a, -b] for a, b in combinations(group, 2))

    # Monotone thresholds. done[i,q][t] means that edge has fired by t.
    for e in edges:
        slots = indices[e] = [fresh() for _ in range(depth)]
        cnf.append(slots)
        amo(slots)
        prefix = done[e] = [slots[0]] + [fresh() for _ in range(depth - 2)] + [-slots[-1]]
        for t in range(1, depth - 1):
            a, b, c = prefix[t - 1], slots[t], prefix[t]
            cnf.extend([[-a, c], [-b, c], [a, b, -c]])

    def conflict(group):
        for t in range(depth):
            active = [indices[e][t] for e in group]
            amo(active)
            if len(group) == depth:
                cnf.append(active)

    for i, row in enumerate(rows):
        conflict([(i, q) for q in row])
    for q, col in sorted(columns.items()):
        conflict([(i, q) for i in col])

    def precedes(a, b, when):
        # b<=t implies a<=t-1 whenever this orientation is selected.
        for t in range(depth):
            cnf.append(([-when] if when else []) + ([-done[b][t]] if t + 1 < depth else []) + ([done[a][t-1]] if t else []))

    if fixed_order:
        for i, chain in fixed_order.items():
            for q, r in zip(chain, chain[1:]):
                precedes((i, q), (i, r), None)

    # Toggle transfer to a Z ancilla exactly when a shared incidence is X-first.
    for i, a in enumerate(x):
        for j, b in enumerate(z, len(x)):
            common = sorted(set(a).intersection(b))
            if not common:
                continue
            if len(common) % 2:
                raise ValueError('Noncommuting pair')
            parity = None
            for t, q in enumerate(common):
                cond = parity if t == len(common) - 1 else fresh()
                precedes((i, q), (j, q), cond)
                precedes((j, q), (i, q), -cond)
                if parity is None:
                    parity = cond
                elif t != len(common) - 1:
                    u, v, w = parity, cond, fresh()
                    cnf.extend([[-u,-v,-w],[-u,v,w],[u,-v,w],[u,v,-w]])
                    parity = w

    with Solver(name=name, bootstrap_with=cnf) as solver:
        if budget:
            solver.conf_budget(budget)
        status = solver.solve_limited() if budget else solver.solve()
        print('depth', depth, 'seed', seed, 'SAT', status, solver.accum_stats(), file=sys.stderr)
        if status:
            model = set(solver.get_model())
            schedule = [[list(e) for e in sorted(edges) if indices[e][t] in model] for t in range(depth)]
            return [layer for layer in schedule if layer]
    return None


def get_schedule(x, z, depth=None, seed=0, budget=10000, name='cadical195', fixed_order=None):
    for t in [depth] if depth else range(minimum(x+z), minimum(x)+minimum(z)+1):
        schedule = attempt(x,z,t,seed,budget,name,fixed_order)
        if schedule:
            return schedule
    raise RuntimeError('No schedule found within budget')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--depth', type=int)
    parser.add_argument('--budget', type=int, default=10000)
    parser.add_argument('--seed', type=int, default=0)
    parser.add_argument('--solver', default='cadical195')
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    doc = data.get('checks', data)
    start = perf_counter()
    doc['schedule'] = get_schedule(doc['X'],doc['Z'],args.depth,args.seed,args.budget,args.solver)
    print('schedule', list(map(len,doc['schedule'])), 'seconds', round(perf_counter()-start,3), file=sys.stderr)
    args.output.write_text(json.dumps(doc,indent=1)+'\n')
