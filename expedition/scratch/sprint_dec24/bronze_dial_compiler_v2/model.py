"""Two frozen timing laws for cp.async / wait_group programs. Integer arithmetic in units of 1/8 cycle.

Law S (primary, instruction level). Everything about warp issue is READ from the sm_86 binary: stall counts,
scoreboard barriers, wait masks, wait_group literals. Four physical constants are fitted:
  occ  LDS.128 occupancy of the load/store pipe
  lds  LDS result latency after it leaves the pipe
  lat  unloaded LDGSTS.128 copy latency
  gap  steady-state drain interval of one 512-byte LDGSTS.128 (the inverse copy bandwidth)
Copies obey  finish = max(leave + lat, previous finish + gap).

Law T (tile level, closed form, no binary needed). Three constants: c0, hold L, tile drain g:
  f_i = max(f_{i-1} + g, f_{dep(i)} + L),  T = c0 + f_{N-1},  f_0 = 0
where dep(i) is the last tile that some wait before read i forces to finish.
"""
import gzip
from itertools import product
from common import HERE, need

U = 8


def load_tapes(name):
    """Merge plain instructions without scoreboard waits into the stall of the previous token."""
    out = {}
    with gzip.open(HERE / name, 'rt') as fh:
        for line in fh:
            uid, *toks = line.split()
            tape = []
            for tok in toks:
                c, *v = tok.split('.')
                v = list(map(int, v))
                stall = max(v[0], 1) * U
                mask = tuple(b for b in range(6) if v[3] >> b & 1)
                if c == 'A' and not mask:
                    tape[-1][1] += stall
                    continue
                need(c in 'BEACGSQ', 'token class')
                tape.append(['BEACGSQ'.index(c), stall, v[1] if c == 'S' else v[2], mask, v[4] if c == 'Q' else 0])
            need(tape[0][0] == 0 and tape[-1][0] == 1, 'clock window')
            out[int(uid)] = tuple(map(tuple, tape))
    return out


def law_s(tape, theta):
    """Predicted cycles times 8."""
    occ, lds, lat, gap = theta
    t = pipe = 0
    fin = -(1 << 60)
    rel = [0] * 8
    group = []
    for c, stall, bar, mask, k in tape:
        for b in mask:
            if rel[b] > t:
                t = rel[b]
        if c == 4:                              # LDGSTS.128
            if t > pipe:
                pipe = t
            if rel[bar] < pipe:
                rel[bar] = pipe
            fin = max(pipe + lat, fin + gap)
        elif c == 5:                            # LDS.128
            if t > pipe:
                pipe = t
            pipe += occ
            if rel[bar] < pipe + lds:
                rel[bar] = pipe + lds
        elif c == 3:                            # commit_group
            group.append(fin)
        elif c == 6:                            # wait_group k
            j = len(group) - k - 1
            if j >= 0 and group[j] > t:
                t = group[j]
        elif c == 1:                            # second clock read; the first one is at time 0
            return t
        t += stall
    need(False, 'no end clock')


def deps(ops):
    """dep(i): last tile proven finished before read i is issued, or -1."""
    out, r, done = [], 0, 0
    for op, arg in ops:
        if op == 'R':
            out.append(done - 1)
            r += 1
        elif op == 'Q':
            done = max(done, r - arg)
    return tuple(out)


def law_t(dep, theta):
    c0, hold, g = theta
    f = []
    for i, d in enumerate(dep):
        x = f[i - 1] + g if i else 0
        f.append(max(x, f[d] + hold) if d >= 0 else x)
    return c0 + f[-1]


def loss(law, data, theta):
    s = 0.0
    for prog, t in data:
        e = law(prog, theta) / (U * t) - 1
        s += abs(e) + 20 * e * e
    return s / len(data)


def fit(law, data, start, steps=(64, 16, 4, 1)):
    """Deterministic pattern search on the 1/8-cycle lattice: all +-step moves of one or two coordinates."""
    n = len(start)
    moves = [m for m in product((-1, 0, 1), repeat=n) if 0 < sum(map(abs, m)) <= 2]
    best, val = tuple(start), loss(law, data, start)
    seen = {best}
    for step in steps:
        moved = True
        while moved:
            moved = False
            for m in moves:
                q = tuple(x + step * d for x, d in zip(best, m))
                if min(q) < 0 or q in seen:
                    continue
                seen.add(q)
                v = loss(law, data, q)
                if v < val:
                    best, val, moved = q, v, True
    return best, val
