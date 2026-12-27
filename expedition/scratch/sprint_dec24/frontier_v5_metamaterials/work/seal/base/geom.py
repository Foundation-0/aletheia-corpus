"""Finite specimens and the text interface to lattice_solver (nonlinear collapse and fracture)."""
import io
import math
import subprocess
import numpy as np
from kfield import STEPS, S3


def specimen(rule, L, nx, ny, thick):
    """nx cells wide, ny rows high patch of spacing L, dangling struts pruned"""
    W, H = nx * L, ny * L * S3 / 2
    pts = {}
    for j in range(ny + 1):
        for i in range(-ny, nx + ny + 1):
            x = (i + 0.5 * j) * L
            if -1e-6 <= x <= W + 1e-6:
                pts[(i, j)] = (x, j * L * S3 / 2)
    E = []
    for (i, j) in pts:
        for f, d in enumerate(STEPS):
            q, w = (i + d[0], j + d[1]), rule(f, i, j)
            if q in pts and w > 0:
                E.append(((i, j), q, w * thick))
    while True:
        deg = {}
        for a, b, _ in E:
            deg[a], deg[b] = deg.get(a, 0) + 1, deg.get(b, 0) + 1
        bad = {k for k, v in deg.items() if v == 1 and 0 < k[1] < ny}
        if not bad:
            break
        E = [e for e in E if e[0] not in bad and e[1] not in bad]
    names = sorted(deg, key=lambda k: (k[1], pts[k][0]))
    idx = {k: n for n, k in enumerate(names)}
    struts = sorted((min(idx[a], idx[b]), max(idx[a], idx[b]), t) for a, b, t in E)
    return dict(nodes=np.array([pts[k] for k in names]), struts=struts, W=W, H=H)


def crack(g, x0, x1, yc):
    P, E = g['nodes'], []
    for a, b, t in g['struts']:
        ya, yb = P[a][1] - yc, P[b][1] - yc
        if ya * yb < 0 and x0 <= P[a][0] + (P[b][0] - P[a][0]) * ya / (ya - yb) <= x1:
            continue
        E.append((a, b, t))
    return dict(g, struts=E)


def solver_input(g, mode, mat, ctl, ne):
    """mode: tension or compression between clamped grips; ne: elements per strut"""
    P, H, st, tol = np.asarray(g['nodes']), g['H'], g['struts'], 1e-6
    sign = 1.0 if mode == 'tension' else -1.0
    nodes, els = [(x, y, -1) for x, y in P], []
    for s, (a, b, t) in enumerate(st):
        prev = a
        for k in range(1, ne + 1):
            if k < ne:
                nodes.append((*(P[a] + (P[b] - P[a]) * (k / ne)), s))
                cur = len(nodes) - 1
            else:
                cur = b
            els.append((prev, cur, s, k - 1, ne, t))
            prev = cur
    fix = [[0, 0, 0] for _ in nodes]
    val = [0.0] * len(nodes)
    for n, (x, y, s) in enumerate(nodes):
        if y < tol or y > H - tol:
            fix[n][1] = 1
            fix[n][2] = 1 if s < 0 else 0
            val[n] = sign * H if y > H - tol else 0.0
    for yy in (0.0, H):
        fix[min((abs(P[i][0] - g['W'] / 2), i) for i in range(len(P)) if abs(P[i][1] - yy) < tol)[1]][0] = 1
    o = io.StringIO()
    o.write("%r %r %r %r %r %d\n" % mat)
    o.write("%r %r %r %r %r %r %d\n" % ctl)
    o.write(f"{len(nodes)} {len(els)} {len(st)} {len(P)}\n")
    for (x, y, s), f, v in zip(nodes, fix, val):
        o.write(f"{float(x)!r} {float(y)!r} {f[0]} {f[1]} {f[2]} 0.0 {float(v)!r} 0.0 {s}\n")
    for a, b, s, p, m, t in els:
        o.write(f"{a} {b} {s} {p} {m} {float(t)!r}\n")
    o.write("0 \n")
    return o.getvalue()


def run(text, exe, timeout=50):
    r = subprocess.run([exe], input=text, capture_output=True, text=True, timeout=timeout)
    if r.returncode:
        raise RuntimeError(f"solver exit {r.returncode}: {r.stderr[-200:]}")
    h = np.array([[float(v) for v in x.split()[1:]] for x in r.stdout.splitlines() if x.startswith('H ')])
    return h, any(x.startswith('FAIL') for x in r.stdout.splitlines())


def summary(h, g, rho, sy):
    """dimensionless curve data: stress and energy are divided by sigma_y rho"""
    V, work = g['W'] * g['H'], float(np.trapezoid(h[:, 1], h[:, 0]))
    s = np.abs(h[:, 1]) / V
    book = h[-1, 3] + h[-1, 4] + h[-1, 5] + h[-1, 6]
    return dict(E=float(s[1] / h[1, 0]), peak=float(s.max() / (sy * rho)), at=float(h[s.argmax(), 0]),
                end=float(h[-1, 0]), sea=abs(work) / V / (sy * rho), broken=int(h[-1, 2]),
                ledger=float((work - book) / work))
