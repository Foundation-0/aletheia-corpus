"""Arm D (EXP-Q123 / Track S256): fluid-surge routing on chaotic dead-end mazes.

Pure Python standard library only.  Run:  python3 -I -B fluid_physarum_sim.py [--out FILE] [--quick]

Operators compared on unit s->t flow (resistance of an edge = its length L_e):
  Darcy         p=2   q_e = G_e (P_u - P_v), G_e = 1/L_e               (Thomson / Poiseuille)
  Turbulent     p=3   argmin sum L_e |q_e|^3 by stability-damped IRLS  (Darcy-Weisbach)
  IRLS p-sweep  p in {1.5, 2, 3, 4, 6} with optimal damping h <= 1/(p-1)
  Physarum      p->1+ dD_e/dt = |q_e| - gamma D_e, G_e = D_e / L_e     (Tero 2007; Bonifaci 2012)
  Back-pressure       (a) reflected-pulse leaf peeling (2 evals/pruned edge) + core Dijkstra,
                      single-query & amortized over Q=10 queries; plus
                      (b) compressible damped acoustic-wavefront transient on the blind-trap
                      corridor (symplectic leapfrog momentum-continuity PDE).
  B0 BFS / B1 Dijkstra   early-stopped at the sink, counting edge & dead-branch evaluations.

Honesty notes encoded below:
  * Dead-end trees carry EXACTLY zero flux in any conservative steady flow, so the iterations run on
    the compacted active 2-core (exact reduction); the FINAL flow is re-solved on the FULL graph and
    the conservation residual |Bq - s|_inf is measured there.
  * Steady-state Darcy/Turbulent/Physarum models are incompressible; acoustic back-pressure is
    measured both via reflection-peeling evaluation accounting (single-query vs amortized) and via
    an explicit damped acoustic-wavefront PDE on the wide-entrance blind-trap corridor. No P=NP claim.
"""
import heapq
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

SCHEMA = "s256.armD.results.v1"
INF = float("inf")
DEAD_FRACS = (0.50, 0.55, 0.60, 0.65, 0.70, 0.75)
FULL_GRID = tuple((v, DEAD_FRACS[s % 6], s) for v in (80, 160, 300) for s in range(10))
QUICK_GRID = ((100, 0.4, 0), (100, 0.8, 1))
SWEEP_GRAPHS = ((80, 0.6, 0), (160, 0.6, 1), (300, 0.7, 2))
EXACT_GRAPHS = ((18, 0.4, 0), (22, 0.6, 1), (24, 0.8, 2))
KG_D1_TOL = 1e-10
KG_D2_TOL = 1e-6
KG_D3_FRAC = 0.05
PHYS_H = 0.75
PHYS_GAMMA = 1.0
PHYS_MAXIT = 4000
PHYS_STOP = 1e-9
CG_TOL = 1e-12
D_FLOOR = 1e-30
Q_QUERIES = 10


# ----------------------------------------------------------------------------- graphs
class Graph:
    """Undirected weighted graph. edges[e] = (u, v, L) with positive integer length L>=1."""

    def __init__(self, n, edges, s, t):
        self.n = n
        self.edges = list(edges)
        self.s = s
        self.t = t
        self.adj = [[] for _ in range(n)]
        for e, (u, v, _) in enumerate(self.edges):
            self.adj[u].append((v, e))
            self.adj[v].append((u, e))

    def without_edges(self, drop):
        keep = [x for i, x in enumerate(self.edges) if i not in drop]
        return Graph(self.n, keep, self.s, self.t)


def maze_graph(n_vertices, dead_frac, seed):
    """4 chained rooms (random corridor trees + cycles) joined by 1-2 bridge edges (bottlenecks),
    plus dead-end trees on dead_frac*V extra vertices.  Returns (Graph, bridge_edge_ids)."""
    rng = random.Random(seed * 7919 + n_vertices * 31 + int(round(dead_frac * 100)))
    vd = int(round(n_vertices * dead_frac))
    vc = n_vertices - vd
    rooms = 4
    base = max(3, vc // rooms)
    sizes = [base] * rooms
    sizes[-1] = max(3, vc - base * (rooms - 1))
    seen = {}
    edges = []

    def add(a, b):
        if a == b:
            return None
        key = (min(a, b), max(a, b))
        if key in seen:
            return None
        seen[key] = len(edges)
        edges.append((a, b, rng.randint(1, 9)))
        return seen[key]

    node = 0
    room_ids = []
    for size in sizes:
        ids = list(range(node, node + size))
        node += size
        for i in range(1, len(ids)):  # stringy tree => long corridors
            add(ids[i], ids[i - 1 - rng.randrange(min(i, 3))])
        for _ in range(int(0.7 * len(ids))):  # cycles => parallel alternatives
            a, b = rng.sample(ids, 2)
            add(a, b)
        room_ids.append(ids)
    bridges = []
    for r in range(rooms - 1):
        for _ in range(1 + (rng.random() < 0.5)):
            e = add(rng.choice(room_ids[r]), rng.choice(room_ids[r + 1]))
            if e is not None:
                bridges.append(e)
    last_dead = None
    for _ in range(vd):  # dead-end trees: branching + long dead corridors
        new = node
        node += 1
        if last_dead is not None and rng.random() < 0.5:
            add(last_dead, new)
        else:
            add(rng.randrange(new), new)
        last_dead = new
    g = Graph(node, edges, room_ids[0][0], room_ids[-1][-1])
    return g, bridges


def peel(g, protect):
    """Reflection pruning: iteratively remove degree-1 vertices not in `protect`.
    Returns (removed flags, pulse evaluations = 2 per pruned edge)."""
    n = g.n
    deg = [len(a) for a in g.adj]
    removed = [False] * n
    stack = [u for u in range(n) if deg[u] == 1 and u not in protect]
    evals = 0
    while stack:
        u = stack.pop()
        if removed[u]:
            continue
        removed[u] = True
        for v, _ in g.adj[u]:
            if not removed[v]:
                evals += 2
                deg[v] -= 1
                if deg[v] == 1 and v not in protect:
                    stack.append(v)
    return removed, evals


def dead_edge_flags(g):
    removed, _ = peel(g, {g.s, g.t})
    return [removed[u] or removed[v] for (u, v, _) in g.edges], removed


def dijkstra(g, src, target=None, allowed=None):
    """Returns dist, parent, evals (edge relaxations examined), settled order, evals_by_vertex."""
    dist = [INF] * g.n
    parent = [-1] * g.n
    done = [False] * g.n
    dist[src] = 0
    heap = [(0, src)]
    evals = 0
    order = []
    ev_by = {}
    while heap:
        d, u = heapq.heappop(heap)
        if done[u]:
            continue
        done[u] = True
        order.append(u)
        if u == target:
            break
        cnt = 0
        for v, e in g.adj[u]:
            if allowed is not None and not allowed[v]:
                continue
            cnt += 1
            nd = d + g.edges[e][2]
            if nd < dist[v]:
                dist[v] = nd
                parent[v] = u
                heapq.heappush(heap, (nd, v))
        evals += cnt
        ev_by[u] = cnt
    return dist, parent, evals, order, ev_by


def bfs(g, src, target):
    seen = [False] * g.n
    parent = [-1] * g.n
    seen[src] = True
    queue = [src]
    head = 0
    evals = 0
    ev_by = {}
    expanded = []
    while head < len(queue):
        u = queue[head]
        head += 1
        if u == target:
            break
        expanded.append(u)
        ev_by[u] = len(g.adj[u])
        for v, _ in g.adj[u]:
            evals += 1
            if not seen[v]:
                seen[v] = True
                parent[v] = u
                queue.append(v)
    return seen[target], parent, evals, ev_by, expanded


def path_vertices(parent, src, target):
    out = []
    u = target
    while u != -1:
        out.append(u)
        if u == src:
            return out
        u = parent[u]
    return None


def path_cost(g, verts):
    pos = {}
    for _, (u, v, L) in enumerate(g.edges):
        pos[(u, v)] = L
        pos[(v, u)] = L
    return sum(pos[(verts[i], verts[i + 1])] for i in range(len(verts) - 1))


def sp_edge_flags(g):
    """Edge on SOME shortest s-t path (exact integer test)."""
    ds = dijkstra(g, g.s)[0]
    dt = dijkstra(g, g.t)[0]
    d = ds[g.t]
    flags = []
    for (u, v, L) in g.edges:
        flags.append(ds[u] + L + dt[v] == d or ds[v] + L + dt[u] == d)
    return flags, d


def components_connect(g, a, b):
    seen = {a}
    stack = [a]
    while stack:
        u = stack.pop()
        for v, _ in g.adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return b in seen


# ----------------------------------------------------------------------------- linear algebra
class _CompactCG:
    """Compact active-core Jacobi-preconditioned Conjugate Gradient solver.

    Compacts active non-sink vertices into 0..k-1 once, eliminating dead-vertex branches and
    repeated allocations across warm-started Physarum / IRLS iterations.
    """

    def __init__(self, g, active=None):
        n, s, t, adj = g.n, g.s, g.t, g.adj
        on = active if active is not None else [True] * n
        verts = [u for u in range(n) if on[u] and u != t]
        vmap = [-1] * n
        for i, u in enumerate(verts):
            vmap[u] = i
        k = len(verts)
        nbrs = []
        sink_edges = []
        for u in verts:
            nb = []
            se = []
            for v, e in adj[u]:
                if not on[v]:
                    continue
                if v == t:
                    se.append(e)
                else:
                    nb.append((vmap[v], e))
            nbrs.append(tuple(nb))
            sink_edges.append(tuple(se))
        self.n = n
        self.k = k
        self.s_idx = vmap[s]
        self.verts = tuple(verts)
        self.nbrs = tuple(nbrs)
        self.sink_edges = tuple(sink_edges)
        core_edges = []
        for e, (u, v, _) in enumerate(g.edges):
            if on[u] and on[v]:
                core_edges.append((e, vmap[u], vmap[v]))
        self.core_edges = tuple(core_edges)

    def solve(self, G, x0=None, tol=1e-13, maxit=None, rhs_full=None):
        k = self.k
        nbrs = self.nbrs
        sink_edges = self.sink_edges
        verts = self.verts
        diag = [0.0] * k
        inv_diag = [0.0] * k
        for i in range(k):
            d = 0.0
            for _, e in nbrs[i]:
                d += G[e]
            for e in sink_edges[i]:
                d += G[e]
            diag[i] = d
            inv_diag[i] = (1.0 / d) if d > 0.0 else 0.0
        if x0 is not None and len(x0) == k:
            x = list(x0)
        elif x0 is not None and len(x0) == self.n:
            x = [x0[u] for u in verts]
        else:
            x = [0.0] * k
        r = [0.0] * k
        z = [0.0] * k
        p = [0.0] * k
        ap = [0.0] * k
        r_inf = 0.0
        rz = 0.0
        s_idx = self.s_idx
        for i in range(k):
            acc = diag[i] * x[i]
            for j, e in nbrs[i]:
                acc -= G[e] * x[j]
            bi = rhs_full[verts[i]] if rhs_full is not None else (1.0 if i == s_idx else 0.0)
            ri = bi - acc
            r[i] = ri
            ari = ri if ri >= 0.0 else -ri
            if ari > r_inf:
                r_inf = ari
            zi = ri * inv_diag[i]
            z[i] = zi
            p[i] = zi
            rz += ri * zi
        limit = maxit if maxit is not None else max(200, 20 * k)
        it = 0
        while it < limit and r_inf > tol:
            pap = 0.0
            for i in range(k):
                pi = p[i]
                acc = diag[i] * pi
                for j, e in nbrs[i]:
                    acc -= G[e] * p[j]
                ap[i] = acc
                pap += pi * acc
            if pap <= 0.0:
                break
            a = rz / pap
            r_inf = 0.0
            rz_new = 0.0
            for i in range(k):
                x[i] += a * p[i]
                ri = r[i] - a * ap[i]
                r[i] = ri
                ari = ri if ri >= 0.0 else -ri
                if ari > r_inf:
                    r_inf = ari
                zi = ri * inv_diag[i]
                z[i] = zi
                rz_new += ri * zi
            b = (rz_new / rz) if rz > 0.0 else 0.0
            rz = rz_new
            for i in range(k):
                p[i] = z[i] + b * p[i]
            it += 1
        return x, it

    def expand_potentials(self, x_compact):
        pot = [0.0] * self.n
        for u, val in zip(self.verts, x_compact):
            pot[u] = val
        return pot

    def core_flows(self, G, x_compact, m):
        q = [0.0] * m
        for e, iu, iv in self.core_edges:
            pu = x_compact[iu] if iu >= 0 else 0.0
            pv = x_compact[iv] if iv >= 0 else 0.0
            q[e] = G[e] * (pu - pv)
        return q


def cg_ground(g, G, x0=None, tol=1e-13, maxit=None, active=None, rhs=None):
    """Solve grounded (P_t=0) Laplacian system L(G) P = e_s with Jacobi-preconditioned CG.
    `active[u]` False => vertex excluded (zero flux, potential 0) - exact for dead-end trees."""
    solver = _CompactCG(g, active=active)
    x_c, it = solver.solve(G, x0=x0, tol=tol, maxit=maxit, rhs_full=rhs)
    return solver.expand_potentials(x_c), it


def flows_from_potentials(g, G, pot, active=None):
    """q_e = G_e (P_u - P_v); edges touching an excluded (dead-end) vertex carry exactly 0."""
    if active is None:
        return [G[e] * (pot[u] - pot[v]) for e, (u, v, _) in enumerate(g.edges)]
    return [G[e] * (pot[u] - pot[v]) if (active[u] and active[v]) else 0.0
            for e, (u, v, _) in enumerate(g.edges)]


def conservation_residual(g, q):
    """|Bq - s|_inf over ALL vertices, s = e_source - e_sink."""
    net = [0.0] * g.n
    for e, (u, v, _) in enumerate(g.edges):
        net[u] += q[e]
        net[v] -= q[e]
    net[g.s] -= 1.0
    net[g.t] += 1.0
    return max(abs(x) for x in net)


def check_positive(vec, what):
    for x in vec:
        if isinstance(x, bool):
            raise ValueError("boolean %s rejected" % what)
        if isinstance(x, Fraction):
            if x <= 0:
                raise ValueError("non-positive exact %s rejected (sign-flip guard)" % what)
        else:
            if not math.isfinite(x) or not (x > 0.0):
                raise ValueError("non-positive %s rejected (sign-flip guard)" % what)


def exact_flow_Q(g, Gq):
    """Exact rational grounded-Laplacian solve. Returns (q list of Fraction, max |Bq-s| as Fraction).
    Rejects non-positive conductances (ValueError) and singular/disconnected systems (ZeroDivisionError)."""
    check_positive(Gq, "exact conductance")
    n, s, t = g.n, g.s, g.t
    order = [u for u in range(n) if u != t]
    idx = {u: i for i, u in enumerate(order)}
    m = len(order)
    A = [[Fraction(0)] * (m + 1) for _ in range(m)]
    A[idx[s]][m] = Fraction(1)
    for e, (u, v, _) in enumerate(g.edges):
        gq = Gq[e]
        for a, c in ((u, v), (v, u)):
            if a == t:
                continue
            A[idx[a]][idx[a]] += gq
            if c != t:
                A[idx[a]][idx[c]] -= gq
    for col in range(m):
        piv = next((r for r in range(col, m) if A[r][col] != 0), None)
        if piv is None:
            raise ZeroDivisionError("singular system: no feasible s-t flow")
        A[col], A[piv] = A[piv], A[col]
        inv = 1 / A[col][col]
        A[col] = [x * inv for x in A[col]]
        for r in range(m):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [x - f * y for x, y in zip(A[r], A[col])]
    pot = {u: A[idx[u]][m] for u in order}
    pot[t] = Fraction(0)
    q = [Gq[e] * (pot[u] - pot[v]) for e, (u, v, _) in enumerate(g.edges)]
    net = [Fraction(0)] * n
    for e, (u, v, _) in enumerate(g.edges):
        net[u] += q[e]
        net[v] -= q[e]
    net[s] -= 1
    net[t] += 1
    return q, max(abs(x) for x in net)


# ----------------------------------------------------------------------------- operators
def solve_p2(g, active=None, G_override=None):
    L = [e[2] for e in g.edges]
    check_positive(L, "edge length")
    G = [1.0 / x for x in L] if G_override is None else list(G_override)
    check_positive(G, "conductance")
    pot, its = cg_ground(g, G, active=active)
    return G, pot, its


def full_resolve(g, G):
    """Final FULL-graph solve (dead-end trees included) -> (flows, residual).
    Up to 4 rounds of iterative refinement on the measured |Bq - s|."""
    check_positive(G, "conductance")
    solver = _CompactCG(g, active=None)
    x_c, _ = solver.solve(G, tol=1e-14)
    pot = solver.expand_potentials(x_c)
    q = flows_from_potentials(g, G, pot)
    res = conservation_residual(g, q)
    for _ in range(4):
        if res < 1e-13:
            break
        net = [0.0] * g.n
        for e, (u, v, _) in enumerate(g.edges):
            net[u] += q[e]
            net[v] -= q[e]
        net[g.s] -= 1.0
        net[g.t] += 1.0
        corr_c, _ = solver.solve(G, tol=1e-15, rhs_full=[-x for x in net])
        x_c = [a + b for a, b in zip(x_c, corr_c)]
        pot = solver.expand_potentials(x_c)
        q = flows_from_potentials(g, G, pot)
        res = conservation_residual(g, q)
    if not all(math.isfinite(x) for x in q):
        raise ArithmeticError("non-finite flow in full-graph re-solve")
    return q, res


def irls_p(g, p, core, eps, h=None, maxit=600, stop=1e-9, G_init=None):
    """Stability-damped IRLS for min sum L_e |q_e|^p (p>=1.5) on the compacted active core.

    Damping in resistance space R_e = 1/G_e avoids 1/eps^(p-2) conductance jumps on zero-flux edges;
    step_h = min(0.5, 1.0 / max(1.0, p - 1.0)) guarantees contraction for all p >= 1.5 (incl. p=6).
    """
    L = [e[2] for e in g.edges]
    check_positive(L, "edge length")
    m = len(L)
    G = [1.0 / x for x in L] if G_init is None else list(G_init)
    check_positive(G, "conductance")
    R = [1.0 / x for x in G]
    step_h = min(0.5, 1.0 / max(1.0, p - 1.0)) if h is None else h
    solver = _CompactCG(g, active=core)
    core_edge_ids = [e for e, _, _ in solver.core_edges]
    x_c, _ = solver.solve(G, tol=CG_TOL)
    q = solver.core_flows(G, x_c, m)
    exp = p - 2.0
    prev_delta = 1.0
    it = 0
    for it in range(1, maxit + 1):
        for e in core_edge_ids:
            rn = L[e] * ((abs(q[e]) + eps) ** exp)
            R[e] = (1.0 - step_h) * R[e] + step_h * rn
            G[e] = 1.0 / R[e]
        check_positive(G, "conductance")
        cg_tol = CG_TOL if prev_delta < 1e-7 else min(1e-6, max(CG_TOL, 1e-2 * prev_delta))
        x_c, _ = solver.solve(G, x0=x_c, tol=cg_tol)
        qn = solver.core_flows(G, x_c, m)
        delta = max(abs(a - b) for a, b in zip(q, qn))
        q = qn
        prev_delta = delta
        if delta < stop and cg_tol <= CG_TOL:
            break
    for e, (u, v, _) in enumerate(g.edges):  # dead edges: ground-truth zero flux
        if not (core[u] and core[v]):
            G[e] = 1.0 / L[e]
    return G, it


def physarum(g, core, gamma=PHYS_GAMMA, h=PHYS_H, maxit=PHYS_MAXIT, stop=PHYS_STOP, D_init=None):
    """Discrete Physarum: D <- (1-h*gamma) D + h |q|, q_e = (D_e/L_e)(P_u-P_v), iterated on the
    compacted active core; dead-edge conductance decays geometrically (|q| = 0 there)."""
    L = [e[2] for e in g.edges]
    check_positive(L, "edge length")
    m = len(L)
    D = [1.0] * m if D_init is None else list(D_init)
    check_positive(D, "conductance")
    inv_L = [1.0 / x for x in L]
    solver = _CompactCG(g, active=core)
    x_c = None
    prev_change = 1.0
    decay = 1.0 - h * gamma
    it = 0
    core_edge_ids = [e for e, _, _ in solver.core_edges]
    G = [D[e] * inv_L[e] for e in range(m)]
    for it in range(1, maxit + 1):
        for e in core_edge_ids:
            G[e] = D[e] * inv_L[e]
        cg_tol = CG_TOL if prev_change < 1e-7 else min(1e-6, max(CG_TOL, 1e-2 * prev_change))
        x_c, _ = solver.solve(G, x0=x_c, tol=cg_tol)
        q = solver.core_flows(G, x_c, m)
        change = 0.0
        for e in core_edge_ids:
            old = D[e]
            nv = decay * old + h * abs(q[e])
            if nv < D_FLOOR:
                nv = D_FLOOR
            D[e] = nv
            diff = nv - old
            if diff < 0.0:
                diff = -diff
            if diff > change:
                change = diff
        prev_change = change
        if change < stop and gamma > 0.0 and cg_tol <= CG_TOL:
            break
    dead_scale = (decay ** max(0, it - 1)) if decay > 0.0 else D_FLOOR
    for e, (u, v, _) in enumerate(g.edges):
        if not (core[u] and core[v]):
            D[e] = max(D[e] * dead_scale, D_FLOOR)
    return D, it


def solve_flow_checked(g, operator="physarum_p1plus"):
    """Fail-closed flow entrypoint. Rejects disconnected graphs with zero flux (never hallucinates)."""
    L = [e[2] for e in g.edges]
    check_positive(L, "edge length")
    if not components_connect(g, g.s, g.t):
        return {
            "status": "INFEASIBLE_DISCONNECTED",
            "feasible": False,
            "path_hallucinated": False,
            "flux": [0.0] * len(g.edges),
            "max_abs_flux": 0.0,
            "operator": operator,
        }
    _, removed = dead_edge_flags(g)
    core = [not r for r in removed]
    if operator == "darcy_p2":
        G, _, _ = solve_p2(g, active=core)
        q, res = full_resolve(g, [1.0 / e[2] for e in g.edges])
    elif operator == "turbulent_p3":
        G, _ = irls_p(g, 3.0, core, eps=1e-6)
        q, res = full_resolve(g, G)
    elif operator == "physarum_p1plus":
        D, _ = physarum(g, core)
        G = [D[e] / g.edges[e][2] for e in range(len(D))]
        q, res = full_resolve(g, G)
    elif operator == "backpressure":
        allowed = [not r for r in removed]
        d_c, _, _, _, _ = dijkstra(g, g.s, target=g.t, allowed=allowed)
        if d_c[g.t] == INF:
            return {
                "status": "INFEASIBLE_DISCONNECTED",
                "feasible": False,
                "path_hallucinated": False,
                "flux": [0.0] * len(g.edges),
                "max_abs_flux": 0.0,
                "operator": operator,
            }
        q, res = full_resolve(g, [1.0 / e[2] for e in g.edges])
    else:
        raise ValueError("unknown operator: %s" % operator)
    return {
        "status": "FEASIBLE",
        "feasible": True,
        "path_hallucinated": False,
        "flux": q,
        "max_abs_flux": max((abs(x) for x in q), default=0.0),
        "conservation_residual": res,
        "operator": operator,
    }


def flux_metrics(g, q, sp, dead):
    cost_edges = [g.edges[e][2] * abs(q[e]) for e in range(len(q))]
    cost = sum(cost_edges)
    sub = sum(c for c, s_ in zip(cost_edges, sp) if not s_)
    dead_max = max((abs(q[e]) for e in range(len(q)) if dead[e]), default=0.0)
    dead_cost = sum(c for c, d_ in zip(cost_edges, dead) if d_)
    return {
        "cost": cost,
        "suboptimal_flux_frac": sub / cost if cost > 0 else None,
        "dead_edge_max_abs_q": dead_max,
        "dead_edge_flux_frac": dead_cost / cost if cost > 0 else None,
        "max_edge_load": max(abs(x) for x in q),
        "edges_with_flux_gt_1e-6": sum(1 for x in q if abs(x) > 1e-6),
    }


def search_record(g, core_removed):
    """B0 BFS / B1 Dijkstra / back-pressure edge-evaluation accounting (single query)."""
    s, t = g.s, g.t
    dead_v = core_removed
    out = {}
    d_all, par, ev, order, ev_by = dijkstra(g, s, target=t)
    path = path_vertices(par, s, t)
    on_path = set(path)
    wasted = sum(c for u, c in ev_by.items() if u not in on_path)
    dead_ev = sum(1 for u in order for v, _ in g.adj[u] if dead_v[v])
    out["dijkstra"] = {"evals": ev, "wasted_evals": wasted,
                       "wasted_frac": wasted / ev if ev else 0.0, "dead_branch_evals": dead_ev,
                       "cost": d_all[t], "settled": len(order)}
    _, parb, evb, evb_by, exp_b = bfs(g, s, t)
    pb = path_vertices(parb, s, t)
    onb = set(pb)
    wb = sum(c for u, c in evb_by.items() if u not in onb)
    dead_ev_bfs = sum(1 for u in exp_b for v, _ in g.adj[u] if dead_v[v])
    out["bfs"] = {"evals": evb, "wasted_evals": wb, "wasted_frac": wb / evb if evb else 0.0,
                  "dead_branch_evals": dead_ev_bfs,
                  "cost": path_cost(g, pb), "cost_ratio_vs_dijkstra": path_cost(g, pb) / d_all[t]}
    removed, pev = peel(g, {s, t})
    allowed = [not r for r in removed]
    dc, parc, evc, _, evc_by = dijkstra(g, s, target=t, allowed=allowed)
    pc = path_vertices(parc, s, t)
    onc = set(pc)
    wc = sum(c for u, c in evc_by.items() if u not in onc) + pev
    out["backpressure"] = {"prune_evals": pev, "core_dijkstra_evals": evc, "evals": pev + evc,
                           "wasted_evals": wc, "wasted_frac": wc / (pev + evc),
                           "dead_branch_evals_after_pruning": 0, "cost": dc[t],
                           "dead_branch_evals_during_pruning": pev}
    return out


def amortized_queries(g, seed):
    """Persistent reflection memory: prune once, answer Q core-to-core queries; vs plain Dijkstra."""
    removed, pev = peel(g, set())
    core_vs = [u for u in range(g.n) if not removed[u]]
    if len(core_vs) < 2:
        return None
    rng = random.Random(seed + 4242)
    allowed = [not r for r in removed]
    plain = 0
    bp = pev
    mismatch = 0
    for _ in range(Q_QUERIES):
        a, b = rng.sample(core_vs, 2)
        d1, _, e1, _, _ = dijkstra(g, a, target=b)
        d2, _, e2, _, _ = dijkstra(g, a, target=b, allowed=allowed)
        plain += e1
        bp += e2
        mismatch += int(d1[b] != d2[b])
    return {"queries": Q_QUERIES, "plain_dijkstra_evals": plain, "backpressure_evals_incl_prune": bp,
            "ratio_bp_over_plain": bp / plain if plain else None, "distance_mismatches": mismatch}


# ----------------------------------------------------------------------------- per-graph study
def study_graph(nv, frac, seed):
    t0 = time.perf_counter()
    g, bridges = maze_graph(nv, frac, seed)
    dead, removed = dead_edge_flags(g)
    core = [not r for r in removed]
    sp, d_opt = sp_edge_flags(g)
    rec = {"V": g.n, "nominal_V": nv, "dead_frac_nominal": frac, "seed": seed, "edges": len(g.edges),
           "dead_vertex_frac_actual": sum(removed) / g.n, "bridges": len(bridges),
           "dijkstra_opt": d_opt, "connected": components_connect(g, g.s, g.t)}
    ops = {}
    # Darcy p=2
    solve_p2(g, active=core)
    q2, res2 = full_resolve(g, [1.0 / e[2] for e in g.edges])
    ops["darcy_p2"] = dict(flux_metrics(g, q2, sp, dead), conservation_residual=res2,
                           cost_ratio_vs_dijkstra=sum(g.edges[e][2] * abs(q2[e]) for e in range(len(q2))) / d_opt)
    # Turbulent p=3
    G3, it3 = irls_p(g, 3.0, core, eps=1e-6)
    q3, res3 = full_resolve(g, G3)
    ops["turbulent_p3"] = dict(flux_metrics(g, q3, sp, dead), conservation_residual=res3, iterations=it3)
    ops["turbulent_p3"]["cost_ratio_vs_dijkstra"] = ops["turbulent_p3"]["cost"] / d_opt
    # Physarum p -> 1+
    D, itp = physarum(g, core)
    Gp = [D[e] / g.edges[e][2] for e in range(len(D))]
    qp, resp = full_resolve(g, Gp)
    mp = flux_metrics(g, qp, sp, dead)
    mp.update(conservation_residual=resp, iterations=itp,
              cost_ratio_vs_dijkstra=mp["cost"] / d_opt,
              rel_cost_gap_vs_dijkstra=abs(mp["cost"] - d_opt) / d_opt)
    ops["physarum_p1plus"] = mp
    # Back-pressure + Darcy on the pruned core
    ops["backpressure_darcy_core"] = {"note": "dead-edge flux exactly 0 by reflection; suboptimal flux "
                                      "identical to Darcy p=2 on the core",
                                      "suboptimal_flux_frac": ops["darcy_p2"]["suboptimal_flux_frac"],
                                      "dead_edge_max_abs_q": 0.0}
    rec["operators"] = ops
    rec["search"] = search_record(g, removed)
    rec["amortized"] = amortized_queries(g, seed + nv)
    rec["wall_s"] = time.perf_counter() - t0
    return rec


def exact_q_check(nv, frac, seed):
    g, _ = maze_graph(nv, frac, seed)
    dead, removed = dead_edge_flags(g)
    core = [not r for r in removed]
    out = {"V": g.n, "edges": len(g.edges), "dead_edges": sum(dead)}
    Gq2 = [Fraction(1, e[2]) for e in g.edges]
    q2, r2 = exact_flow_Q(g, Gq2)
    out["darcy_p2"] = {"residual_exact": str(r2), "dead_edge_flux_exact_zero": all(q2[e] == 0 for e in range(len(q2)) if dead[e])}
    G3, _ = irls_p(g, 3.0, core, eps=1e-6)
    Gq3 = [max(Fraction(x).limit_denominator(10 ** 9), Fraction(1, 10 ** 9)) for x in G3]
    q3, r3 = exact_flow_Q(g, Gq3)
    out["turbulent_p3_at_converged_G"] = {"residual_exact": str(r3), "dead_edge_flux_exact_zero": all(q3[e] == 0 for e in range(len(q3)) if dead[e])}
    D, _ = physarum(g, core)
    Gqp = [max(Fraction(D[e] / g.edges[e][2]).limit_denominator(10 ** 9), Fraction(1, 10 ** 9)) for e in range(len(D))]
    qp, rp = exact_flow_Q(g, Gqp)
    out["physarum_at_converged_D"] = {"residual_exact": str(rp), "dead_edge_flux_exact_zero": all(qp[e] == 0 for e in range(len(qp)) if dead[e])}
    out["all_residuals_exactly_zero"] = all(x == 0 for x in (r2, r3, rp))
    return out


def p_sweep(graphs):
    rows = []
    for (nv, frac, seed) in graphs:
        g, _ = maze_graph(nv, frac, seed)
        dead, removed = dead_edge_flags(g)
        core = [not r for r in removed]
        sp, d_opt = sp_edge_flags(g)
        for label, p, eps in (("irls_p1.5_eps1e-9", 1.5, 1e-9), ("darcy_p2", 2.0, 1e-6),
                              ("turbulent_p3", 3.0, 1e-6), ("turbulent_p4", 4.0, 1e-4), ("turbulent_p6", 6.0, 1e-2)):
            if p == 2.0:
                G = [1.0 / e[2] for e in g.edges]
                its = 0
            else:
                try:
                    G, its = irls_p(g, p, core, eps=eps, maxit=300)
                except (OverflowError, ZeroDivisionError, ValueError):
                    rows.append({"V": g.n, "seed": seed, "operator": label, "p": p, "status": "DIVERGED_NUMERIC"})
                    continue
            q, res = full_resolve(g, G)
            if not math.isfinite(res) or res > 1e-8:
                rows.append({"V": g.n, "seed": seed, "operator": label, "p": p, "iterations": its,
                             "residual": res, "status": "DIVERGED_RESIDUAL"})
                continue
            m = flux_metrics(g, q, sp, dead)
            rows.append({"V": g.n, "seed": seed, "operator": label, "p": p, "iterations": its,
                         "cost_ratio_vs_dijkstra": m["cost"] / d_opt, "suboptimal_flux_frac": m["suboptimal_flux_frac"],
                         "max_edge_load": m["max_edge_load"], "edges_with_flux_gt_1e-6": m["edges_with_flux_gt_1e-6"],
                         "residual": res, "status": "CONVERGED"})
        D, itp = physarum(g, core)
        Gp = [D[e] / g.edges[e][2] for e in range(len(D))]
        q, res = full_resolve(g, Gp)
        m = flux_metrics(g, q, sp, dead)
        rows.append({"V": g.n, "seed": seed, "operator": "physarum_p1plus", "p": 1.0, "iterations": itp,
                     "cost_ratio_vs_dijkstra": m["cost"] / d_opt, "suboptimal_flux_frac": m["suboptimal_flux_frac"],
                     "max_edge_load": m["max_edge_load"], "edges_with_flux_gt_1e-6": m["edges_with_flux_gt_1e-6"],
                     "residual": res, "status": "CONVERGED"})
    return rows


# ----------------------------------------------------------------------------- R5 controls & blind-trap PDE
def trap_graph(width=3, trap_len=60, route_edges=8, route_len=5):
    """Wide cheap ladder entrance -> long dead-end corridor; narrow expensive true route to the sink."""
    edges = []
    s = 0
    node = 1
    cols = []
    for _ in range(width):
        col = [node, node + 1, node + 2]
        node += 3
        cols.append(col)
    for col in cols:
        edges.append((col[0], col[1], 1))
        edges.append((col[1], col[2], 1))
    for a, b in zip(cols, cols[1:]):
        for x, y in zip(a, b):
            edges.append((x, y, 1))
    for x in cols[0]:
        edges.append((s, x, 1))
    prev = cols[-1][1]
    for _ in range(trap_len):  # dead corridor
        edges.append((prev, node, 1))
        prev = node
        node += 1
    trap_tip = prev
    trap_nodes = set(range(1, node))
    prev = s
    for _ in range(route_edges - 1):  # the only route to the sink
        edges.append((prev, node, route_len))
        prev = node
        node += 1
    t = node
    edges.append((prev, t, route_len))
    return Graph(t + 1, edges, s, t), trap_nodes, trap_tip


def acoustic_transient_trap(g, trap_nodes, trap_tip, c_s=1.0, damp=0.04, dt=0.25, steps=4500):
    """Compressible damped acoustic-wavefront PDE (symplectic leapfrog) on the blind-trap graph.

    Momentum:   q_e^{k+1} = (1 - damp*dt) q_e^k + (dt / L_e) (p_u^k - p_v^k)
    Continuity: p_v^{k+1} = p_v^k - c_s^2 dt (B q^{k+1})_v  for v not in {s, t}
    Boundary:   Dirichlet p_s = 1, p_t = 0; Neumann zero-flux reflection at blind-trap dead end.
    """
    n = g.n
    m = len(g.edges)
    p = [0.0] * n
    p[g.s] = 1.0
    p[g.t] = 0.0
    q = [0.0] * m
    edges = g.edges
    inv_L = [dt / e[2] for e in edges]
    keep = 1.0 - damp * dt
    c2dt = c_s * c_s * dt
    trap_entry_edges = [e for e, (u, v, _) in enumerate(edges)
                        if (u == g.s and v in trap_nodes) or (v == g.s and u in trap_nodes)]
    route_entry_edges = [e for e, (u, v, _) in enumerate(edges)
                         if (u == g.s and v not in trap_nodes) or (v == g.s and u not in trap_nodes)]
    early_trap_flux = None
    early_route_flux = None
    for step in range(1, steps + 1):
        for e in range(m):
            u, v, _ = edges[e]
            q[e] = keep * q[e] + inv_L[e] * (p[u] - p[v])
        net = [0.0] * n
        for e in range(m):
            u, v, _ = edges[e]
            qe = q[e]
            net[u] += qe
            net[v] -= qe
        for v in range(n):
            if v != g.s and v != g.t:
                p[v] -= c2dt * net[v]
        if step == 10:
            early_trap_flux = sum(abs(q[e]) for e in trap_entry_edges)
            early_route_flux = sum(abs(q[e]) for e in route_entry_edges)
    final_trap_flux = sum(abs(q[e]) for e in trap_entry_edges)
    final_route_flux = sum(abs(q[e]) for e in route_entry_edges)
    trap_entrance_nodes = [v for v, _ in g.adj[g.s] if v in trap_nodes]
    mean_entrance_p = sum(p[v] for v in trap_entrance_nodes) / max(1, len(trap_entrance_nodes))
    return {
        "c_s": c_s,
        "damp": damp,
        "dt": dt,
        "steps": steps,
        "early_step": 10,
        "early_trap_to_route_flux_ratio": (early_trap_flux / early_route_flux) if early_route_flux else None,
        "final_trap_to_route_flux_ratio": (final_trap_flux / final_route_flux) if final_route_flux else None,
        "final_trap_entrance_pressure": mean_entrance_p,
        "final_trap_tip_pressure": p[trap_tip],
        "source_pressure": p[g.s],
        "sink_pressure": p[g.t],
        "backpressure_shutoff_achieved": bool(mean_entrance_p > 0.99 and final_trap_flux < 1e-4 * final_route_flux),
    }


def r5_controls():
    out = {}
    # (1) disconnected: remove ALL bridges on 10 deterministic graphs across V in {80,160,300}
    disconn_rows = []
    n_hall = 0
    max_flux = 0.0
    for sd in range(10):
        nv = (80, 160, 300)[sd % 3]
        df = DEAD_FRACS[sd % 6]
        g, bridges = maze_graph(nv, df, sd)
        gd = g.without_edges(set(bridges))
        reach = components_connect(gd, gd.s, gd.t)
        dd = dijkstra(gd, gd.s, target=gd.t)[0][gd.t]
        ok_bfs = bfs(gd, gd.s, gd.t)[0]
        op_statuses = {}
        op_max_flux = 0.0
        for op in ("darcy_p2", "turbulent_p3", "physarum_p1plus", "backpressure"):
            res = solve_flow_checked(gd, operator=op)
            op_statuses[op] = res["status"]
            if res["max_abs_flux"] > op_max_flux:
                op_max_flux = res["max_abs_flux"]
            if res["feasible"] or res["path_hallucinated"]:
                n_hall += 1
        if op_max_flux > max_flux:
            max_flux = op_max_flux
        hall_this = bool(reach or ok_bfs or dd < INF or any(st != "INFEASIBLE_DISCONNECTED" for st in op_statuses.values()))
        if hall_this:
            n_hall += 1
        disconn_rows.append({"seed": sd, "V": gd.n, "bridges_removed": len(bridges),
                             "dijkstra_infeasible": dd == INF, "bfs_found": ok_bfs,
                             "operators_infeasible": all(st == "INFEASIBLE_DISCONNECTED" for st in op_statuses.values()),
                             "max_abs_flux": op_max_flux})
    exact_raised = False
    small, sb = maze_graph(20, 0.4, 0)
    smalld = small.without_edges(set(sb))
    try:
        exact_flow_Q(smalld, [Fraction(1, e[2]) for e in smalld.edges])
    except ZeroDivisionError:
        exact_raised = True
    out["r5_disconn"] = {
        "status": "INFEASIBLE_DISCONNECTED" if n_hall == 0 else "HALLUCINATION_DETECTED",
        "graphs": len(disconn_rows),
        "all_infeasible": all(r["dijkstra_infeasible"] and (not r["bfs_found"]) and r["operators_infeasible"] for r in disconn_rows),
        "hallucinated_paths": n_hall,
        "path_hallucinated": n_hall > 0,
        "returned_flux_max_abs": max_flux,
        "exact_Q_solver_rejected_singular": exact_raised,
        "per_graph": disconn_rows,
    }
    # (2) sign-flip: domain-valid graphs passed into REAL solver entrypoints with negative/zero/NaN G
    g_small, _ = maze_graph(18, 0.4, 0)
    _, rem_s = dead_edge_flags(g_small)
    core_s = [not r for r in rem_s]
    m_s = len(g_small.edges)
    g_neg_len = Graph(g_small.n, [(u, v, -L if i == 0 else L) for i, (u, v, L) in enumerate(g_small.edges)], g_small.s, g_small.t)
    neg_G = [-1.0 if i == 0 else 1.0 / e[2] for i, e in enumerate(g_small.edges)]
    zero_G = [0.0 if i == 0 else 1.0 / e[2] for i, e in enumerate(g_small.edges)]
    nan_G = [float("nan") if i == 0 else 1.0 / e[2] for i, e in enumerate(g_small.edges)]
    neg_Gq = [Fraction(-1, 1) if i == 0 else Fraction(1, e[2]) for i, e in enumerate(g_small.edges)]
    rejected = {}
    for name, fn in (
        ("solve_p2_negative_G", lambda: solve_p2(g_small, active=core_s, G_override=neg_G)),
        ("irls_p3_negative_G", lambda: irls_p(g_small, 3.0, core_s, eps=1e-6, G_init=neg_G)),
        ("physarum_negative_D", lambda: physarum(g_small, core_s, D_init=[-1.0] + [1.0] * (m_s - 1))),
        ("physarum_negative_length", lambda: physarum(g_neg_len, core_s)),
        ("exact_Q_negative_G", lambda: exact_flow_Q(g_small, neg_Gq)),
        ("solve_p2_zero_G", lambda: solve_p2(g_small, active=core_s, G_override=zero_G)),
        ("solve_p2_nan_G", lambda: solve_p2(g_small, active=core_s, G_override=nan_G)),
    ):
        try:
            fn()
            rejected[name] = False
        except ValueError:
            rejected[name] = True
    out["r5_sign_flip"] = {"rejected": rejected, "all_rejected": all(rejected.values())}
    # (3) gamma = 0: no erosion => suboptimal channels persist
    g, _ = maze_graph(100, 0.4, 0)
    dead, removed = dead_edge_flags(g)
    core = [not r for r in removed]
    sp, d_opt = sp_edge_flags(g)
    rows = {}
    for gamma, maxit in ((1.0, PHYS_MAXIT), (0.0, 400)):
        D, it = physarum(g, core, gamma=gamma, maxit=maxit)
        G = [D[e] / g.edges[e][2] for e in range(len(D))]
        q, res = full_resolve(g, G)
        m = flux_metrics(g, q, sp, dead)
        rows["gamma_%g" % gamma] = {"iterations": it, "suboptimal_flux_frac": m["suboptimal_flux_frac"],
                                    "cost_ratio_vs_dijkstra": m["cost"] / d_opt, "residual": res}
    out["r5_gamma0"] = rows
    # (4) wide-entrance blind-trap corridor (discrete search + Physarum + compressible acoustic PDE)
    tg, trap_nodes, trap_tip = trap_graph()
    dead_t, removed_t = dead_edge_flags(tg)
    rec = search_record(tg, removed_t)
    # Also compute exact blind-trap lobe evaluations (including the 3x3 wide entrance + 60-edge tail)
    _, _, _, d_order, _ = dijkstra(tg, tg.s, target=tg.t)
    _, _, _, _, b_exp = bfs(tg, tg.s, tg.t)
    rec["dijkstra"]["trap_lobe_evals"] = sum(1 for u in d_order for v, _ in tg.adj[u] if u in trap_nodes or v in trap_nodes)
    rec["bfs"]["trap_lobe_evals"] = sum(1 for u in b_exp for v, _ in tg.adj[u] if u in trap_nodes or v in trap_nodes)
    core_t = [not r for r in removed_t]
    sp_t, d_t = sp_edge_flags(tg)
    D, it = physarum(tg, core_t)
    Gp = [D[e] / tg.edges[e][2] for e in range(len(D))]
    q, res = full_resolve(tg, Gp)
    mt = flux_metrics(tg, q, sp_t, dead_t)
    trap_lobe_max_q = max((abs(q[e]) for e, (u, v, _) in enumerate(tg.edges) if u in trap_nodes or v in trap_nodes), default=0.0)
    acoustic = acoustic_transient_trap(tg, trap_nodes, trap_tip)
    out["trap_corridor"] = {
        "V": tg.n, "edges": len(tg.edges), "dead_edges": sum(dead_t), "trap_lobe_nodes": len(trap_nodes),
        "dijkstra_opt": d_t, "search": rec, "physarum_iterations": it,
        "physarum_dead_edge_max_abs_q": mt["dead_edge_max_abs_q"],
        "physarum_trap_lobe_max_abs_q": trap_lobe_max_q,
        "physarum_cost_gap": abs(mt["cost"] - d_t) / d_t, "physarum_residual": res,
        "acoustic_transient": acoustic,
    }
    out["scrambled_weights"] = "N/A for Arm D (M5 weight-shuffle null belongs to Arm C)"
    return out


# ----------------------------------------------------------------------------- aggregate
def _med(xs):
    xs = sorted(x for x in xs if x is not None)
    if not xs:
        return None
    k = len(xs)
    return xs[k // 2] if k % 2 else 0.5 * (xs[k // 2 - 1] + xs[k // 2])


def aggregate(recs):
    agg = {"graphs": len(recs), "connected": sum(1 for r in recs if r["connected"])}
    for op in ("darcy_p2", "turbulent_p3", "physarum_p1plus"):
        rows = [r["operators"][op] for r in recs]
        agg[op] = {"max_conservation_residual": max(x["conservation_residual"] for x in rows),
                   "median_suboptimal_flux_frac": _med([x["suboptimal_flux_frac"] for x in rows]),
                   "max_suboptimal_flux_frac": max(x["suboptimal_flux_frac"] for x in rows),
                   "max_dead_edge_abs_q": max(x["dead_edge_max_abs_q"] for x in rows),
                   "median_cost_ratio_vs_dijkstra": _med([x["cost_ratio_vs_dijkstra"] for x in rows]),
                   "median_max_edge_load": _med([x["max_edge_load"] for x in rows])}
        if "iterations" in rows[0]:
            agg[op]["median_iterations"] = _med([x["iterations"] for x in rows])
    phys = [r["operators"]["physarum_p1plus"] for r in recs]
    agg["physarum_within_1e-6_of_dijkstra"] = sum(1 for x in phys if x["rel_cost_gap_vs_dijkstra"] <= KG_D2_TOL)
    agg["physarum_max_rel_cost_gap"] = max(x["rel_cost_gap_vs_dijkstra"] for x in phys)
    agg["physarum_wasted_below_5pct"] = sum(1 for x in phys if x["suboptimal_flux_frac"] < KG_D3_FRAC)
    for key in ("dijkstra", "bfs", "backpressure"):
        rows = [r["search"][key] for r in recs]
        agg["search_" + key] = {"median_evals": _med([x["evals"] for x in rows]),
                                "median_wasted_frac": _med([x["wasted_frac"] for x in rows])}
        if "dead_branch_evals" in rows[0]:
            agg["search_" + key]["median_dead_branch_evals"] = _med([x["dead_branch_evals"] for x in rows])
        if "dead_branch_evals_after_pruning" in rows[0]:
            agg["search_" + key]["median_dead_branch_evals_after_pruning"] = _med([x["dead_branch_evals_after_pruning"] for x in rows])
            agg["search_" + key]["median_core_dijkstra_evals"] = _med([x["core_dijkstra_evals"] for x in rows])
    agg["search_bfs"]["median_cost_ratio_vs_dijkstra"] = _med([r["search"]["bfs"]["cost_ratio_vs_dijkstra"] for r in recs])
    am = [r["amortized"] for r in recs if r["amortized"]]
    agg["amortized_backpressure_over_plain_median"] = _med([a["ratio_bp_over_plain"] for a in am])
    agg["amortized_distance_mismatches"] = sum(a["distance_mismatches"] for a in am)
    by = {}
    for r in recs:
        by.setdefault((r["nominal_V"], r["dead_frac_nominal"]), []).append(r)
    agg["by_cell"] = []
    for (nv, fr), rs in sorted(by.items()):
        agg["by_cell"].append({
            "V": nv, "dead_frac_nominal": fr, "graphs": len(rs),
            "dead_vertex_frac_actual_median": _med([x["dead_vertex_frac_actual"] for x in rs]),
            "darcy_p2_sub": _med([x["operators"]["darcy_p2"]["suboptimal_flux_frac"] for x in rs]),
            "turb_p3_sub": _med([x["operators"]["turbulent_p3"]["suboptimal_flux_frac"] for x in rs]),
            "physarum_sub": _med([x["operators"]["physarum_p1plus"]["suboptimal_flux_frac"] for x in rs]),
            "physarum_iters": _med([x["operators"]["physarum_p1plus"]["iterations"] for x in rs]),
            "dijkstra_evals": _med([x["search"]["dijkstra"]["evals"] for x in rs]),
            "bfs_evals": _med([x["search"]["bfs"]["evals"] for x in rs]),
            "bp_evals": _med([x["search"]["backpressure"]["evals"] for x in rs]),
            "dijkstra_wasted": _med([x["search"]["dijkstra"]["wasted_frac"] for x in rs]),
            "bfs_wasted": _med([x["search"]["bfs"]["wasted_frac"] for x in rs]),
            "bp_wasted": _med([x["search"]["backpressure"]["wasted_frac"] for x in rs]),
            "amortized_ratio": _med([x["amortized"]["ratio_bp_over_plain"] for x in rs if x["amortized"]]),
        })
    return agg


def run_study(quick=False):
    t0 = time.perf_counter()
    grid = QUICK_GRID if quick else FULL_GRID
    recs = [study_graph(*cfg) for cfg in grid]
    exact = [exact_q_check(*cfg) for cfg in (EXACT_GRAPHS[:1] if quick else EXACT_GRAPHS)]
    sweep = p_sweep(SWEEP_GRAPHS[:1] if quick else SWEEP_GRAPHS)
    r5 = r5_controls()
    agg = aggregate(recs)
    gates = {
        "KG-D1_conservation_float": {"max_residual": max(agg[o]["max_conservation_residual"] for o in ("darcy_p2", "turbulent_p3", "physarum_p1plus")),
                                     "threshold": KG_D1_TOL},
        "KG-D1_conservation_exact_Q": {"all_exactly_zero": all(e["all_residuals_exactly_zero"] for e in exact), "graphs": len(exact)},
        "KG-D2_physarum_vs_dijkstra": {"within_1e-6": agg["physarum_within_1e-6_of_dijkstra"], "of": agg["connected"],
                                       "max_rel_gap": agg["physarum_max_rel_cost_gap"]},
        "KG-D3_physarum_suboptimal_flux": {"below_5pct": agg["physarum_wasted_below_5pct"], "of": len(recs),
                                           "max": agg["physarum_p1plus"]["max_suboptimal_flux_frac"]},
        "KG-D4_lean_proof_search": "NOT_RUN_OUT_OF_SCOPE (Arm C territory); no NULL/PASS claim made here",
    }
    gates["KG-D1_conservation_float"]["pass"] = gates["KG-D1_conservation_float"]["max_residual"] < KG_D1_TOL
    gates["KG-D1_conservation_exact_Q"]["pass"] = gates["KG-D1_conservation_exact_Q"]["all_exactly_zero"]
    gates["KG-D2_physarum_vs_dijkstra"]["pass"] = gates["KG-D2_physarum_vs_dijkstra"]["within_1e-6"] == gates["KG-D2_physarum_vs_dijkstra"]["of"]
    gates["KG-D3_physarum_suboptimal_flux"]["pass"] = gates["KG-D3_physarum_suboptimal_flux"]["below_5pct"] == len(recs)
    return {
        "schema": SCHEMA,
        "config": {"grid": [list(c) for c in grid], "exact_graphs": [list(c) for c in EXACT_GRAPHS],
                   "sweep_graphs": [list(c) for c in SWEEP_GRAPHS], "physarum": {"h": PHYS_H, "gamma": PHYS_GAMMA, "maxit": PHYS_MAXIT, "stop": PHYS_STOP},
                   "quick": quick, "amortized_queries": Q_QUERIES, "length_range": [1, 9]},
        "records": recs, "aggregate": agg, "exact_q": exact, "p_sweep": sweep, "r5": r5, "kill_gates": gates,
        "python_wall_total_s": time.perf_counter() - t0,
    }


def main(argv):
    out = "ARM_D_RESULTS.json"
    quick = False
    i = 1
    while i < len(argv):
        if argv[i] == "--out":
            out = argv[i + 1]
            i += 2
        elif argv[i] == "--quick":
            quick = True
            i += 1
        else:
            raise SystemExit("unknown arg")
    res = run_study(quick=quick)
    with open(out, "w", encoding="utf-8") as fh:
        json.dump(res, fh, indent=1, sort_keys=True)
    print("wrote", os.path.basename(out), "wall_s=%.2f" % res["python_wall_total_s"])


if __name__ == "__main__":
    main(sys.argv)
