#!/usr/bin/env python3
"""flash-pc-e8-bayt · Task 1 independent probe: Skip-DAG predictive-coding Pareto frontier.

ZERO shared code with astra_pc.py: written from scratch from the mathematics in
ASTRA_ULTRA_PC_DAG_PHASE_E8.md sections A1/A2/A4/A5/A6 (Theorem 1, exact band clock,
balanced-reduction skip graphs, same-function control). CPU only, NumPy only.
NO bare asserts: every check is recorded through check() into the JSON receipt.

Clock model (A4): P = S^{-1}, scalar block scales, tick = one synchronous heavy-ball
update using B v then B^T(B v) with B = S^{-1} D S, D = I - J. Band [m, M] = extreme
eigenvalues of G = B^T B obtained from the SVD of the triangular factor B (never a
rounded Gram). Exact equilibrium error e* = B^{-T} b_v by back substitution.
T = 1 + last tick whose max componentwise relative error on the n body errors
exceeds TOL, certified by running to the exact band guard
E_t ||e*|| <= TOL * min_i |e*_i| with E_t = (1+(1+rho)t) rho^t.
First signal = first tick with e[0] != 0; must equal BFS distance (root->node 0
along child->parent edges) + 1.
"""
import json
import math
from collections import deque

import numpy as np

TOL = 1e-4
MAX_T = 60000
CHECKS = []


def check(name, ok, detail=""):
    CHECKS.append({"name": name, "pass": bool(ok), "detail": str(detail)[:300]})


# ---------------------------------------------------------------- graph builders
def body_chain(n, q):
    """Serial body z_i = theta_i + q z_{i-1}; semantic edge (i-1) -> i with weight q.
    Stored as J[i, i-1] = q (row = predicted node, col = predictor)."""
    J = np.zeros((n, n))
    if n > 1:
        idx = np.arange(1, n)
        J[idx, idx - 1] = q
    return J


def int_log(n, k):
    h, p = 0, 1
    while p < n:
        p *= k
        h += 1
    return h, p


def attach_kary_tree(J, n, k, leaf_w, red):
    """Attach a k-ary reduction tree over the LAST n nodes of J (the body leaves).

    leaf_w[j]: multiplier on the first-level edge out of leaf j (j = 0..n-1).
    red:       reducer edge coefficient on every deeper level (1/k for a mean tree).
    Semantic edge src -> tgt stored as V[tgt, src]. Requires n = k^h.
    """
    h, p = int_log(n, k)
    check(f"n={n} is a power of k={k}", p == n, f"k^h={p}")
    m = J.shape[0]
    total = m + (n - 1) // (k - 1)
    V = np.zeros((total, total))
    V[:m, :m] = J
    level = list(range(m - n, m))          # leaf node indices
    w = np.asarray(leaf_w, dtype=float)
    nxt = m
    first = True
    while len(level) > 1:
        if len(level) % k != 0:
            check(f"tree level divisible by k={k}", False, f"len={len(level)}")
            break
        groups = len(level) // k
        for g in range(groups):
            tgt = nxt + g
            for c in range(k):
                src = level[g * k + c]
                coef = red * (w[src - (m - n)] if first else 1.0)
                V[tgt, src] = coef
        level = list(range(nxt, nxt + groups))
        nxt += groups
        first = False
    check("tree node count", nxt == total, f"nxt={nxt} total={total}")
    return V


def corrected_leaf_weights(n, q):
    """Same-function control weights: w_j = 1-q for j < n-1, w_{n-1} = 1.
    Then sum_j w_j q^{j-i} = 1 for every i, so the root computes mean(theta)."""
    w = np.full(n, 1.0 - q)
    w[-1] = 1.0
    return w


def fork_then_merge(n):
    """A4 counterexample graph: unit binary fork from node 0 to n leaves, then a
    binary mean tree merging the leaves. Independent construction."""
    nf = 2 * n - 1
    J = np.zeros((nf, nf))
    for i in range(1, nf):
        J[i, (i - 1) // 2] = 1.0
    return attach_kary_tree(J, n, 2, np.ones(n), 0.5)


# ---------------------------------------------------------------- linear algebra
def edge_list(M):
    """(row, col, val) for nonzero off-diagonal entries; semantic edge col -> row."""
    r, c = np.nonzero(M)
    keep = r != c
    return r[keep], c[keep], M[r[keep], c[keep]]


def matvec_M(edges, x, L, transpose=False):
    r, c, val = edges
    if transpose:
        return np.bincount(c, weights=val * x[r], minlength=L)   # M^T x
    return np.bincount(r, weights=val * x[c], minlength=L)       # M x


def solve_upper_unit(U, b):
    """Solve U g = b for unit upper-triangular U (back substitution)."""
    L = U.shape[0]
    g = b.astype(float).copy()
    for i in range(L - 1, -1, -1):
        if i < L - 1:
            g[i] -= U[i, i + 1:] @ g[i + 1:]
    return g


def solve_lower_unit(D, b):
    """Solve D x = b for unit lower-triangular D (forward substitution)."""
    L = D.shape[0]
    x = b.astype(float).copy()
    for i in range(L):
        if i > 0:
            x[i] -= D[i, :i] @ x[:i]
    return x


def bfs_distances(J, root):
    """Unweighted distances from root along scipy-style edges row->col of (J!=0),
    i.e. semantic child->parent edges (signal flow direction of the adjoint clock)."""
    L = J.shape[0]
    r, c = np.nonzero(J)
    adj = [[] for _ in range(L)]
    for a, b in zip(r, c):
        adj[a].append(b)
    dist = np.full(L, np.inf)
    dist[root] = 0
    dq = deque([root])
    while dq:
        u = dq.popleft()
        for v in adj[u]:
            if np.isinf(dist[v]):
                dist[v] = dist[u] + 1
                dq.append(v)
    return dist


def band_of(B):
    sv = np.linalg.svd(B, compute_uv=False)
    return float(sv[-1] ** 2), float(sv[0] ** 2)


# ---------------------------------------------------------------- HB clock
def hb_clock(J, n_body, force_index, force_val, gauge=None, norm_F=None,
             tol=TOL, max_t=MAX_T):
    """Exact-band heavy-ball clock on the tangent system (see module docstring)."""
    L = J.shape[0]
    D = np.eye(L) - J
    S = np.ones(L) if gauge is None else np.asarray(gauge, dtype=float)
    JB = (J * S[None, :]) / S[:, None]          # S^{-1} J S (zero diagonal)
    B = np.eye(L) - JB                           # S^{-1} D S, unit lower triangular
    m, M = band_of(B)
    kappa = M / m
    root = math.sqrt(kappa)
    rho = (root - 1.0) / (root + 1.0) if root > 1.0 else 0.0
    mu = rho * rho
    eta = 4.0 / (math.sqrt(m) + math.sqrt(M)) ** 2

    b_phys = np.zeros(L)
    b_phys[force_index] = force_val
    b_v = S * b_phys                             # S^T b_phys (S diagonal)
    e_star = solve_upper_unit(B.T, b_v)          # e* = B^{-T} b_v

    if norm_F is None:
        svD = np.linalg.svd(D, compute_uv=False)
        norm_F = float(1.0 / svD[-1])            # ||D^{-1}||_2 = 1/sigma_min(D)

    # certified guard: E_t ||e*|| <= tol * min|e*_body|
    norm_es = float(np.linalg.norm(e_star))
    min_body = float(np.min(np.abs(e_star[:n_body])))
    t_guard = 0
    while t_guard < max_t and (1.0 + (1.0 + rho) * t_guard) * (rho ** t_guard) * norm_es > tol * min_body:
        t_guard += 1

    edges = edge_list(JB)
    v = np.zeros(L)
    vprev = np.zeros(L)
    last_bad = 0
    first_signal = None
    rel = np.inf
    rel_at_guard = None
    for t in range(1, t_guard + 1):
        Bv = v - matvec_M(edges, v, L)
        grad = b_v - (Bv - matvec_M(edges, Bv, L, transpose=True))
        v_new = v + mu * (v - vprev) + eta * grad
        vprev, v = v, v_new
        e = v - matvec_M(edges, v, L)
        if first_signal is None and e[0] != 0.0:
            first_signal = t
        es = e_star[:n_body]
        rel = float(np.max(np.abs((e[:n_body] - es) / es)))
        if rel > tol:
            last_bad = t
        if t == t_guard:
            rel_at_guard = rel
    T = last_bad + 1
    t_hb_band = 0
    while (1.0 + (1.0 + rho) * t_hb_band) * (rho ** t_hb_band) > tol:
        t_hb_band += 1
        if t_hb_band > max_t:
            break
    t_cheb = math.ceil(math.acosh(1.0 / tol) / math.log(1.0 / rho)) if rho > 0 else 1
    nnz = int(np.count_nonzero(J))
    dist = bfs_distances(J, L - 1)
    R = float(S.max() / S.min())
    return {
        "states": L, "edges": nnz, "lo": m, "hi": M, "kappa": kappa,
        "sqrt_kappa": root, "R": R, "R_sqrt_kappa": R * root, "norm_F": norm_F,
        "hb_band_ticks": t_hb_band, "chebyshev_band_ticks": int(t_cheb),
        "T_componentwise": T, "first_signal_tick": first_signal,
        "bfs_dist_root_to_node0": (None if np.isinf(dist[0]) else int(dist[0])),
        "edge_applications": 2 * nnz * T,
        "guard_ticks": t_guard, "guard_capped": bool(t_guard >= max_t),
        "rel_at_guard": rel_at_guard, "converged_at_guard": bool(rel_at_guard is not None and rel_at_guard <= tol),
        "e_star_body_min": float(np.min(e_star[:n_body])),
        "e_star_body_max": float(np.max(e_star[:n_body])),
    }


def forward_root(J, theta):
    """Forward evaluation x = D^{-1} [theta; 0...]; returns (root value, states)."""
    L = J.shape[0]
    rhs = np.zeros(L)
    rhs[: len(theta)] = theta
    x = solve_lower_unit(np.eye(L) - J, rhs)
    return float(x[-1]), x


# ---------------------------------------------------------------- experiments
def exp_reproduction():
    """A6 table reproduction: serial vs direct mean vs corrected skip vs unit skip."""
    rows = {}
    fork_rows = {}
    for n in (16, 32, 64, 128, 256):
        graphs = {
            "sum_chain": (body_chain(n, 1.0), n - 1, 1.0 / n),
            "direct_mean": (attach_kary_tree(body_chain(n, 0.0), n, 2, np.ones(n), 0.5), 2 * n - 2, 1.0),
            "corrected_skip": (attach_kary_tree(body_chain(n, 0.5), n, 2, corrected_leaf_weights(n, 0.5), 0.5), 2 * n - 2, 1.0),
            "skip_half_plain": (attach_kary_tree(body_chain(n, 0.5), n, 2, np.ones(n), 0.5), 2 * n - 2, 1.0),
            "skip_unit_plain": (attach_kary_tree(body_chain(n, 1.0), n, 2, np.ones(n), 0.5), 2 * n - 2, 1.0),
            "norm_tree": (attach_kary_tree(body_chain(n, 0.0), n, 2, np.ones(n), 1.0 / math.sqrt(2)), 2 * n - 2, 1.0),
        }
        rows[n] = {}
        for name, (J, fidx, fval) in graphs.items():
            rows[n][name] = hb_clock(J, n, fidx, fval)
        # fork-join kappa (A4 counterexample, kappa = Theta(n))
        Jf = fork_then_merge(n)
        lo, hi = band_of(np.eye(Jf.shape[0]) - Jf)
        fork_rows[n] = {"states": Jf.shape[0], "kappa": hi / lo}
        # same-function control: mean(theta) and uniform 1/n body gradients
        rng = np.random.default_rng(20270101 + n)
        theta = rng.standard_normal(n)
        tgt = float(theta.mean())
        for name in ("sum_chain", "direct_mean", "corrected_skip"):
            J, fidx, fval = graphs[name]
            rootval, _ = forward_root(J, theta)
            scale = 1.0 / n if name == "sum_chain" else 1.0
            check(f"same_function_root n={n} {name}", abs(rootval * scale - tgt) < 1e-10,
                  f"root*scale={rootval*scale:.15f} mean={tgt:.15f}")
            r = rows[n][name]
            check(f"uniform_grad n={n} {name}",
                  abs(r["e_star_body_min"] - 1.0 / n) < 1e-12 and abs(r["e_star_body_max"] - 1.0 / n) < 1e-12,
                  f"min={r['e_star_body_min']:.3e} max={r['e_star_body_max']:.3e} target={1.0/n:.3e}")
        for name in graphs:
            r = rows[n][name]
            if r["bfs_dist_root_to_node0"] is not None and r["first_signal_tick"] is not None:
                check(f"first_signal_eq_dist_plus1 n={n} {name}",
                      r["first_signal_tick"] == r["bfs_dist_root_to_node0"] + 1,
                      f"tick={r['first_signal_tick']} dist={r['bfs_dist_root_to_node0']}")
            check(f"thm1_bound n={n} {name}", r["R_sqrt_kappa"] >= r["norm_F"] - 1e-9,
                  f"R√κ={r['R_sqrt_kappa']:.4f} ||F||={r['norm_F']:.4f}")
            check(f"guard_certifies n={n} {name}", r["converged_at_guard"] and not r["guard_capped"],
                  f"rel_at_guard={r['rel_at_guard']:.3e} guard={r['guard_ticks']}")
    # headline numbers from the report (A6 tables)
    exp_T = {
        (256, "sum_chain"): 1964, (256, "corrected_skip"): 32, (256, "skip_unit_plain"): 2867,
        (256, "direct_mean"): 30, (256, "skip_half_plain"): 36, (256, "norm_tree"): 71,
        (16, "sum_chain"): 126, (32, "sum_chain"): 249, (64, "sum_chain"): 494, (128, "sum_chain"): 984,
        (16, "corrected_skip"): 25, (32, "corrected_skip"): 27, (64, "corrected_skip"): 29,
        (128, "corrected_skip"): 30, (256, "corrected_skip"): 32,
        (16, "skip_unit_plain"): 177, (32, "skip_unit_plain"): 348, (64, "skip_unit_plain"): 706,
        (128, "skip_unit_plain"): 1389,
    }
    exact = 0
    for (n, name), want in exp_T.items():
        got = rows[n][name]["T_componentwise"]
        if got == want:
            exact += 1
        check(f"reproduce_T n={n} {name}", abs(got - want) <= 1, f"got={got} report={want}")
    check("reproduce_T_exact_majority", exact >= len(exp_T) - 2, f"exact={exact}/{len(exp_T)}")
    kappa_exp = {(256, "sum_chain"): 106654.71, (256, "direct_mean"): 21.19,
                 (256, "corrected_skip"): 22.38, (256, "skip_half_plain"): 31.35,
                 (256, "skip_unit_plain"): 212740.98, (256, "norm_tree"): 142.67}
    for (n, name), want in kappa_exp.items():
        got = rows[n][name]["kappa"]
        check(f"reproduce_kappa n={n} {name}", abs(got - want) / want < 5e-3,
              f"got={got:.2f} report={want}")
    fork_exp = {16: 458, 32: 988, 64: 2064, 128: 4238, 256: 8614}
    for n, want in fork_exp.items():
        got = fork_rows[n]["kappa"]
        check(f"fork_join_kappa n={n}", abs(got - want) / want < 5e-2, f"got={got:.1f} report={want}")
    return {"graphs": rows, "fork_join": fork_rows}


def exp_radix_sweep():
    """Radix-k corrected same-function skip-DAGs, k = 2, 3, 4 (plus contrasts)."""
    rows = []
    configs = [
        (2, 64, 0.5), (2, 256, 0.5), (2, 1024, 0.5),
        (3, 81, 0.5), (3, 243, 0.5), (3, 729, 0.5),
        (4, 64, 0.5), (4, 256, 0.5),
        (2, 256, 1.0), (3, 243, 1.0), (4, 256, 1.0),   # unit-gain contrast
        (2, 256, 0.8), (3, 243, 0.8), (4, 256, 0.8),   # damped-body contrast
    ]
    for k, n, q in configs:
        if q < 1.0:
            w = corrected_leaf_weights(n, q)
            tag = "corrected"
        else:
            w = np.ones(n)
            tag = "unit_plain"
        J = attach_kary_tree(body_chain(n, q), n, k, w, 1.0 / k)
        r = hb_clock(J, n, J.shape[0] - 1, 1.0)
        h, _ = int_log(n, k)
        r.update({"radix": k, "n": n, "q": q, "tree_depth": h, "family": tag})
        rows.append(r)
        check(f"radix_first_signal k={k} n={n} q={q}",
              r["first_signal_tick"] == h + 1,
              f"tick={r['first_signal_tick']} h+1={h+1}")
        if q < 1.0:
            rng = np.random.default_rng(777 + n + k)
            theta = rng.standard_normal(n)
            rootval, _ = forward_root(J, theta)
            check(f"radix_same_function k={k} n={n} q={q}", abs(rootval - theta.mean()) < 1e-9,
                  f"root={rootval:.12f} mean={theta.mean():.12f}")
            check(f"radix_uniform_grad k={k} n={n} q={q}",
                  abs(r["e_star_body_min"] - 1.0 / n) < 1e-12 and abs(r["e_star_body_max"] - 1.0 / n) < 1e-12,
                  f"min={r['e_star_body_min']:.3e} max={r['e_star_body_max']:.3e}")
        check(f"radix_thm1 k={k} n={n} q={q}", r["R_sqrt_kappa"] >= r["norm_F"] - 1e-9,
              f"R√κ={r['R_sqrt_kappa']:.4f} ||F||={r['norm_F']:.4f}")
        check(f"radix_guard k={k} n={n} q={q}", r["converged_at_guard"] and not r["guard_capped"],
              f"rel={r['rel_at_guard']:.3e} guard={r['guard_ticks']}")
    return rows


def exp_damped_schedules():
    """Damped skip-DAG schedules: (a) serial damping q sweep at k=2, n=256 (same-function);
    (b) damped reducer pairs (p, 1-p) on the binary tree (function-changing probe)."""
    rows = {"serial_damping": [], "reducer_damping": []}
    n = 256
    for q in (0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.95, 0.99):
        J = attach_kary_tree(body_chain(n, q), n, 2, corrected_leaf_weights(n, q), 0.5)
        r = hb_clock(J, n, J.shape[0] - 1, 1.0)
        r.update({"q": q})
        rows["serial_damping"].append(r)
        rng = np.random.default_rng(31337)
        theta = rng.standard_normal(n)
        rootval, _ = forward_root(J, theta)
        check(f"damped_same_function q={q}", abs(rootval - theta.mean()) < 1e-9,
              f"root={rootval:.12f} mean={theta.mean():.12f}")
        check(f"damped_thm1 q={q}", r["R_sqrt_kappa"] >= r["norm_F"] - 1e-9,
              f"R√κ={r['R_sqrt_kappa']:.4f} ||F||={r['norm_F']:.4f}")
    # (b) reducer pair (p, 1-p): left child p, right child 1-p at every reducer
    w = corrected_leaf_weights(n, 0.5)
    for p in (0.5, 0.6, 0.7, 0.8, 0.9, 0.95):
        J0 = body_chain(n, 0.5)
        m = J0.shape[0]
        total = 2 * n - 1
        V = np.zeros((total, total))
        V[:m, :m] = J0
        level = list(range(0, n))
        nxt = m
        first = True
        while len(level) > 1:
            groups = len(level) // 2
            for g in range(groups):
                tgt = nxt + g
                a, b = level[2 * g], level[2 * g + 1]
                V[tgt, a] = p * (w[a] if first else 1.0)
                V[tgt, b] = (1.0 - p) * (w[b] if first else 1.0)
            level = list(range(nxt, nxt + groups))
            nxt += groups
            first = False
        r = hb_clock(V, n, total - 1, 1.0)
        r.update({"p": p, "reducer_row_norm": math.sqrt(p * p + (1 - p) ** 2)})
        rows["reducer_damping"].append(r)
        check(f"reducer_thm1 p={p}", r["R_sqrt_kappa"] >= r["norm_F"] - 1e-9,
              f"R√κ={r['R_sqrt_kappa']:.4f} ||F||={r['norm_F']:.4f}")
    return rows


def exp_gauge_pareto():
    """Gauge sweep -> Pareto map of minimal ticks vs dynamic-range ratio R*sqrt(kappa(G)).

    Geometric gauge sigma_i = R^{i/(L-1)} over all L states (cond(S) = R).
    For the serial chain this is exactly the A2 upper-bound construction
    (every transformed link has norm R^{-1/(L-1)}).
    """
    rows = []
    n = 256
    families = {
        "serial_unit": (body_chain(n, 1.0), n - 1, 1.0 / n),
        "corrected_skip_k2": (attach_kary_tree(body_chain(n, 0.5), n, 2, corrected_leaf_weights(n, 0.5), 0.5), None, 1.0),
        "corrected_skip_k4": (attach_kary_tree(body_chain(n, 0.5), n, 4, corrected_leaf_weights(n, 0.5), 0.25), None, 1.0),
    }
    Rs = (1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0, math.exp(127.5))
    for fam, (J, fidx, fval) in families.items():
        L = J.shape[0]
        if fidx is None:
            fidx = L - 1
        norm_F = None
        for R in Rs:
            sigma = R ** (np.arange(L) / (L - 1))
            r = hb_clock(J, n, fidx, fval, gauge=sigma, norm_F=norm_F)
            if norm_F is None:
                norm_F = r["norm_F"]
            r.update({"family": fam, "gauge_R": R})
            if fam == "serial_unit":
                pred = 1.0 + (L - 1) / (1.0 + math.log(R)) if R > 1 else float(L)
                r["a2_frontier_predictor"] = pred
            rows.append(r)
            check(f"gauge_thm1 {fam} R={R:.4g}", r["R_sqrt_kappa"] >= r["norm_F"] - 1e-6,
                  f"R√κ={r['R_sqrt_kappa']:.4f} ||F||={r['norm_F']:.4f}")
            check(f"gauge_cond {fam} R={R:.4g}", abs(r["R"] - R) / R < 1e-9, f"cond(S)={r['R']}")
            check(f"gauge_guard {fam} R={R:.4g}", r["converged_at_guard"] and not r["guard_capped"],
                  f"rel={r['rel_at_guard']:.3e} guard={r['guard_ticks']}")
    # A2 empirical values on the 256-state unit chain (report A2): kappa 106655 @ R=1,
    # 6861 @ R=256, 16.66 @ R=e^{127.5}
    for r in rows:
        if r["family"] == "serial_unit":
            R = r["gauge_R"]
            want = {1.0: 106655, 256.0: 6861, math.exp(127.5): 16.66}.get(R)
            if want is not None:
                check(f"a2_geometric_kappa R={R:.4g}", abs(r["kappa"] - want) / want < 2e-2,
                      f"got={r['kappa']:.1f} report={want}")
    return rows


def main():
    out = {"tol": TOL, "agent": "flash-pc-e8-bayt", "task": "skip-DAG PC Pareto frontier"}
    out["reproduction"] = exp_reproduction()
    out["radix_sweep"] = exp_radix_sweep()
    out["damped_schedules"] = exp_damped_schedules()
    out["gauge_pareto"] = exp_gauge_pareto()
    out["checks"] = CHECKS
    n_pass = sum(1 for c in CHECKS if c["pass"])
    out["check_summary"] = {"pass": n_pass, "total": len(CHECKS),
                            "failed": [c["name"] for c in CHECKS if not c["pass"]]}
    print(json.dumps(out, indent=1, default=float))


if __name__ == "__main__":
    main()
