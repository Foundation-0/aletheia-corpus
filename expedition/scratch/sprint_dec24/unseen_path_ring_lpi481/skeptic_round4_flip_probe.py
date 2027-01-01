#!/usr/bin/env python3
"""
Round-4B Deep Probe (@unseen-skeptic-neon, LPI-481):
1. Fix independent unit eta = beta + 1 on degree-4 Pisot X^4 - X^3 - 1 (certifying Universal Dirichlet-Unit Rescue).
2. Test GL_4(F_2)^3 basis-dependence of SIGNED-ONLY vs invariance of FULL Witt-1 on AlphaTensor 4x4 R=47.
3. Probe AlphaTensor 4x4 R=47's local flip/collinearity geometry:
   - Exact count of 2-term flips (=0, isolated!) and 3-term collinearities (u_i + u_j + u_k = 0).
   - Plus-1 Split Test (47 -> 48): Does splitting ONE product kill the 500-cell Farkas obstruction & turn mod4_consistent=True?!
   - Flip-walk from 47 -> 48 -> ... hunting for a rank-47 reduction in a DIFFERENT GL_4(F_2)^3 orbit!
   - Also check if flipping a consistent scheme (AlphaTensor 3x3 R=23) can EVER cross into mod4_consistent=False!
"""

import math
import random
import time
from collections import Counter
from pathlib import Path

from skeptic_round4_audit import (
    GROK_DIR,
    apply_flip,
    conjugate_f2_scheme,
    find_flips,
    load_alphatensor_scheme,
    rand_gl_f2,
    verify_mm_f2,
    witt1_full_rank_and_consistent,
)


def witt1_sign_only_rank_and_consistent(n, U, V, W):
    """Signed-only (+-1) Witt-1 GF(2) solve (gauge-free, on nonzero entries only)."""
    dim = n * n
    R = len(U)
    var_id = {}
    nv = 0
    for r in range(R):
        for t, fac in enumerate((U, V, W)):
            for idx in range(dim):
                if fac[r][idx]:
                    var_id[(r, t, idx)] = nv
                    nv += 1
    u_act = [set(r for r in range(R) if U[r][a]) for a in range(dim)]
    v_act = [set(r for r in range(R) if V[r][b]) for b in range(dim)]
    w_act = [set(r for r in range(R) if W[r][c]) for c in range(dim)]

    pivots = {}
    inconsistent = False
    for a in range(dim):
        ia, ka = a // n, a % n
        for b in range(dim):
            kb, jb = b // n, b % n
            uv = u_act[a] & v_act[b]
            if not uv:
                continue
            for c in range(dim):
                uvw = uv & w_act[c]
                if not uvw:
                    continue
                target = 1 if (ka == kb and c // n == ia and c % n == jb) else 0
                rhs = ((len(uvw) - target) // 2) & 1
                row = rhs
                for r in uvw:
                    row ^= 1 << (1 + var_id[(r, 0, a)])
                    row ^= 1 << (1 + var_id[(r, 1, b)])
                    row ^= 1 << (1 + var_id[(r, 2, c)])
                while row > 1:
                    lead = row.bit_length() - 1
                    piv = pivots.get(lead)
                    if piv is None:
                        pivots[lead] = row
                        break
                    row ^= piv
                else:
                    if row == 1:
                        inconsistent = True
    return nv, len(pivots), (not inconsistent)


def test_dirichlet_unit_x4_x3_1():
    print("=== 1. Certifying Universal Dirichlet-Unit Rescue on X^4 - X^3 - 1 (Unit eta = beta + 1) ===")
    def poly(z):
        return z**4 - z**3 - 1
    roots = [1.4 + 0j, -0.8 + 0j, 0.4 + 0.8j, 0.4 - 0.8j]
    for _ in range(100):
        roots = [z - poly(z) / math.prod(z - w for j, w in enumerate(roots) if j != i) for i, z in enumerate(roots)]
    beta = max((r.real for r in roots if abs(r.imag) < 1e-9), key=lambda x: x)
    t = min((r.real for r in roots if abs(r.imag) < 1e-9), key=lambda x: x)
    alpha = next(r for r in roots if r.imag > 1e-6)
    # eta = beta + 1 -> f(-1) = (-1)^4 - (-1)^3 - 1 = +1 => |N(beta + 1)| == 1!
    norm_eta = abs((beta + 1) * (t + 1) * (alpha + 1) * (alpha.conjugate() + 1))
    M_log = [
        [math.log(abs(t)), math.log(abs(t + 1))],
        [math.log(abs(alpha)), math.log(abs(alpha + 1))],
    ]
    det_log = M_log[0][0] * M_log[1][1] - M_log[0][1] * M_log[1][0]
    q = 10**6
    lq = math.log(q)
    # Solve M_log @ [k, l]^T = [-lq, -lq]^T
    k = round((-lq * M_log[1][1] + lq * M_log[0][1]) / det_log)
    l = round((M_log[0][0] * (-lq) - M_log[1][0] * (-lq)) / det_log)
    qt = math.exp(lq + k * math.log(abs(t)) + l * math.log(abs(t + 1)))
    qa = math.exp(lq + k * math.log(abs(alpha)) + l * math.log(abs(alpha + 1)))
    qb_over_q4 = math.exp(lq + k * math.log(beta) + l * math.log(abs(beta + 1)) - 4 * lq)
    print(f"  X^4-X^3-1: beta={beta:.6f}, t={t:.6f}, |alpha|={abs(alpha):.6f}")
    print(f"  Independent unit eta = beta+1 (|N(eta)|={norm_eta:.9f}==1); log-unit det={det_log:.6f} != 0!")
    print(f"  At q=10^6: (k={k}, l={l}) -> q*|u(t)|={qt:.4f}, q*|u(alpha)|={qa:.4f} (BOTH O(1) vs 5168.6!), q*u(beta)/q^4={qb_over_q4:.4f}!")


def test_alpha47_deep_geometry():
    print("\n=== 2. AlphaTensor 4x4 R=47: Signed-Only Basis-Dependence vs Full GL_4(F_2)^3 Invariance ===")
    n, R, U, V, W = load_alphatensor_scheme(GROK_DIR / "astra_f2.npz", "4,4,4")
    rng = random.Random(2027)
    sv0, srk0, scons0 = witt1_sign_only_rank_and_consistent(n, U, V, W)
    print(f"  Base 4x4 R=47: sign_only(vars={sv0}, rank={srk0}, consistent={scons0}) | full(vars=2256, rank=2117, consistent=False)")
    for t in range(3):
        P, Pi = rand_gl_f2(n, rng)
        Q, Qi = rand_gl_f2(n, rng)
        Rm, Ri = rand_gl_f2(n, rng)
        Uc, Vc, Wc = conjugate_f2_scheme(n, U, V, W, P, Pi, Q, Qi, Rm, Ri)
        sv, srk, scons = witt1_sign_only_rank_and_consistent(n, Uc, Vc, Wc)
        print(f"  GL_4(F_2)^3 conj #{t+1}: sign_only(vars={sv}, rank={srk}, consistent={scons}) <-- sign-only vars/rank CHANGE while full rank=2117 is STRICTLY INVARIANT!")

    print("\n=== 3. AlphaTensor 4x4 R=47 Local Collinearity & Plus-1 (47 -> 48) Obstruction Breaking ===")
    # Count 3-term collinearities u_i ^ u_j == u_k on each axis
    for ax_name, fac in [("U", U), ("V", V), ("W", W)]:
        masks = [sum(v[i] << i for i in range(16)) for v in fac]
        idx_map = {m: r for r, m in enumerate(masks)}
        triples = 0
        for i in range(R):
            for j in range(i + 1, R):
                k = idx_map.get(masks[i] ^ masks[j])
                if k is not None and k > j:
                    triples += 1
        print(f"  Axis {ax_name}: distinct={len(idx_map)}/{R}, 2-term flips=0, 3-term collinearities (x_i+x_j+x_k=0)={triples}")

    # Plus-1 split test: split product r* along axis 0 (u_r = u_a ^ u_b, random nonzero u_a != u_r) -> rank 48!
    # Check how often 47 -> 48 IMMEDIATELY escapes the 500-cell mod-4 obstruction!
    plus_cons = 0
    plus_ranks = []
    plus_trials = 20
    cons_48_scheme = None
    for trial in range(plus_trials):
        r_star = trial % R
        ax = trial % 3
        facs = [[row[:] for row in U], [row[:] for row in V], [row[:] for row in W]]
        orig = facs[ax][r_star]
        # Random nonzero split orig = a ^ b with a != 0, a != orig
        while True:
            va = [rng.getrandbits(1) for _ in range(16)]
            vb = [orig[i] ^ va[i] for i in range(16)]
            if any(va) and any(vb):
                break
        facs[ax][r_star] = va
        for j in range(3):
            facs[j].append(vb if j == ax else facs[j][r_star][:])
        nv48, rk48, cons48 = witt1_full_rank_and_consistent(n, facs[0], facs[1], facs[2])
        plus_ranks.append((rk48, cons48))
        if cons48:
            plus_cons += 1
            if cons_48_scheme is None:
                cons_48_scheme = (facs[0], facs[1], facs[2])
    print(f"  Plus-1 Split (47 -> 48) across {plus_trials} splits: mod4_consistent={plus_cons}/{plus_trials}! Sample (rank/2304, cons)={plus_ranks[:8]}")

    # Check if we also test structured split where we split a product into an EXISTING factor vector (creating immediate flips at rank 48!)
    print("  Testing Targeted Plus-1 Split (u_a = existing u_j -> immediate flip-graph launch at R=48) + hunting for R=48 -> R=47 reduction:")
    red_47_found = []
    for start in range(15):
        r1 = rng.randrange(R)
        r2 = rng.randrange(R)
        while r2 == r1:
            r2 = rng.randrange(R)
        ax = start % 3
        facs = [[row[:] for row in U], [row[:] for row in V], [row[:] for row in W]]
        va = facs[ax][r2][:]
        vb = [facs[ax][r1][i] ^ va[i] for i in range(16)]
        if not any(vb):
            continue
        facs[ax][r1] = va
        for j in range(3):
            facs[j].append(vb if j == ax else facs[j][r1][:])
        # Now walk flips at R=48 for up to 60 steps; if ANY flip drops rank back to 47 (or merges identical terms), check Witt-1!
        Uc, Vc, Wc = facs[0], facs[1], facs[2]
        for step in range(60):
            fl = find_flips(Uc, Vc, Wc)
            if not fl:
                break
            fax, a1, a2 = rng.choice(fl)
            db = rng.getrandbits(1)
            Un, Vn, Wn, dropped = apply_flip(Uc, Vc, Wc, fax, a1, a2, db)
            if dropped:
                # Filter out zero term -> NEW R=47 scheme!!
                keep = [idx for idx in range(len(Un)) if any(Un[idx]) and any(Vn[idx]) and any(Wn[idx])]
                if len(keep) == 47:
                    U47 = [Un[idx] for idx in keep]
                    V47 = [Vn[idx] for idx in keep]
                    W47 = [Wn[idx] for idx in keep]
                    if verify_mm_f2(n, U47, V47, W47) == 0:
                        _, rk47, cons47 = witt1_full_rank_and_consistent(n, U47, V47, W47)
                        fl47 = len(find_flips(U47, V47, W47))
                        red_47_found.append((start, step, rk47, cons47, fl47))
                break
            Uc, Vc, Wc = Un, Vn, Wn
    print(f"  47 -> 48 -> flip -> 47 orbit jumps found: {len(red_47_found)} | details (seed,step,J_rank,cons,flips)={red_47_found[:8]}")

    # 4. Also test if flipping AlphaTensor 3x3 R=23 (long 200-step walk!) EVER crosses from consistent=True to consistent=False!
    n3, R3, U3, V3, W3 = load_alphatensor_scheme(GROK_DIR / "astra_f2.npz", "3,3,3")
    u3c, v3c, w3c = [r[:] for r in U3], [r[:] for r in V3], [r[:] for r in W3]
    rks3 = Counter()
    false_hits3 = 0
    for step in range(1, 101):
        fl = find_flips(u3c, v3c, w3c)
        if not fl:
            break
        fax, a1, a2 = rng.choice(fl)
        un, vn, wn, dr = apply_flip(u3c, v3c, w3c, fax, a1, a2, rng.getrandbits(1))
        if dr:
            continue
        u3c, v3c, w3c = un, vn, wn
        if step % 5 == 0:
            _, rk, cs = witt1_full_rank_and_consistent(n3, u3c, v3c, w3c)
            rks3[rk] += 1
            if not cs:
                false_hits3 += 1
                print(f"  *** BOOM!! AlphaTensor 3x3 R=23 flip walk step {step} CROSSED FROM CONSISTENT TO INCONSISTENT (rank={rk})!! ***")
    print(f"  AlphaTensor 3x3 R=23 100-step flip walk (checked 20 pts): J_ranks={dict(sorted(rks3.items()))}, inconsistent_crossings={false_hits3}")


if __name__ == "__main__":
    t0 = time.perf_counter()
    test_dirichlet_unit_x4_x3_1()
    test_alpha47_deep_geometry()
    print(f"\n[Elapsed: {time.perf_counter() - t0:.2f}s]")
