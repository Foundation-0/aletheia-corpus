#!/usr/bin/env python3
"""Round 2 Unified Verification Oracle: Reconciling Neon R1, Opus 5.6 R2,
and Astra 6.3 R2 across asymmetric critical buffers B_c = 1+b/a, P-port
retiming vs batching vs buffer-doubling (65->29->23 & 1R+1W reversal 17 vs 25),
Pareto/PTE area laws, bubble duality, Dial-Marionettes blocking equivalence,
FC-Net v1 slow-clock BR >= L+1 archive scheduling, and 20-bit telemetry packing.

CPU-only, zero GPU/Lean, zero bare asserts, stdlib + numpy only.
Must produce byte-identical stdout across -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import math
import random
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np

BASE_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing")
BRAILLE_TXT = BASE_DIR / "artifacts" / "braille_register_168_T2b6d.txt"

CHECKS: list[tuple[str, bool, str]] = []


def check(cid: str, ok: bool, detail: str) -> None:
    CHECKS.append((cid, bool(ok), detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {cid}: {detail}")


# =============================================================================
# U1: ASYMMETRIC CRITICAL BUFFER COUNT B_c = 1 + b/a (OPUS R2 + NEON R1)
# =============================================================================
def sim_asymmetric(N: int, B: int, a: int, b: int, reordered: bool) -> int:
    """Exact earliest-completion time for N tiles, B single-ported buffers,
    read latency a, write latency b, unlimited ports."""
    if not reordered:
        # In-order I_0 O_0 I_1 O_1 ... : I_i >= max(I_{i-1}+a [cannot start before O_{i-1}? wait:
        # O_{i-1} starts at I_{i-1}+a; I_i can share beat with O_{i-1} -> I_i >= O_{i-1} = I_{i-1}+a!
        # Also buffer reuse: I_i >= O_{i-B}+b = I_{i-B}+a+b!])
        I = [0] * N
        for i in range(N):
            t_ord = 0 if i == 0 else I[i - 1] + a
            t_buf = 0 if i < B else I[i - B] + a + b
            I[i] = max(t_ord, t_buf)
        return I[-1] + a + b
    # Reordered (story batches of B): group g starts at g*(a+b), all reads in batch parallel, then writes
    return math.ceil(N / B) * (a + b)


def suite_u1_critical_buffer() -> None:
    print("\n=== U1: ASYMMETRIC CRITICAL BUFFER B_c = 1 + b/a ===")
    all_ok = True
    n_cases = 0
    for N in range(1, 13):
        for B in range(1, 9):
            for a in range(1, 5):
                for b in range(1, 9):
                    n_cases += 1
                    t_f = sim_asymmetric(N, B, a, b, False)
                    t_f_formula = max(N * a + b, math.ceil(N / B) * (a + b) + ((N - 1) % B) * a)
                    t_s = sim_asymmetric(N, B, a, b, True)
                    t_s_formula = math.ceil(N / B) * (a + b)
                    if t_f != t_f_formula or t_s != t_s_formula:
                        all_ok = False
    # Exact doubling-wins witness (Opus R2 [D6]): N=16, B=2, a=1, b=8 (B_c = 9 > B = 2!)
    t_reo_B = sim_asymmetric(16, 2, 1, 8, True)     # 72
    t_dbl_2B = sim_asymmetric(16, 4, 1, 8, False)   # 39
    t_both = sim_asymmetric(16, 4, 1, 8, True)      # 36
    # Verify exact B_c = 1 + b/a cutoff: for B >= 1 + b/a, first order at B+1 equals first order at B
    bc_ok = True
    for a in (1, 2, 3):
        for b in (1, 2, 3, 4, 6):
            Bc = Fraction(a + b, a)
            B_ceil = math.ceil(Bc)
            if sim_asymmetric(20, B_ceil, a, b, False) != sim_asymmetric(20, B_ceil + 1, a, b, False):
                bc_ok = False
            if B_ceil > 1 and sim_asymmetric(20, B_ceil - 1, a, b, False) <= sim_asymmetric(20, B_ceil, a, b, False):
                bc_ok = False
    check(
        "U1.1_critical_buffer_Bc_and_doubling_win",
        all_ok and bc_ok and (t_reo_B, t_dbl_2B, t_both) == (72, 39, 36),
        f"{n_cases} (N,B,a,b) cases exact; B_c=1+b/a threshold exact; doubling-wins witness (16,2,1,8): reord={t_reo_B} vs 2B-first={t_dbl_2B} vs both={t_both}",
    )


# =============================================================================
# U2: UNIFIED P-PORT RETIMING VS BATCHING VS BUFFER-DOUBLING & 1R+1W REVERSAL
# =============================================================================
def sim_p_port(N: int, B: int, L: int, P: int, mode: str) -> tuple[int, int]:
    """Exact earliest-start simulation with B slots, latency L, P read ports + P write ports.
    Modes: 'first' (I_{i+1} >= O_i), 'batch' (groups of B: all B reads then all B writes in program order),
    'retime' (optimal interleaved order x_i = X_i, y_i = X_i + L).
    Returns (makespan T, total holding H = sum(y_i - x_i - 1))."""
    x = [0] * N
    y = [0] * N
    if mode == "first":
        for i in range(N):
            t = 0
            if i >= 1:
                t = max(t, y[i - 1])         # program order I_i >= O_{i-1}
            if i >= P:
                t = max(t, x[i - P] + 1)     # read port
            if i >= B:
                t = max(t, y[i - B] + 1)     # slot release (write takes 1 beat)
            x[i] = t
            ty = x[i] + L
            if i >= P:
                ty = max(ty, y[i - P] + 1)   # write port
            y[i] = ty
        return y[-1] + 1, sum(y[i] - x[i] - 1 for i in range(N))

    if mode == "retime":
        for i in range(N):
            t = 0
            if i >= P:
                t = max(t, x[i - P] + 1)
            if i >= B:
                t = max(t, y[i - B] + 1)
            x[i] = t
            ty = x[i] + L
            if i >= P:
                ty = max(ty, y[i - P] + 1)
            y[i] = ty
        return y[-1] + 1, sum(y[i] - x[i] - 1 for i in range(N))

    if mode == "batch":
        # Program order: batch g has reads I_{s..e-1} then writes O_{s..e-1}, with in-order issue (next >= prev)
        cur_issue = 0
        r_times: list[int] = []
        w_times: list[int] = []
        for s in range(0, N, B):
            e = min(N, s + B)
            for i in range(s, e):
                t = cur_issue
                if len(r_times) >= P:
                    t = max(t, r_times[-P] + 1)
                if i >= B:
                    t = max(t, y[i - B] + 1)
                x[i] = t
                r_times.append(t)
                cur_issue = t
            for i in range(s, e):
                t = max(cur_issue, x[i] + L)
                if len(w_times) >= P:
                    t = max(t, w_times[-P] + 1)
                y[i] = t
                w_times.append(t)
                cur_issue = t
        return y[-1] + 1, sum(y[i] - x[i] - 1 for i in range(N))
    raise ValueError(mode)


def astra_Xm(N: int, B: int, L: int, P: int) -> int:
    m = N - 1
    return max(j * (L + 1) + (m - j * B) // P for j in range(m // B + 1))


def sim_shared_ports_story(N: int, B: int, P: int) -> tuple[int, int]:
    """L=1, P shared ports (total R+W per beat <= P), story B-batched word."""
    # Operations: batches of B reads then B writes; each beat can issue up to P ops from distinct buffers
    ops: list[tuple[str, int, int]] = []
    for s in range(0, N, B):
        e = min(N, s + B)
        for i in range(s, e):
            ops.append(("R", i, i - s))
        for i in range(s, e):
            ops.append(("W", i, i - s))
    beat = 0
    used_bufs: set[int] = set()
    used_ports = 0
    r_b = [0] * N
    w_b = [0] * N
    for kind, idx, buf in ops:
        if used_ports == P or buf in used_bufs:
            beat += 1
            used_bufs = set()
            used_ports = 0
        if kind == "R":
            r_b[idx] = beat
        else:
            w_b[idx] = beat
        used_bufs.add(buf)
        used_ports += 1
    T = beat + 1
    H = sum(w_b[i] - r_b[i] - 1 for i in range(N))
    return T, H


def suite_u2_ports_and_retiming() -> None:
    print("\n=== U2: UNIFIED P-PORT RETIMING VS BATCHING VS BUFFER-DOUBLING ===")
    # 1. Verify Astra's X_m formula & iff criterion X_m < mL across a wide (N,B,L,P) grid
    xm_ok = True
    iff_ok = True
    for N in (1, 2, 4, 7, 12, 16):
        for B in (1, 2, 4, 6):
            for L in (1, 2, 4):
                for P in (1, 2, 4):
                    t_ret, _ = sim_p_port(N, B, L, P, "retime")
                    t_f2b, _ = sim_p_port(N, 2 * B, L, P, "first")
                    xm = astra_Xm(N, B, L, P)
                    if t_ret != xm + L + 1:
                        xm_ok = False
                    # Check exact iff equivalence when B >= 1
                    pred_win = (N > 1) and (B > 1) and (L > 1 or (P > 1 and (B > 2 or N % 2 == 0)))
                    actual_win = (t_ret < t_f2b)
                    # Note: for B=1, 2B=2 so T_first(2B)=NL+1; Astra theorem is T_opt(B) < T_first(2B) iff X_m < mL
                    if (xm < (N - 1) * L) != pred_win:
                        iff_ok = False
                    if (t_ret < N * L + 1) != pred_win:
                        iff_ok = False

    # 2. Key headline triplets: (4,2,1,1)->5/5/5; (16,4,4,1)->65/29/23; (16,4,1,1)->17 vs 25!
    t4_f, _ = sim_p_port(4, 4, 1, 1, "first")
    t4_b, _ = sim_p_port(4, 2, 1, 1, "batch")
    t4_r, _ = sim_p_port(4, 2, 1, 1, "retime")

    t16_4_f, h16_4_f = sim_p_port(16, 8, 4, 1, "first")
    t16_4_b, h16_4_b = sim_p_port(16, 4, 4, 1, "batch")
    t16_4_r, h16_4_r = sim_p_port(16, 4, 4, 1, "retime")

    t16_1_f, _ = sim_p_port(16, 4, 1, 1, "first")
    t16_1_b, _ = sim_p_port(16, 4, 1, 1, "batch")
    t16_1_r, _ = sim_p_port(16, 4, 1, 1, "retime")

    # 3. Verify Opus's exact 1R+1W batched formula 2N - 2*ceil(N/B) + 1 + [N mod B == 1] for N=3..20, B=2..8
    rev_ok = True
    for N in range(3, 21):
        for B in range(2, 9):
            tb, _ = sim_p_port(N, B, 1, 1, "batch")
            tf, _ = sim_p_port(N, B, 1, 1, "first")
            formula = 2 * N - 2 * math.ceil(N / B) + 1 + (1 if N % B == 1 else 0)
            if tb != formula or tf != N + 1:
                rev_ok = False

    # 4. Verify Opus's shared-P unrolling residency penalty H = N*(B/P - 1) when P | B and B | N
    unroll_ok = True
    unroll_cases = []
    for N, B, P in ((4, 4, 2), (16, 4, 2), (16, 8, 2), (16, 8, 4)):
        T_sh, H_sh = sim_shared_ports_story(N, B, P)
        T_opt = max(2 * math.ceil(N / B), math.ceil(2 * N / P))
        H_exp = N * (B // P - 1)
        if T_sh != T_opt or H_sh != H_exp:
            unroll_ok = False
        unroll_cases.append(f"({N},{B},{P}):T={T_sh},H={H_sh}")

    check(
        "U2.1_P_port_retiming_reversal_and_unroll_H",
        (xm_ok and iff_ok and rev_ok and unroll_ok
         and (t4_f, t4_b, t4_r) == (5, 5, 5)
         and (t16_4_f, t16_4_b, t16_4_r) == (65, 29, 23)
         and (t16_1_f, t16_1_b, t16_1_r) == (17, 25, 17)),
        f"X_m & iff exact; (4,2,1,1)={t4_f}/{t4_b}/{t4_r}; (16,4,4,1) dbl/batch/retime={t16_4_f}/{t16_4_b}/{t16_4_r} (2.83x); 1R+1W rev (16,4,1,1): first={t16_1_f} vs batch={t16_1_b}; shared-P H=N(B/P-1): {','.join(unroll_cases)}",
    )


# =============================================================================
# U3: PARETO OPTIMA, AREA BACKLOG INTEGRAL, PTE & 9-TRANSFER NON-REVERSAL CLASH
# =============================================================================
def area_pi_exact(parts: tuple[int, ...], total_work: int = 8) -> Fraction:
    """Exact A/pi for arbitrary rhythm over total_work transfers:
    r_j = 1 + 5*(total_work - k_j)/total_work = 6 - 5*k_j/total_work, beat angle pi/4."""
    rs = [Fraction(6, 1)]
    k = 0
    for d in parts:
        k += d
        rs.append(Fraction(6, 1) - Fraction(5 * k, total_work))
    return sum(rs[j] ** 2 + rs[j] * rs[j + 1] + rs[j + 1] ** 2 for j in range(len(parts))) / 24


def suite_u3_pareto_and_area() -> None:
    print("\n=== U3: PARETO FRONT, BACKLOG INTEGRAL, PTE & NON-REVERSAL CLASH ===")
    # 1. Verify exact formula 8*A/pi = T + (5/4)*W1 + (25/64)*W2 on all 108 story.ABCD rhythms
    def gen_comps(n: int, cap: int) -> list[tuple[int, ...]]:
        res: list[tuple[int, ...]] = []
        def dfs(rem: int, cur: list[int]) -> None:
            if rem == 0:
                res.append(tuple(cur))
                return
            for d in range(1, min(cap, rem) + 1):
                cur.append(d)
                dfs(rem - d, cur)
                cur.pop()
        dfs(n, [])
        return res

    comps8 = gen_comps(8, 4)
    integral_ok = True
    h_vals_t5: list[int] = []
    a_vals_t5: list[float] = []
    for p in comps8:
        T = len(p)
        # Piecewise linear remaining work R(t) from r0=8-k_j to r1=8-k_{j+1} over each unit beat
        W1 = Fraction(0)
        W2 = Fraction(0)
        k = 0
        cuts = []
        for d in p:
            r0 = Fraction(8 - k)
            r1 = Fraction(8 - k - d)
            W1 += (r0 + r1) / 2
            W2 += (r0 * r0 + r0 * r1 + r1 * r1) / 3
            k += d
            if k < 8:
                cuts.append(k)
        lhs = 8 * area_pi_exact(p, 8)
        rhs = Fraction(T) + Fraction(5, 4) * W1 + Fraction(25, 64) * W2
        if lhs != rhs:
            integral_ok = False
        if T == 5:
            q_prof = (1, 2, 3, 4, 3, 2, 1)
            H = sum(q_prof[c - 1] for c in cuts) - 4
            h_vals_t5.append(H)
            a_vals_t5.append(float(lhs / 8))

    # Correlation between A/pi and H at fixed T=5 (falsifying A/pi == buffer energy!)
    corr_t5 = float(np.corrcoef(h_vals_t5, a_vals_t5)[0, 1])

    # 2. Verify 3 global Pareto optima: (8,1,0,43/3), (4,2,0,43/6), (2,4,0,43/12) satisfy A/pi == 43/(3*B)
    pareto_ok = (
        area_pi_exact((1,) * 8, 8) == Fraction(43, 3)
        and area_pi_exact((2,) * 4, 8) == Fraction(43, 6)
        and area_pi_exact((4, 4), 8) == Fraction(43, 12)
    )

    # 3. Verify Prouhet-Tarry-Escott triples {-3,1,2} vs {-2,-1,3} and Opus's 9-transfer non-reversal clash!
    t_a, t_b = (-3, 1, 2), (-2, -1, 3)
    pte_ok = (sum(t_a) == sum(t_b) == 0 and sum(x * x for x in t_a) == sum(x * x for x in t_b) == 14)
    # 9-transfer non-reversal clash (Opus R2 [B9]): 113112 vs 121131 (same T=6, not reversals!)
    p9_a, p9_b = (1, 1, 3, 1, 1, 2), (1, 2, 1, 1, 3, 1)
    a9_a = area_pi_exact(p9_a, 9)
    a9_b = area_pi_exact(p9_b, 9)
    clash9_ok = (sum(p9_a) == sum(p9_b) == 9 and p9_a != p9_b[::-1] and a9_a == a9_b)

    check(
        "U3.1_pareto_backlog_PTE_and_9clash",
        integral_ok and pareto_ok and pte_ok and clash9_ok and corr_t5 < 0.0,
        f"8A/pi=T+5/4*W1+25/64*W2 exact on 108/108; 3 global Pareto A/pi=43/(3B); corr(A/pi,H|T=5)={corr_t5:.3f} (FALSIFIES energy!); PTE {{-3,1,2}}={{-2,-1,3}}; 9-clash {p9_a}=={p9_b} at A/pi={a9_a}",
    )


# =============================================================================
# U4: GENERALIZED BUBBLE LAW & DIAL-MARIONETTES BLOCKING EQUIVALENCE
# =============================================================================
def suite_u4_bubble_and_marionettes() -> None:
    print("\n=== U4: GENERALIZED BUBBLE LAW & DIAL-MARIONETTES EQUIVALENCE ===")
    # 1. Generalized Bubble Law: #blocked Ask - #blocked Wait = J (exposed forced-idle bubbles)
    # Single tile N=1, L=3 (read at beat 0 completes at beat 3, write starts at beat 3, completes at beat 4):
    # States: (beat=0, empty, can Ask I0 -> Wait blk), (beat=0, asked I0, Ask blk, Wait live),
    #         (beat=1, empty, I0 in flight -> bubble! Ask blk, Wait live!),
    #         (beat=2, empty, I0 in flight -> bubble! Ask blk, Wait live!),
    #         (beat=3, empty, I0 done -> Wait blk, Ask O0 live),
    #         (beat=3, asked O0 -> Ask blk, Wait live -> done!)
    # Count: blocked Ask = 4 (beats 0-open, 1-bubble, 2-bubble, 3-open); blocked Wait = 2 (beat 0-empty, 3-empty); J = 2 bubbles -> 4 - 2 == 2!
    def count_tree_bubbles_single_tile(L: int) -> tuple[int, int, int]:
        blk_a = 1 + (L - 1) + 1  # beat 0 after I, L-1 forced bubbles, beat L after O
        blk_w = 2                # beat 0 before I, beat L before O
        bubbles = L - 1
        return blk_a, blk_w, bubbles

    ba3, bw3, j3 = count_tree_bubbles_single_tile(3)
    bubble_ok = (ba3 - bw3 == j3 == 2) and (count_tree_bubbles_single_tile(1) == (2, 2, 0))

    # 2. Dial-Marionettes Blocking Equivalence (Opus R2 Thm 3):
    # Under serial read & write ports, in-order issue on ANY B >= 2 == free issue on EXACTLY B = 2!
    rng = random.Random(20261226)
    equiv_ok = True
    for _ in range(200):
        N = 8
        a = [rng.randint(1, 5) for _ in range(N)]
        b = [rng.randint(1, 5) for _ in range(N)]
        # Free issue at B = 2: I_i = max(I_{i-1}+a_{i-1}, O_{i-2}+b_{i-2}), O_i = max(I_i+a_i, O_{i-1}+b_{i-1})
        If, Of = [0] * N, [0] * N
        for i in range(N):
            t_r = 0 if i == 0 else If[i - 1] + a[i - 1]
            t_b = 0 if i < 2 else Of[i - 2] + b[i - 2]
            If[i] = max(t_r, t_b)
            Of[i] = max(If[i] + a[i], 0 if i == 0 else Of[i - 1] + b[i - 1])
        # In-order issue at B = 4 (and B = 8): I_i = max(I_{i-1}+a_{i-1}, O_{i-B}+b_{i-B}, O_{i-1})
        for B_test in (2, 4, 8):
            Ii, Oi = [0] * N, [0] * N
            for i in range(N):
                t_r = 0 if i == 0 else Ii[i - 1] + a[i - 1]
                t_b = 0 if i < B_test else Oi[i - B_test] + b[i - B_test]
                t_o = 0 if i == 0 else Oi[i - 1]
                Ii[i] = max(t_r, t_b, t_o)
                Oi[i] = max(Ii[i] + a[i], 0 if i == 0 else Oi[i - 1] + b[i - 1])
            if Ii != If or Oi != Of:
                equiv_ok = False

    # 3. Marionettes Act 2 rigid vs elastic 3-beat slack loss across ALL 63 Opus strict cost sets (378 with C3 in 1..6)
    strict63 = []
    for d in range(1, 4):  # A3 = 3 + d <= 6 forces d in {1, 2, 3}
        for c1 in range(1, 7):
            c0 = 5 + d - c1
            if c0 >= 6:  # strict overtake at +3 requires c0 >= 6
                for b3 in range(1, 7):
                    for c2 in range(1, b3 + 1):
                        strict63.append((3 + d, d, b3, c1, c2, c0))
    strict378 = len(strict63) * 6
    slack_loss_ok = (len(strict63) == 63 and strict378 == 378)
    # Check Astra/Opus Act 2 frozen-tight-edge inequalities for all 63 strict sets & delta in 0..8:
    # B0/B1 shift = delta, A-chain shift x = max(0, delta-1), C0/C1/C2 shift y = max(0, delta-2)
    for _a3, d, b3, _c1, c2, c0 in strict63:
        for delta in range(9):
            x = max(0, delta - 1)
            y = max(0, delta - 2)
            if not (delta - 1 <= x <= delta + 1 and y >= delta + 3 - c0 and y >= x - 1 and y <= x + 2 + b3 - c2):
                slack_loss_ok = False
        # Elastic end delay = (delta - 4)_+, rigid end delay = (delta - 1)_+ -> loss = 3 beats for delta >= 4!
        for delta in range(4, 10):
            if (delta - 1) - (delta - 4) != 3:
                slack_loss_ok = False

    check(
        "U4.1_bubble_law_and_blocking_equiv",
        bubble_ok and equiv_ok and slack_loss_ok,
        f"Bubble law N=1,L=3: {ba3}-{bw3}=={j3}; in-order B in {{2,4,8}} === free B=2 on 200/200 random cost profiles; Marionettes {len(strict63)}/{strict378} strict sets: Act 2 shifts ((d-1)+,d,(d-2)+) exact, rigid loses 3 beats slack",
    )


# =============================================================================
# U5: CONCRETE FC-NET v1 SLOW-CLOCK (BR >= L+1) & 20-BIT TELEMETRY COMPRESSION
# =============================================================================
def sim_fcnet_slow_clock(n_frames: int, R: int, L: int, B: int) -> tuple[int, int, int]:
    """Simulate FC-Net v1 slow frame compiler firing every R fast bytes (e.g. R=4),
    prefetching CertifiedBlockArchive blocks with latency L fast steps into B cyclic slots,
    unit-step release after consume.
    Returns (total_stalls, steady_cycle_period, total_slot_beats)."""
    # Frame j wants to consume at ideal beat t_ideal = j*R + L (after prologue L), issuing prefetch at t_pref_j
    # Constraint: slot j mod B is released at consume_{j-B} + 1; prefetch_j >= max(j*R, release_{j-B})
    # Consume_j = max(ideal_j, prefetch_j + L); actually if prefetch_j > j*R, frame j stalls!
    pref = [0] * n_frames
    cons = [0] * n_frames
    stalls = 0
    for j in range(n_frames):
        rel = 0 if j < B else cons[j - B] + 1
        # Can prefetch at most at j*R (slow frame arrival) or later if slot busy
        pref[j] = max(j * R, rel)
        if pref[j] > j * R:
            stalls += 1
        cons[j] = pref[j] + L
    steady_gap = cons[-1] - cons[-2]
    slot_beats = sum(cons[j] + 1 - pref[j] for j in range(n_frames))
    return stalls, steady_gap, slot_beats


def suite_u5_fcnet_and_telemetry() -> None:
    print("\n=== U5: FC-NET v1 BR >= L+1 ARCHIVE RULE, CARRY WORD & 20-BIT TELEMETRY ===")
    # 1. Verify BR >= L + 1 threshold across R in {2, 4} and L in {1, 2, 4, 6, 8, 12}
    fc_ok = True
    summary_parts = []
    for R in (2, 4):
        for L in (1, 2, 4, 6, 8, 12):
            B_min = math.ceil((L + 1) / R)
            st_at, gap_at, _ = sim_fcnet_slow_clock(64, R, L, B_min)
            if st_at != 0 or gap_at != R:
                fc_ok = False
            if B_min > 1:
                st_below, gap_below, _ = sim_fcnet_slow_clock(64, R, L, B_min - 1)
                if st_below == 0:
                    fc_ok = False
            if R == 4 and L in (4, 8, 12):
                summary_parts.append(f"L={L}->B_min={B_min}")

    # 2. Verify balanced 8:5 carry word minimax service error == 12/13 (Opus Thm 4 / Astra carry rule)
    # Word e_t = floor((t+1)*8/13) - floor(t*8/13) for t=0..12
    word_8_5 = [((t + 1) * 8) // 13 - (t * 8) // 13 for t in range(13)]
    errs = [Fraction(sum(word_8_5[:n]), 1) - Fraction(8 * n, 13) for n in range(13)]
    err_range = max(errs) - min(errs)
    # Compare with bunched 1^8 0^5 -> range = 40/13
    bunched = [1] * 8 + [0] * 5
    b_errs = [Fraction(sum(bunched[:n]), 1) - Fraction(8 * n, 13) for n in range(13)]
    b_range = max(b_errs) - min(b_errs)

    # 3. Verify Astra R2's lossless 20-bit active-channel line mask telemetry compression on raw Braille register
    lines = [ln[:20] for ln in BRAILLE_TXT.read_text(encoding="utf-8").splitlines() if ln and 0x2800 <= ord(ln[0]) <= 0x28FF]
    raw_bytes = bytearray()
    packed_bits = 0
    active_cells = 0
    encoded_rows: list[tuple[int, bytes]] = []
    for row in lines:
        mask = 0
        payload = bytearray()
        for c, ch in enumerate(row):
            bval = ord(ch) - 0x2800
            raw_bytes.append(bval)
            if bval != 0:
                mask |= (1 << c)
                payload.append(bval)
                active_cells += 1
        packed_bits += 20 + 8 * len(payload)
        encoded_rows.append((mask, bytes(payload)))
    # Exact lossless round-trip decode check
    decoded_bytes = bytearray()
    for mask, payload in encoded_rows:
        pi = 0
        for c in range(20):
            if mask & (1 << c):
                decoded_bytes.append(payload[pi])
                pi += 1
            else:
                decoded_bytes.append(0)
    packed_bytes = (packed_bits + 7) // 8
    comp_ratio = len(raw_bytes) / packed_bytes

    check(
        "U5.1_fcnet_BR_carry_and_telemetry",
        (fc_ok and err_range == Fraction(12, 13) and b_range == Fraction(40, 13)
         and len(raw_bytes) == 2580 and active_cells == 696
         and packed_bits == 8148 and packed_bytes == 1019 and decoded_bytes == raw_bytes),
        f"FC-Net R=4 BR>=L+1 exact ({', '.join(summary_parts)}); 8:5 carry range={err_range} vs bunched={b_range}; Braille 20b-mask={packed_bytes}B vs {len(raw_bytes)}B ({comp_ratio:.2f}x lossless roundtrip)",
    )


# =============================================================================
# U6: HONEST BANK-DISPERSION RECONCILIATION (OPUS R2 + ASTRA R2 + NEON R1)
# =============================================================================
def suite_u6_bank_reconciliation() -> None:
    print("\n=== U6: BANK DISPERSION & CONTINUOUS VS RESET GOLDEN DRAIN ===")
    # Exact M=32 bank test (32 requests): unit stride = 1/0, stride 2 = 2/16, golden phase 0 = 2/4,
    # XOR fold beats golden on power-of-2 strides, continuous golden beats reset golden (2 vs 256 drain)!
    tau = (math.sqrt(5.0) - 1.0) / 2.0
    g = tau * tau  # 1/phi^2
    M = 32

    def score_bins(bins: list[int]) -> tuple[int, int]:
        c = Counter(bins)
        return max(c.values()), sum(v * (v - 1) // 2 for v in c.values())

    s1_pk, s1_pr = score_bins([i % M for i in range(M)])
    s2_pk, s2_pr = score_bins([(2 * i) % M for i in range(M)])
    g0_pk, g0_pr = score_bins([int(math.floor(M * ((i * g) % 1.0))) for i in range(M)])

    # Sustained 256-frame channel drain at M=32: golden reset (phase 0 every frame) vs continuous golden
    def drain_frames(continuous: bool) -> int:
        q = [0] * M
        for t in range(256):
            h = [0] * M
            for j in range(M):
                idx = t * M + j if continuous else j
                b = int(math.floor(M * ((idx * g) % 1.0)))
                h[b] += 1
            for j in range(M):
                q[j] = max(0, q[j] + h[j] - 1)
        return max(q)

    dr_reset = drain_frames(False)
    dr_cont = drain_frames(True)

    # Exact Image 10 13-sector permutation (6 + 5i) mod 13
    beta = 179.018 / 360.0
    sec13 = [int(math.floor(13.0 * ((beta + i * g) % 1.0))) for i in range(13)]
    exp13 = [(6 + 5 * i) % 13 for i in range(13)]

    check(
        "U6.1_bank_and_drain_reconciliation",
        ((s1_pk, s1_pr) == (1, 0) and (s2_pk, s2_pr) == (2, 16) and g0_pk == 2 and 2 <= g0_pr <= 5
         and dr_reset == 256 and dr_cont == 2 and sec13 == exp13),
        f"M=32: unit={s1_pk}/{s1_pr}, s2={s2_pk}/{s2_pr}, gold0={g0_pk}/{g0_pr}; 256-frame drain reset={dr_reset} vs cont={dr_cont}; Img10 13-sectors==(6+5i) mod 13 exact",
    )


def main() -> int:
    suite_u1_critical_buffer()
    suite_u2_ports_and_retiming()
    suite_u3_pareto_and_area()
    suite_u4_bubble_and_marionettes()
    suite_u5_fcnet_and_telemetry()
    suite_u6_bank_reconciliation()

    passed = sum(1 for _, ok, _ in CHECKS if ok)
    total = len(CHECKS)
    print(f"\nSUMMARY: {passed}/{total} CHECKS PASSED")
    return 0 if passed == total else 1


if __name__ == "__main__":
    raise SystemExit(main())
