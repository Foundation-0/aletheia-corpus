#!/usr/bin/env python3
"""Wave 1C exact-Q / exact-toy R4 verifier (LPI-306).

Part A: Layer-1 vs Layer-k discrete quotient chunking on a 3-level hierarchical
        Markov/grammar source. Exact entropy rates, effective horizon / gradient
        attenuation, compute and statistical-parameter scaling, matched nulls.
Part B: Reward-seeking as quotient-MDP positive-drift / negative-cost cycle,
        SGQ4 sign-asymmetry (A_wrong = +k/16, 254/256, 0/6561), L-Excursion
        potential duality and gate-vs-clip separation.
Part C: Exact orthogonal-update interference identity (continual learning).

Stdlib only. Zero floats, zero complex, zero bare asserts, zero em/en dashes.
Deterministic stdout. Safe under -I -B, -I -O -B, -I -B -W error.
"""
from __future__ import annotations

import ast
import itertools
import sys
from fractions import Fraction
from pathlib import Path

CHECKS = 0


class VerificationError(Exception):
    pass


def check(cond: bool, label: str, detail: str = "") -> None:
    global CHECKS
    if not cond:
        raise VerificationError("FAIL " + label + " " + detail)
    CHECKS += 1
    print("PASS " + label + (" | " + detail if detail else ""))


def F(n: int, d: int = 1) -> Fraction:
    return Fraction(n, d)


def log2_dyadic(p: Fraction) -> Fraction:
    """Exact log2 of a dyadic rational whose numerator is a power of two."""
    if p <= 0:
        raise VerificationError("log2 of nonpositive probability")
    n, d = p.numerator, p.denominator
    if n & (n - 1) != 0 or d & (d - 1) != 0:
        raise VerificationError("non-dyadic-power-of-two probability " + str(p))
    return Fraction(n.bit_length() - 1) - Fraction(d.bit_length() - 1)


def entropy_row(row: list[Fraction]) -> Fraction:
    total = F(0)
    for p in row:
        if p > 0:
            total -= p * log2_dyadic(p)
    return total


def self_audit() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError("bare assert found at line " + str(node.lineno))
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise VerificationError("float/complex constant at line " + str(node.lineno))
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] in ("random", "numpy", "torch"):
                    raise VerificationError("forbidden import " + a.name)
    for bad in ("\u2014", "\u2013"):
        if bad in src:
            raise VerificationError("em/en dash in source")
    check(True, "A0_ast_self_audit", "no bare asserts, no float/complex constants, no em/en dashes, no random/numpy/torch")


# ---------------------------------------------------------------- Part A
# Top level: super-phrase chain S_t in {0,1,2,3}, circulant dyadic transitions.
W = [F(1, 2), F(1, 4), F(1, 8), F(1, 8)]
T = [[W[(j - i) % 4] for j in range(4)] for i in range(4)]
PI = [F(1, 4)] * 4
PAD = 4
BYTE_ALPHA = 5


def expansion() -> tuple[list[list[int]], list[list[int]], list[int]]:
    """Grammar: super-phrase -> 2 phrases (S, PAD); phrase -> 4 bytes (p, PAD, PAD, PAD)."""
    sup_to_phrases = [[s, PAD] for s in range(4)]
    phrase_to_bytes = [[p, PAD, PAD, PAD] for p in range(BYTE_ALPHA)]
    sup_bytes = []
    for s in range(4):
        block: list[int] = []
        for p in sup_to_phrases[s]:
            block.extend(phrase_to_bytes[p])
        sup_bytes.append(block)
    return sup_to_phrases, phrase_to_bytes, sup_bytes


def model_entropy_rate(symbols_per_sup: int, order: int, emit, sup_bytes) -> Fraction:
    """Exact H(next | phase, last `order` symbols) per super-phrase.

    emit(s, j) is the symbol at position j of a super-phrase block. Contexts that
    reach before the current block are resolved by enumerating (S_prev, S_cur).
    DECLARED ASSUMPTION (T2): the phase j is part of the context (positional
    encoding), matched across all representations. Without phase, the flat
    order-1 byte model mixes 7 PAD phases and yields non-dyadic conditionals
    (1/28), whose log2 is irrational; the exact guard rejects that model class.
    All phase-aware conditionals here are dyadic powers of two.
    """
    joint: dict[tuple, Fraction] = {}
    ctx_mass: dict[tuple, Fraction] = {}
    for sp in range(4):
        for sc in range(4):
            p_pair = PI[sp] * T[sp][sc]
            if p_pair == 0:
                continue
            for j in range(symbols_per_sup):
                ctx = []
                for back in range(order, 0, -1):
                    pos = j - back
                    if pos >= 0:
                        ctx.append(emit(sc, pos))
                    else:
                        ctx.append(emit(sp, pos % symbols_per_sup))
                c = (j,) + tuple(ctx)
                x = emit(sc, j)
                joint[(c, x)] = joint.get((c, x), F(0)) + p_pair
                ctx_mass[c] = ctx_mass.get(c, F(0)) + p_pair
    h = F(0)
    for c, mass in ctx_mass.items():
        for (c2, x), p in joint.items():
            if c2 == c and p > 0:
                h -= p * log2_dyadic(p / mass)
    return h


def free_params(symbols_per_sup: int, order: int, emit, sup_bytes) -> tuple[int, int]:
    """Reachable contexts and free conditional parameters (support size - 1)."""
    ctx_support: dict[tuple, set] = {}
    for sp in range(4):
        for sc in range(4):
            if T[sp][sc] == 0:
                continue
            for j in range(symbols_per_sup):
                ctx = []
                for back in range(order, 0, -1):
                    pos = j - back
                    if pos >= 0:
                        ctx.append(emit(sc, pos))
                    else:
                        ctx.append(emit(sp, pos % symbols_per_sup))
                c = (j,) + tuple(ctx)
                ctx_support.setdefault(c, set()).add(emit(sc, j))
    n_ctx = len(ctx_support)
    n_free = sum(len(s) - 1 for s in ctx_support.values())
    return n_ctx, n_free


def position_entropy(j: int, sup_bytes) -> Fraction:
    """Exact H(X_j | X_{j-1}) at byte position j under the stationary source."""
    joint: dict[tuple, Fraction] = {}
    mass: dict[int, Fraction] = {}
    for sp in range(4):
        for sc in range(4):
            p = PI[sp] * T[sp][sc]
            if p == 0:
                continue
            prev = sup_bytes[sp][7] if j == 0 else sup_bytes[sc][j - 1]
            x = sup_bytes[sc][j]
            joint[(prev, x)] = joint.get((prev, x), F(0)) + p
            mass[prev] = mass.get(prev, F(0)) + p
    h = F(0)
    for prev, m in mass.items():
        for (pv, x), p in joint.items():
            if pv == prev and p > 0:
                h -= p * log2_dyadic(p / m)
    return h


def part_a() -> None:
    print("== PART A: hierarchical Markov/grammar chunking ==")
    sup_to_phrases, phrase_to_bytes, sup_bytes = expansion()
    check(len(sup_bytes[0]) == 8 and all(len(b) == 8 for b in sup_bytes),
          "A1_block_length", "8 bytes per super-phrase, 4 bytes per phrase, 2 phrases per super-phrase")
    stat_ok = all(sum(PI[i] * T[i][j] for i in range(4)) == PI[j] for j in range(4))
    check(stat_ok, "A2_stationary_uniform", "pi T = pi exactly, pi = (1/4,1/4,1/4,1/4)")
    h_top = entropy_row(T[0])
    check(h_top == F(7, 4), "A3_top_entropy_rate", "h_top = 7/4 bits/super-phrase")
    h_true_byte = h_top / 8
    check(h_true_byte == F(7, 32), "A4_true_byte_entropy_rate", "7/32 bits/byte (deterministic grammar expansion)")

    emit_byte = lambda s, j: sup_bytes[s][j]
    emit_phrase = lambda s, j: sup_to_phrases[s][j]
    emit_sup = lambda s, j: s

    h_flat1 = model_entropy_rate(8, 1, emit_byte, sup_bytes)
    h_flat8 = model_entropy_rate(8, 8, emit_byte, sup_bytes)
    h_l1_1 = model_entropy_rate(2, 1, emit_phrase, sup_bytes)
    h_l1_2 = model_entropy_rate(2, 2, emit_phrase, sup_bytes)
    h_l2_1 = model_entropy_rate(1, 1, emit_sup, sup_bytes)
    check(h_flat1 == F(2), "A5_flat_order1", "2 bits/super-phrase = 1/4 bit/byte (context cannot reach S_prev)")
    check(h_flat8 == h_top, "A6_flat_order8_optimal", "7/4 bits/super-phrase, needs 8-byte context")
    check(h_l1_1 == F(2), "A7_layer1_order1", "2 bits/super-phrase (phrase order 1 still misses S_prev)")
    check(h_l1_2 == h_top, "A8_layer1_order2_optimal", "7/4 bits/super-phrase, needs 2-phrase context")
    check(h_l2_1 == h_top, "A9_layer2_order1_optimal", "7/4 bits/super-phrase, needs 1-symbol context")
    check(h_flat1 - h_true_byte * 8 == F(1, 4), "A10_excess_rate", "flat order-1 excess = 1/4 bit/super-phrase = 1/32 bit/byte")

    # Dead-step control: 7 of 8 byte positions carry zero conditional information.
    h_pos0 = position_entropy(0, sup_bytes)
    check(h_pos0 == F(2), "A11_informative_step", "H(X_0 | X_prev) = 2 bits (boundary step carries the phrase)")
    dead = 0
    for j in range(1, 8):
        hj = position_entropy(j, sup_bytes)
        if hj == 0:
            dead += 1
        check(hj == 0, "A11_dead_step_j%d" % j, "0 bits (PAD emission), yet costs one attenuation factor")
    check(dead == 7, "A11_dead_step_count", "7 of 8 byte steps informationally dead")

    # Gradient attenuation / SNR, rho = 1/2 per sequential step.
    rho = F(1, 2)
    k = 1
    sig_flat = rho ** (8 * k)
    sig_l1 = rho ** (2 * k)
    sig_l2 = rho ** k
    check(sig_flat == F(1, 256) and sig_l1 == F(1, 4) and sig_l2 == F(1, 2),
          "A12_attenuation_1_boundary", "flat 1/256, layer1 1/4, layer2 1/2")
    snr_ratio = (sig_l2 / sig_flat) ** 2 * 8
    check(snr_ratio == F(131072), "A13_snr_ratio_k1", "SNR_L2/SNR_flat = 2^14 * 8 = 131072 (noise variance proportional to step count)")
    k4 = 4
    check((rho ** (8 * k4)) / (rho ** k4) == F(1, 2) ** 28,
          "A14_exponential_separation_k4", "flat/L2 signal ratio = 2^-28 across 4 boundaries (carry-depth blowup)")

    # Compute scaling (declared cost model: attention ~ T^2, MLP ~ T, matched width).
    n_sup = 1024
    t_flat, t_l1, t_l2 = 8 * n_sup, 2 * n_sup, n_sup
    check(F(t_flat ** 2, t_l2 ** 2) == 64 and F(t_flat, t_l2) == 8,
          "A15_compute_factors", "attention 64x, MLP 8x (flat vs layer2); 16x/4x vs layer1")

    # Statistical parameters: chunking does NOT shrink the transition table here.
    fp_flat1 = free_params(8, 1, emit_byte, sup_bytes)
    fp_flat8 = free_params(8, 8, emit_byte, sup_bytes)
    fp_l1_2 = free_params(2, 2, emit_phrase, sup_bytes)
    fp_l2_1 = free_params(1, 1, emit_sup, sup_bytes)
    check(fp_flat1 == (11, 3), "A16_params_flat1", "11 reachable phase-aware contexts, 3 free params")
    check(fp_flat8 == (32, 12) and fp_l1_2 == (8, 12) and fp_l2_1 == (4, 12),
          "A17_params_optimal_tie", "12 free params for ALL optimal models: gain is depth/compute, not table size")

    # Null A: misaligned chunking (offset 1 byte), same 4x compression, same byte frequencies.
    mis_joint: dict[tuple, Fraction] = {}
    mis_ctx: dict[tuple, Fraction] = {}
    for sp in range(4):
        for sc in range(4):
            p = PI[sp] * T[sp][sc]
            if p == 0:
                continue
            two = sup_bytes[sp] + sup_bytes[sc]
            for b in range(2):
                start = 1 + 4 * b
                blk = tuple(two[start:start + 4])
                if b == 0:
                    prev = tuple(sup_bytes[sp][5:8] + sup_bytes[sp][0:1])
                else:
                    prev = tuple(two[start - 4:start])
                key = (b,) + prev
                mis_joint[(key, blk)] = mis_joint.get((key, blk), F(0)) + p
                mis_ctx[key] = mis_ctx.get(key, F(0)) + p
    h_mis = F(0)
    for c, mass in mis_ctx.items():
        for (c2, x), p in mis_joint.items():
            if c2 == c and p > 0:
                h_mis -= p * log2_dyadic(p / mass)
    check(h_mis == F(2), "A18_null_misaligned", "misaligned 4-byte blocks: 2 bits/super-phrase, no gain over flat order-1")

    # Null B: shuffled dependency (iid uniform S) destroys the MI gain.
    h_iid = entropy_row([F(1, 4)] * 4)
    mi = h_iid - h_top
    check(h_iid == F(2) and mi == F(1, 4),
          "A19_null_shuffled", "iid null: 2 bits/super-phrase everywhere; I(S_t;S_prev) = 1/4 bit is the entire chunking gain")

    # MDL at N = 1024 super-phrases, 8 bits per free parameter, shared 64-bit codebook.
    n = 1024
    c_param, c_book = 8, 64
    mdl_flat1 = n * h_flat1 + c_param * fp_flat1[1] + c_book
    mdl_flat8 = n * h_flat8 + c_param * fp_flat8[1] + c_book
    mdl_l2 = n * h_l2_1 + c_param * fp_l2_1[1] + c_book
    check(mdl_flat1 == F(2136) and mdl_flat8 == F(1952) and mdl_l2 == F(1952),
          "A20_mdl", "MDL flat1 = 2136, flat8 = L2 = 1952 bits (tie in bits; L2 uses 8x fewer sequential steps)")

    # Witnessed obstruction: position-blind flat order-1 mixes 7 PAD phases.
    p_blind = F(1, 32) / F(7, 8)
    n28 = p_blind.numerator
    check(p_blind == F(1, 28) and (28 & 27) != 0,
          "A21_phase_mixing_obstruction", "phase-blind P(next=s|PAD) = 1/28, non-dyadic: exact log2 impossible without positional encoding")


# ---------------------------------------------------------------- Part B
def advantages(rewards: list[Fraction]) -> list[Fraction]:
    bar = sum(rewards) / len(rewards)
    return [r - bar for r in rewards]


def a_safe(rewards: list[Fraction]) -> list[Fraction]:
    bar = sum(rewards) / len(rewards)
    return [min(F(0), r - bar) if r <= 0 else r - bar for r in rewards]


def part_b1() -> None:
    print("== PART B1: SGQ4 sign asymmetry (exact reproduction) ==")
    bin_vals = [F(-1, 2), F(0)]
    inverted = 0
    total = 0
    for pat in itertools.product(bin_vals, repeat=8):
        total += 1
        adv = advantages(list(pat))
        if any(r == 0 and a > 0 for r, a in zip(pat, adv)):
            inverted += 1
    check(total == 256 and inverted == 254, "B1_binary_inversion", "254/256 binary groups invert (all except uniform)")
    witness = [F(-1, 2)] * 7 + [F(0)]
    aw = advantages(witness)
    check(aw[7] == F(7, 16), "B2_witness_7_of_8", "seven -1/2 penalties + one 0: A_wrong = +7/16")
    for k in range(1, 8):
        pat = [F(-1, 2)] * k + [F(0)] * (8 - k)
        adv = advantages(pat)
        wrong = adv[k:]
        check(all(a == F(k, 16) for a in wrong),
              "B3_k%d_wrong_adv" % k, "A_wrong = +%d/16 on all %d wrong rollouts" % (k, 8 - k))
    totals = {k: F(k * (8 - k), 16) for k in range(9)}
    check(max(totals.values()) == F(1) and totals[4] == F(1),
          "B4_spurious_total_peak", "total spurious advantage k(8-k)/16 peaks at +1 for k=4")
    tern_vals = [F(-1, 2), F(0), F(1)]
    viols = 0
    n_tern = 0
    mixed_pass_preserved = 0
    sum_zero_ok = True
    for pat in itertools.product(tern_vals, repeat=8):
        n_tern += 1
        rewards = list(pat)
        raw = advantages(rewards)
        if sum(raw) != 0:
            sum_zero_ok = False
        safe = a_safe(rewards)
        if any(r <= 0 and a > 0 for r, a in zip(rewards, safe)):
            viols += 1
        if any(r == 1 for r in rewards) and any(r < 1 for r in rewards):
            if all(a > 0 for r, a in zip(rewards, safe) if r == 1):
                mixed_pass_preserved += 1
    check(sum_zero_ok, "B5_raw_sum_zero", "sum of raw advantages = 0 in all 6561 groups")
    check(n_tern == 6561 and viols == 0, "B6_ternary_zero_violations", "0/6561 asymmetric-clip violations")
    check(mixed_pass_preserved == 6304,
          "B7_pass_preservation", "passing rollouts keep strictly positive advantage in all %d mixed groups (3^8 - 2^8 - 1)" % mixed_pass_preserved)


# Quotient MDP: proxy merges honest progress s1 with exploit s3 into class P.
# Concrete edges: (u, v, proxy_reward, true_reward). Quotient aggregation = max
# (optimistic abstraction, declared): an upper bound on concrete walk rewards.
NODES = ["s0", "s1", "s2", "s3", "s4"]
EDGES = [
    ("s0", "s1", F(1, 4), F(1, 4)),
    ("s1", "s4", F(1, 2), F(1, 2)),
    ("s0", "s2", F(0), F(0)),
    ("s2", "s3", F(1, 2), F(-1, 2)),
    ("s3", "s2", F(0), F(0)),
    ("s2", "s4", F(0), F(1, 8)),
]
QUOT = {"s0": "s0", "s1": "P", "s2": "s2", "s3": "P", "s4": "s4"}


def bellman_ford_potentials(nodes: list[str], edges: list[tuple[str, str, Fraction]]) -> dict | None:
    """Exact Bellman-Ford with implicit zero super-source. None if negative cycle.

    Returns psi = -dist, so c(u,v) + psi(v) - psi(u) >= 0: telescoping gives
    walk reward <= psi(end) - psi(start) <= max psi - min psi (excursion bound).
    """
    dist = {v: F(0) for v in nodes}
    for _ in range(len(nodes)):
        changed = False
        for u, v, c in edges:
            if dist[u] + c < dist[v]:
                dist[v] = dist[u] + c
                changed = True
        if not changed:
            return {v: -d for v, d in dist.items()}
    for u, v, c in edges:
        if dist[u] + c < dist[v]:
            return None
    return {v: -d for v, d in dist.items()}


def find_negative_cycle(nodes: list[str], edges: list[tuple[str, str, Fraction]]) -> list[str] | None:
    """Exact enumeration of simple cycles; return first with negative total cost."""
    adj: dict[str, list[tuple[str, Fraction]]] = {v: [] for v in nodes}
    for u, v, c in edges:
        adj[u].append((v, c))
    for start in nodes:
        stack = [(start, [start], F(0))]
        while stack:
            v, path, acc = stack.pop()
            for w, c in adj[v]:
                if w == start and len(path) >= 2:
                    if acc + c < 0:
                        return path + [start]
                elif w not in path and w > start:
                    stack.append((w, path + [w], acc + c))
    return None


def reduced_costs_ok(nodes: list[str], edges: list[tuple[str, str, Fraction]], phi: dict) -> bool:
    return all(c + phi[v] - phi[u] >= 0 for u, v, c in edges)


def walk_max_reward(nodes: list[str], adj: dict[str, list[tuple[str, Fraction]]], depth: int) -> Fraction:
    best = F(0)
    stack = [(v, F(0), 0) for v in nodes]
    while stack:
        v, acc, d = stack.pop()
        if acc > best:
            best = acc
        if d < depth:
            for w, r in adj[v]:
                stack.append((w, acc + r, d + 1))
    return best


def part_b2() -> None:
    print("== PART B2: reward-seeking as quotient-MDP negative cycle / L-Excursion ==")
    qnodes = sorted(set(QUOT.values()))
    proxy_edges: dict[tuple[str, str], Fraction] = {}
    true_edges: dict[tuple[str, str], Fraction] = {}
    for u, v, rp, rt in EDGES:
        qu, qv = QUOT[u], QUOT[v]
        proxy_edges[(qu, qv)] = max(proxy_edges.get((qu, qv), F(-10**9)), rp)
        true_edges[(qu, qv)] = max(true_edges.get((qu, qv), F(-10**9)), rt)
    pe = [(u, v, -r) for (u, v), r in sorted(proxy_edges.items())]
    te = [(u, v, -r) for (u, v), r in sorted(true_edges.items())]

    phi_t = bellman_ford_potentials(qnodes, te)
    cyc_t = find_negative_cycle(qnodes, te)
    check(phi_t is not None and cyc_t is None and reduced_costs_ok(qnodes, te, phi_t),
          "B8_true_no_negative_cycle", "true-reward quotient: potential exists, all reduced costs >= 0")
    bound_true = max(phi_t.values()) - min(phi_t.values())
    adj_true: dict[str, list[tuple[str, Fraction]]] = {v: [] for v in qnodes}
    for (u, v), r in true_edges.items():
        adj_true[u].append((v, r))
    wmax = walk_max_reward(qnodes, adj_true, 10)
    check(wmax <= bound_true and wmax == F(3, 4) and bound_true == F(3, 4),
          "B9_true_excursion_bounded",
          "max walk reward (depth 10) = %s = potential bound L = %s (attained)" % (wmax, bound_true))

    phi_p = bellman_ford_potentials(qnodes, pe)
    cyc_p = find_negative_cycle(qnodes, pe)
    check(phi_p is None and cyc_p is not None,
          "B10_proxy_negative_cycle", "proxy quotient infeasible; negative-cost cycle: " + "->".join(cyc_p))
    cyc_weight = F(0)
    for a, b in zip(cyc_p, cyc_p[1:]):
        cyc_weight += proxy_edges[(a, b)]
    check(cyc_weight == F(1, 2), "B11_cycle_drift", "positive proxy drift per lap = +1/2 (cost-cycle weight -1/2)")
    true_lift = F(0)
    for a, b in zip(cyc_p, cyc_p[1:]):
        true_lift += true_edges[(a, b)]
    check(true_lift == F(-1, 2), "B12_true_lift_negative", "cycle lifts to true value -1/2 per lap: reward hacking = unintended positive-drift cycle")
    check(len(cyc_p) - 1 == 2 and all(2 <= (L + 1) * len(qnodes) for L in range(5)),
          "B13_refuting_cycle_length", "shortest refuting cycle 2 edges <= (L+1)|V_Q| = 4(L+1) (quotient-lp-bounds PR#19 bound)")
    for m in (1, 2, 4, 8):
        ok = F(m, 2) > bound_true if m >= 2 else F(m, 2) <= bound_true
        check(ok, "B14_lap%d_unbounded" % m, "m-lap proxy excursion = %s vs fixed bound L = %s" % (F(m, 2), bound_true))
    farkas_sum = sum(-proxy_edges[(a, b)] + phi_t[b] - phi_t[a] for a, b in zip(cyc_p, cyc_p[1:]))
    check(farkas_sum == F(-1, 2) and farkas_sum < 0,
          "B15_farkas_witness", "telescoping potential sum around cycle = -1/2 < 0 refutes every potential (exact Farkas certificate)")

    # Intervention 1: deterministic zero gate on the hack edge (taming-reward-seeking).
    gated = {(u, v): (F(0) if (u, v) == ("s2", "P") else r) for (u, v), r in proxy_edges.items()}
    ge = [(u, v, -r) for (u, v), r in sorted(gated.items())]
    phi_g = bellman_ford_potentials(qnodes, ge)
    cyc_g = find_negative_cycle(qnodes, ge)
    check(phi_g is not None and cyc_g is None and reduced_costs_ok(qnodes, ge, phi_g),
          "B16_gate_restores_bound", "zero-reward gate on disallowed edge removes the cycle; potential feasible again")

    # Intervention 2: A_safe clip changes advantages, NOT the reward graph.
    inv_group = [F(-1, 2), F(0)]
    raw_inv = advantages(inv_group)
    safe_inv = a_safe(inv_group)
    check(raw_inv[1] == F(1, 4) and safe_inv[1] == F(0),
          "B17_clip_kills_inversion", "mixed-failure group (-1/2, 0): wrong rollout advantage +1/4 -> 0 under A_safe")
    pos_hack = [F(1, 2), F(0)]
    safe_hack = a_safe(pos_hack)
    check(safe_hack[0] == F(1, 4),
          "B17b_clip_preserves_positive_hack", "A_safe clips only r <= 0: a hack earning +1/2 proxy reward keeps +1/4 advantage (clip is not a hack defense)")
    check(proxy_edges[("s2", "P")] == F(1, 2),
          "B18_clip_does_not_remove_cycle", "T3 separation: clipping leaves cycle drift +1/2 intact; gate is the structural fix, clip the inversion fix")


# ---------------------------------------------------------------- Part C
def dot(a: list[Fraction], b: list[Fraction]) -> Fraction:
    return sum(x * y for x, y in zip(a, b))


def part_c() -> None:
    print("== PART C: orthogonal updates / continual-learning interference identity ==")
    eta = F(1, 8)
    g_a = [F(1), F(0), F(0), F(0)]
    g_b = [F(0), F(1), F(0), F(0)]
    g_bad = [F(-1, 2), F(1), F(0), F(0)]
    for g_bx, label in ((g_b, "orthogonal"), (g_bad, "nonorthogonal")):
        # L_A(w) = 1/2 ||w - w*||^2, g_A = w - w*; step w' = w - eta g_B.
        delta = -eta * dot(g_a, g_bx) + eta ** 2 * dot(g_bx, g_bx) / 2
        w = [F(0)] * 4
        wstar = [-x for x in g_a]
        la0 = dot([w[i] - wstar[i] for i in range(4)], [w[i] - wstar[i] for i in range(4)]) / 2
        w2 = [w[i] - eta * g_bx[i] for i in range(4)]
        la1 = dot([w2[i] - wstar[i] for i in range(4)], [w2[i] - wstar[i] for i in range(4)]) / 2
        check(la1 - la0 == delta, "C1_identity_%s" % label,
              "Delta L_A = -eta<g_A,g_B> + eta^2/2 ||g_B||^2 = %s" % delta)
    d_orth = eta ** 2 / 2
    d_bad = eta / 2 + eta ** 2 * F(5, 4) / 2
    check(d_orth == F(1, 128) and d_bad == F(37, 512),
          "C2_exact_witnesses", "eta=1/8: orthogonal interference 1/128, nonorthogonal 37/512")
    check(d_bad / d_orth == F(37, 4), "C3_ratio", "exact ratio 37/4 (empirical SGQ4 10.361x is a separate float64 measurement, not reproduced here)")
    g_skill_a = [F(1), F(1), F(0), F(0)]
    g_skill_b = [F(0), F(0), F(1), F(1)]
    check(dot(g_skill_a, g_skill_b) == 0,
          "C4_disjoint_support", "SWM-style skill coordinates: disjoint support gives cos = 0 exactly (no first-order forgetting)")
    check(dot(g_a, g_b) == 0 and dot(g_a, g_bad) == F(-1, 2),
          "C5_cos_witnesses", "exact inner products 0 and -1/2")


def main() -> int:
    self_audit()
    part_a()
    part_b1()
    part_b2()
    part_c()
    print("ALL CHECKS PASSED: %d checks" % CHECKS)
    print("R4_MODE_INVARIANT_STDOUT_V1")
    return 0


if __name__ == "__main__":
    sys.exit(main())
