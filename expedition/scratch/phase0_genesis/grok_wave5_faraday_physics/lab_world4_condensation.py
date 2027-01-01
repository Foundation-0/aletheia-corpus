#!/usr/bin/env python3
"""World 4 — piecewise-linear scale condensation and finite-time thresholds.

Exact integer dynamics.

Map SHELL (dyadic shells, length L, nonnegative ints):
  Mass is NOT conserved. Inverse-cascade pump:
    v[0]   = s[0] + s[1] // 2
    v[k]   = (s[k] - s[k] // 2) + (s[k+1] // 2)   for 0<k<L-1
    v[L-1] = s[L-1] - s[L-1] // 2
  Extinction / condensation time: steps until all mass sits in shell 0
  (tail shells zero). Record tau and the locked mass.

Map KINK on Z^2:
  (a, b) -> (b, abs(2*a - b))
  Search short cycles and an exact invariant separating periodic seeds
  from unbounded orbits. Training box a,b in 0..40.

Map RING condensation on Z/nZ (n odd), nonnegative:
  stress move, one synchronous step:
    delta_i = max(u_i - u_{2i}, 0) // 2
  applied simultaneously from a frozen copy:
    v_i = u_i - delta_i + delta_{sigma^{-1}(i)}
  where sigma(i)=2i, so influx comes from the unique parent p with 2p=i,
  parent = i * inv2.
  Fixed points, time-to-equilibrium, and the exact equilibrium profile.
"""

from __future__ import annotations

import json
import math
from collections import Counter, defaultdict


def step_shell(s: list[int]) -> list[int]:
    L = len(s)
    v = [0] * L
    if L == 1:
        return s[:]
    v[0] = s[0] + s[1] // 2
    for k in range(1, L - 1):
        v[k] = (s[k] - s[k] // 2) + (s[k + 1] // 2)
    v[L - 1] = s[L - 1] - s[L - 1] // 2
    return v


def shell_tau(s: list[int], cap: int = 64) -> dict:
    u = s[:]
    mass = sum(u)
    for t in range(cap):
        if all(x == 0 for x in u[1:]):
            return {"tau": t, "locked": u[0], "mass0": mass, "condensed": u[0] == mass or True, "u": u}
        u = step_shell(u)
    return {"tau": None, "locked": None, "mass0": mass, "final": u}


def probe_shell(max_L: int, max_h: int) -> dict:
    """All seeds with entries in 0..max_h-1, length L=2..max_L. Training: small."""
    result = {}
    for L in range(2, max_L + 1):
        if max_h ** L > 20000:
            continue
        taus = Counter()
        # invariant checks: locked mass vs original, tau vs bit length
        anomalies = []
        total = max_h ** L
        max_tau = 0
        fail = 0
        # record tau against floor(log2(max_entry)) and against max valuation
        pairs = Counter()
        for k in range(total):
            s = []
            x = k
            for _ in range(L):
                s.append(x % max_h)
                x //= max_h
            info = shell_tau(s)
            if info["tau"] is None:
                fail += 1
                continue
            taus[info["tau"]] += 1
            if info["tau"] > max_tau:
                max_tau = info["tau"]
            # mass leak?
            if info["locked"] != sum(s):
                anomalies.append({"seed": s, "locked": info["locked"], "sum": sum(s), "tau": info["tau"]})
            bit = 0
            m = max(s) if s else 0
            while m > 0:
                m //= 2
                bit += 1
            pairs[(info["tau"], bit, sum(s) - info["locked"])] += 1
        result[f"L={L}|H={max_h}"] = {
            "states": total,
            "tau_hist": dict(sorted(taus.items())),
            "max_tau": max_tau,
            "fail_uncondensed": fail,
            "n_mass_mismatch": len(anomalies),
            "mismatch_examples": anomalies[:8],
        }
        print(
            f"SHELL L={L} H={max_h} tau_hist={dict(sorted(taus.items()))} "
            f"mismatch={len(anomalies)} fail={fail} maxtau={max_tau}",
            flush=True,
        )
    return result


def step_kink(a: int, b: int) -> tuple[int, int]:
    return b, abs(2 * a - b)


def probe_kink(box: int, period_cap: int = 24, grow: int = 10_000) -> dict:
    """Classify seeds in 0..box. Look for cycles and a separating invariant."""
    cycles = {}
    unbounded = 0
    periodic_seeds = []
    # invariant candidates evaluated on periodic vs unbounded
    inv_counter = {"periodic": Counter(), "unbounded": Counter()}

    def invariants(a: int, b: int) -> dict:
        return {
            "a_mod_2": a % 2,
            "b_mod_2": b % 2,
            "sum_mod_2": (a + b) % 2,
            "sum_mod_3": (a + b) % 3,
            "diff_mod_3": (a - b) % 3,
            "a_mod_3": a % 3,
            "b_mod_3": b % 3,
            "gcd_mod_3?": math.gcd(a, b) % 3,
            "same_parity": int(a % 2 == b % 2),
            "mod4_pair": (a % 4, b % 4),
            "val2_diff": _v2(a - b) if a != b else "inf",
            "sum_mod_4": (a + b) % 4,
        }

    seen_global = set()
    cycle_reps = []
    for a0 in range(box + 1):
        for b0 in range(box + 1):
            a, b = a0, b0
            seen = {}
            fate = None
            for t in range(period_cap):
                if (a, b) in seen:
                    per = t - seen[(a, b)]
                    fate = ("cycle", per)
                    break
                if max(a, b) > grow:
                    fate = ("unbounded", None)
                    break
                seen[(a, b)] = t
                a, b = step_kink(a, b)
            if fate is None:
                # continue a bit
                for t in range(period_cap, period_cap * 3):
                    if (a, b) in seen:
                        fate = ("cycle", t - seen[(a, b)])
                        break
                    if max(a, b) > grow:
                        fate = ("unbounded", None)
                        break
                    seen[(a, b)] = t
                    a, b = step_kink(a, b)
            if fate is None:
                fate = ("unresolved", None)
            kind = fate[0]
            if kind == "cycle":
                periodic_seeds.append((a0, b0, fate[1]))
                inv_counter["periodic"]["count"] += 1
                cycle_reps.append((a0, b0, fate[1]))
            elif kind == "unbounded":
                unbounded += 1
                inv_counter["unbounded"]["count"] += 1
            else:
                inv_counter.setdefault("unresolved", Counter())["count"] += 1

    # Find which small modular invariants are CONSTANT on all periodic seeds
    # and not on all seeds.
    periodic_only = []
    if periodic_seeds:
        mods = [2, 3, 4, 5, 8]
        for m in mods:
            for ra in range(m):
                for rb in range(m):
                    if all(a % m == ra and b % m == rb for a, b, _ in periodic_seeds):
                        periodic_only.append({"mod": m, "a": ra, "b": rb, "note": "all periodic seeds share residue"})
        # gcd pattern
        gcds = Counter(math.gcd(a, b) for a, b, _ in periodic_seeds)
        pers = Counter(p for _, _, p in periodic_seeds)
    else:
        gcds = {}
        pers = {}

    # Reduce periodic seeds by orbit to unique cycles (canonical min point on cycle, in Z>=0)
    uniq = set()
    for a0, b0, per in periodic_seeds:
        a, b = a0, b0
        pts = []
        for _ in range(per):
            pts.append((a, b))
            a, b = step_kink(a, b)
        uniq.add((tuple(sorted(pts)), per))

    summary = {
        "box": box,
        "n_seeds": (box + 1) ** 2,
        "n_periodic_seeds": len(periodic_seeds),
        "n_unbounded": unbounded,
        "period_hist_seeds": dict(pers),
        "n_distinct_cycles": len(uniq),
        "cycles": [
            {"period": per, "points": [list(p) for p in pts]}
            for pts, per in sorted(uniq, key=lambda z: (z[1], z[0]))
        ][:30],
        "gcd_hist_periodic_seeds": dict(gcds) if isinstance(gcds, Counter) else gcds,
    }
    print(
        f"KINK box={box} periodic_seeds={len(periodic_seeds)} unbounded={unbounded} "
        f"distinct_cycles={len(uniq)} period_hist={dict(pers)}",
        flush=True,
    )
    for pts, per in sorted(uniq, key=lambda z: (z[1], z[0]))[:20]:
        print(f"  cycle P={per} pts={pts}", flush=True)
    return summary


def _v2(x: int) -> int:
    x = abs(x)
    if x == 0:
        return 99
    v = 0
    while x % 2 == 0:
        x //= 2
        v += 1
    return v


def inv2(n: int) -> int:
    # n odd
    return pow(2, -1, n)


def step_ring(u: list[int]) -> list[int]:
    n = len(u)
    delta = [0] * n
    for i in range(n):
        d = u[i] - u[(2 * i) % n]
        if d > 0:
            delta[i] = d // 2
    v = u[:]
    inv = inv2(n)
    for i in range(n):
        v[i] -= delta[i]
        parent = (i * inv) % n  # 2*parent = i, influx from parent
        v[i] += delta[parent]
    return v


def ring_equilibrium(u: list[int], cap: int = 10000) -> dict:
    seen = {}
    cur = u[:]
    for t in range(cap):
        key = tuple(cur)
        if key in seen:
            return {"tau_to_cycle": seen[key] and (t - seen[key]), "hit": t, "start_repeat": seen[key], "state": cur, "period": t - seen[key]}
        seen[key] = t
        nxt = step_ring(cur)
        if nxt == cur:
            return {"tau": t, "state": cur, "period": 1, "sum": sum(cur)}
        cur = nxt
    return {"tau": None, "state": cur}


def probe_ring(ns: list[int], H: int) -> dict:
    result = {}
    for n in ns:
        if H ** n > 15000:
            continue
        eq_kinds = Counter()
        tau_hist = Counter()
        sum_ok = 0
        total = H ** n
        examples = []
        for k in range(total):
            u = []
            x = k
            for _ in range(n):
                u.append(x % H)
                x //= H
            info = ring_equilibrium(u, cap=5000)
            tau = info.get("tau")
            if tau is None:
                tau_hist["cycle_or_long"] += 1
                eq_kinds[("nonfixed", info.get("period"))] += 1
            else:
                tau_hist[tau] += 1
                st = tuple(info["state"])
                # describe equilibrium relative to doubling cycles
                eq_kinds[st] += 1
                if sum(st) == sum(u):
                    sum_ok += 1
                if len(examples) < 6 and tau > 0:
                    examples.append({"seed": u, "tau": tau, "eq": list(st)})
        # compress eq kinds: are equilibria constant on doubling cycles?
        cyc = []
        seen = [False] * n
        cycles = []
        for i in range(n):
            if seen[i]:
                continue
            c = []
            j = i
            while not seen[j]:
                seen[j] = True
                c.append(j)
                j = (2 * j) % n
            cycles.append(c)
        constant_on_cycles = 0
        checked = 0
        for st, cnt in list(eq_kinds.items()):
            if not isinstance(st, tuple):
                continue
            checked += cnt
            ok = True
            for c in cycles:
                vals = [st[i] for i in c]
                if any(v != vals[0] for v in vals):
                    ok = False
                    break
            if ok:
                constant_on_cycles += cnt
        result[f"n={n}|H={H}"] = {
            "states": total,
            "tau_hist": {str(k): v for k, v in tau_hist.items()},
            "sum_preserved_fixed": sum_ok,
            "fixed_that_are_constant_on_cycles": constant_on_cycles,
            "fixed_checked": checked,
            "n_distinct_fixed": sum(1 for st in eq_kinds if isinstance(st, tuple)),
            "examples": examples,
            "cycle_lengths": sorted(len(c) for c in cycles),
        }
        print(
            f"RING n={n} H={H} tau={ {str(k):v for k,v in tau_hist.items()} } "
            f"const_on_cyc={constant_on_cycles}/{checked} distinct_fixed={result[f'n={n}|H={H}']['n_distinct_fixed']}",
            flush=True,
        )
    return result


def main() -> None:
    shell = probe_shell(max_L=6, max_h=4)
    # deeper height at small L
    shell2 = probe_shell(max_L=3, max_h=8)
    kink = probe_kink(box=30)
    ring = probe_ring([3, 5, 7, 9], 3)
    report = {"shell": {**shell, **shell2}, "kink": kink, "ring": ring}
    with open("lab_world4_report.json", "w") as f:
        json.dump(report, f)
    print("Wrote lab_world4_report.json")


if __name__ == "__main__":
    main()
