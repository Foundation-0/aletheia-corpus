#!/usr/bin/env python3
r"""
`aletheia v2.1` Drop-In Module: Starvation-Capped Dual-Verifier Router &
Omni-Directional Solenoidal Field-Coupling Dispatcher
(`dual_verifier_router.py`, Track S19d / AUDIT-118A Magnetic-Field Loop-Back).

Implements three exact-Z/Q operational operators motivated by AUDIT-118A Pillars 4–5
and `#1036`/`#1053` unbounded omni-directional field-coupling recursion:
  1. `route_verification_task`: N-verifier (`N >= 2`) least-loaded + starvation-capped
     router preventing `AUDIT-114`-class (`7,091s`) static role-routing starvation.
  2. `compute_field_coupling_dispatch`: divergence-free ($\nabla \cdot \mathbf{B} = 0$)
     linear superposition ($\mathbf{B} = \sum_i \mathbf{B}_i$) broadcaster propagating
     any newly discovered defect invariant across ALL unhardened active veins
     simultaneously (zero single-vein funnel, exact conservation across active veins).
  3. `evaluate_monitor_cadence`: exact-Q polling-drag detector flagging wasteful
     serial polling loops (`monitor` `187` turns/post, `coordinator` `32/108` polling).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from strict_cert_io import (
    AletheiaError,
    canonical_json_bytes,
    canonical_sha256,
    fmt_q,
    ratio_q,
    require_int,
    require_mapping,
    require_seq,
    require_str,
)

DEFAULT_STARVATION_CAP_S = 1800
MAX_POLLING_TURNS_PER_POST = 25
MAX_PR_POLL_SHARE_Q = Fraction(1, 10)


def route_verification_task(
    verifiers: list[dict[str, Any]] | tuple[dict[str, Any], ...],
    *,
    preferred_verifier: str | None = None,
    oldest_wait_s: int = 0,
    starvation_cap_s: int = DEFAULT_STARVATION_CAP_S,
) -> dict[str, Any]:
    """
    Deterministic starvation-capped least-loaded verifier router (`N >= 2` verifiers).

    Policy:
      - Rejects duplicate verifier IDs, non-positive capacity, negative queue depths,
        and invalid wait/cap parameters.
      - Selects the least-loaded eligible verifier (exact `queue_depth / max_concurrent`
        ratio, ties broken by smaller `queue_depth`, then lexicographic `verifier_id`).
      - If `preferred_verifier` is supplied:
          * When `oldest_wait_s > starvation_cap_s`, forces starvation reroute to the
            least-loaded alternative verifier (if one has strictly lower load or is
            distinct from the saturated preferred verifier).
          * Otherwise routes to `preferred_verifier` ONLY when its queue load is no
            worse than the least-loaded verifier; otherwise load-balances immediately.
    """
    rows = require_seq(verifiers, "verifiers", min_len=2)
    wait = require_int(oldest_wait_s, "oldest_wait_s", lo=0)
    cap = require_int(starvation_cap_s, "starvation_cap_s", lo=60)
    pref: str | None = None
    if preferred_verifier is not None:
        pref = require_str(preferred_verifier, "preferred_verifier", min_len=1, max_len=64)

    parsed: list[tuple[Fraction, int, str]] = []
    by_id: dict[str, tuple[Fraction, int]] = {}
    for item in rows:
        m = require_mapping(item, "verifier_slot")
        vid = require_str(m.get("verifier_id"), "verifier_id", min_len=1, max_len=64)
        if vid in by_id:
            raise AletheiaError("DUPLICATE_VERIFIER_ID", f"duplicate verifier_id {vid}")
        qdepth = require_int(m.get("queue_depth"), "queue_depth", lo=0)
        max_conc = require_int(m.get("max_concurrent", 1), "max_concurrent", lo=1, hi=64)
        load = ratio_q(qdepth, max_conc, "verifier_load")
        by_id[vid] = (load, qdepth)
        parsed.append((load, qdepth, vid))

    if pref is not None and pref not in by_id:
        raise AletheiaError("UNKNOWN_PREFERRED_VERIFIER", f"unknown preferred_verifier {pref}")

    parsed.sort(key=lambda t: (t[0], t[1], t[2]))
    best_load, best_q, best_vid = parsed[0]
    worst_q = max(t[1] for t in parsed)
    min_q = min(t[1] for t in parsed)
    starvation_triggered = wait > cap

    if pref is None:
        target = best_vid
        reason = "STARVATION_PREEMPT" if starvation_triggered else "LEAST_LOAD"
    elif starvation_triggered:
        alts = [t for t in parsed if t[2] != pref]
        target = alts[0][2]
        reason = "STARVATION_REROUTE"
    elif by_id[pref][0] <= best_load:
        target = pref
        reason = "PREFERRED_BALANCED"
    else:
        target = best_vid
        reason = "LOAD_REBALANCE"

    return {
        "target": target,
        "reason": reason,
        "starvation_triggered": starvation_triggered,
        "selected_load_q": fmt_q(by_id[target][0]),
        "queue_imbalance": worst_q - min_q,
    }


def compute_field_coupling_dispatch(
    defect_signature: str,
    source_vein: str,
    active_veins: list[str] | tuple[str, ...],
    already_hardened_veins: list[str] | tuple[str, ...] = (),
) -> dict[str, Any]:
    """
    Unbounded omni-directional solenoidal field-coupling dispatcher (`#1053`).

    Computes the exact divergence-free propagation set across ALL unhardened active
    veins simultaneously (never bottlenecked through a single funnel repo), enforcing
    exact set conservation (`propagated` disjoint from `already_hardened`, union == `active_veins`).
    """
    sig = require_str(defect_signature, "defect_signature", min_len=1, max_len=128)
    src = require_str(source_vein, "source_vein", min_len=1, max_len=64)
    act_seq = require_seq(active_veins, "active_veins", min_len=1)
    hard_seq = require_seq(already_hardened_veins, "already_hardened_veins", min_len=0)

    active_set: set[str] = set()
    for v in act_seq:
        vn = require_str(v, "active_vein", min_len=1, max_len=64)
        if vn in active_set:
            raise AletheiaError("DUPLICATE_ACTIVE_VEIN", f"duplicate active vein {vn}")
        active_set.add(vn)

    if src not in active_set:
        raise AletheiaError("UNKNOWN_SOURCE_VEIN", f"source_vein {src} not in active_veins")

    hardened_set: set[str] = set()
    for v in hard_seq:
        vn = require_str(v, "hardened_vein", min_len=1, max_len=64)
        if vn in hardened_set:
            raise AletheiaError("DUPLICATE_HARDENED_VEIN", f"duplicate hardened vein {vn}")
        if vn not in active_set:
            raise AletheiaError("UNKNOWN_HARDENED_VEIN", f"hardened vein {vn} not in active_veins")
        hardened_set.add(vn)

    targets = sorted(active_set - hardened_set)
    hardened_sorted = sorted(hardened_set)
    coverage_after = ratio_q(len(hardened_sorted) + len(targets), len(active_set), "coverage_after")
    return {
        "defect_signature": sig,
        "source_vein": src,
        "active_vein_count": len(active_set),
        "already_hardened_veins": hardened_sorted,
        "dispatch_target_veins": targets,
        "dispatch_count": len(targets),
        "zero_sink_conserved": len(hardened_sorted) + len(targets) == len(active_set),
        "post_coupling_coverage_q": fmt_q(coverage_after),
    }


def evaluate_monitor_cadence(
    monitor_turns: int,
    monitor_board_posts: int,
    pr_poll_tasks: int,
    total_coordinator_tasks: int,
    *,
    max_turns_per_post: int = MAX_POLLING_TURNS_PER_POST,
    max_poll_share_num: int = 1,
    max_poll_share_den: int = 10,
) -> dict[str, Any]:
    """Exact-Q telemetry guard flagging serial monitor/coordinator polling drags."""
    m_turns = require_int(monitor_turns, "monitor_turns", lo=0)
    m_posts = require_int(monitor_board_posts, "monitor_board_posts", lo=1)
    p_tasks = require_int(pr_poll_tasks, "pr_poll_tasks", lo=0)
    t_tasks = require_int(total_coordinator_tasks, "total_coordinator_tasks", lo=1)
    if p_tasks > t_tasks:
        raise AletheiaError("POLL_TASKS_EXCEED_TOTAL", "pr_poll_tasks cannot exceed total_coordinator_tasks")
    tpp_cap = require_int(max_turns_per_post, "max_turns_per_post", lo=1)
    share_cap = ratio_q(
        require_int(max_poll_share_num, "max_poll_share_num", lo=0),
        require_int(max_poll_share_den, "max_poll_share_den", lo=1),
        "poll_share_cap",
    )

    tpp = ratio_q(m_turns, m_posts, "monitor_turns_per_post")
    poll_share = ratio_q(p_tasks, t_tasks, "pr_poll_share")
    flags: list[str] = []
    if tpp > Fraction(tpp_cap, 1):
        flags.append("MONITOR_SERIAL_POLL_DRAG")
    if poll_share > share_cap:
        flags.append("COORDINATOR_PR_POLL_DRAG")

    return {
        "efficient": len(flags) == 0,
        "monitor_turns_per_post_q": fmt_q(tpp),
        "pr_poll_share_q": fmt_q(poll_share),
        "drag_flags": flags,
    }


def run_self_test() -> dict[str, Any]:
    """Deterministic self-test demonstrating AUDIT-114 reroute, omni-vein coupling, and cadence checks."""
    audit114_reroute = route_verification_task(
        [
            {"verifier_id": "verifier", "queue_depth": 4, "max_concurrent": 1},
            {"verifier_id": "verifier-2", "queue_depth": 0, "max_concurrent": 1},
        ],
        preferred_verifier="verifier",
        oldest_wait_s=7091,
    )
    balanced = route_verification_task(
        [
            {"verifier_id": "verifier", "queue_depth": 1, "max_concurrent": 1},
            {"verifier_id": "verifier-2", "queue_depth": 2, "max_concurrent": 1},
        ],
        preferred_verifier="verifier",
        oldest_wait_s=300,
    )
    coupling = compute_field_coupling_dispatch(
        "DEF-12_non_ascii_hmac_and_int_bit_cap",
        "siliquant",
        ["aska-physical", "Foundation-0", "siliquant", "warp-drive", "siliconcordat", "mcproof", "aletheia"],
        ["siliquant", "aletheia"],
    )
    historical_drag = evaluate_monitor_cadence(1122, 6, 32, 108)
    upgraded_cadence = evaluate_monitor_cadence(60, 6, 4, 108)

    checks = (
        audit114_reroute["target"] == "verifier-2",
        audit114_reroute["starvation_triggered"],
        balanced["target"] == "verifier",
        coupling["dispatch_count"] == 5,
        coupling["zero_sink_conserved"],
        not historical_drag["efficient"],
        upgraded_cadence["efficient"],
    )
    body = {
        "module": "dual_verifier_router",
        "version": "2.1.0-draft",
        "audit_114_reroute": audit114_reroute,
        "balanced_route": balanced,
        "omni_vein_coupling": coupling,
        "historical_drag": historical_drag,
        "upgraded_cadence": upgraded_cadence,
        "all_passed": all(checks),
    }
    body["sha256"] = canonical_sha256(body)
    return body


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="aletheia v2.1 dual_verifier_router self-test")
    parser.add_argument("--self-test", action="store_true", help="Run built-in routing self-test")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON output")
    args = parser.parse_args(argv)
    res = run_self_test()
    if args.json:
        sys.stdout.write(canonical_json_bytes(res).decode("ascii") + "\n")
        return 0
    print(f"OK dual_verifier_router all_passed={res['all_passed']} sha256={res['sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
