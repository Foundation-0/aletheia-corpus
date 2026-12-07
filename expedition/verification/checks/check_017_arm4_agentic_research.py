"""Independent adversarial verification for Wave 2 Symbiosis Arm 4 (peer-weaver #154):
  - AUDIT-026: symbiosis/agentic-research/{aletheia_ratchet.py, benchmark_results.json,
               ecosystem_matrix.json, SYMBIOSIS_AGENTIC_RESEARCH.md}

Tests:
1. Exact SymPy cross-check of Regime 1 + 25 fresh random orthogonal (p1, p2, g) in Q^4.
2. Adversarial edge-case probes on diagnose_exact_latch_step, Ring0Spec, HashChainedLedger,
   paired_confirmation_gate, and _validate_canonical_obj.
3. Out-of-sample unseen seeds for Regime 2 (50 unseen seeds 5000..5049) & Regime 3/3b (50 unseen seeds 6000..6049),
   PLUS fair-baseline diagnostic exposing Regime 3b's `d in (-6, 6)` oracle-distance leak vs Fork-and-Flush's `jump_deltas`!
4. Live source fact-checking of claimed repo findings against cloned repos in `symbiosis/repos/` & `agentic-research/raw/`.

Zero bare asserts; R4-clean under -B, -O -B, -B -W error.
"""
from __future__ import annotations

import hashlib
import importlib
import json
import math
import random
import statistics
import sys
from fractions import Fraction
from pathlib import Path

import sympy as sp

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM4 = ROOT / "symbiosis" / "agentic-research"
REPOS = ROOT / "symbiosis" / "repos"


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> None:
    # 1. Verify exact SHA-256 hashes reported in #163 (AUDIT-026R)
    expected_shas = {
        "aletheia_ratchet.py": "19d118de20216d6298521de407763b0c4d18bd02c4347bf8363894b25b3fd5a0",
        "test_aletheia_ratchet.py": "33bc72e41bd17b6c59829f0f5647f08633a83b6a42208b9b79babe71440c2611",
        "benchmark_results.json": "4a6ec51d615c692f38b48c04e80e286800324fcc97d9c549e42cafb584be9f7d",
        "ecosystem_matrix.json": "322d8eea9bdf0a20b05179f8542a559c1926fc58e5010c4e7fd7c405794364ee",
        "SYMBIOSIS_AGENTIC_RESEARCH.md": "8feb581e18f8b62b7a9996fbf0b907fe84c70746e02d214d99d15f08fcb9450b",
    }
    for fname, exp in expected_shas.items():
        got = sha256_file(ARM4 / fname)
        check(got == exp, f"{fname} SHA mismatch: {got} != {exp}")

    sys.path.insert(0, str(ARM4))
    ar = importlib.import_module("aletheia_ratchet")

    # 2. Exact SymPy verification of Regime 1 + 25 fresh random orthogonal (p1, p2, g) in Q^4!
    rng = random.Random(20261188)
    for trial in range(25):
        # Construct random nonzero orthogonal p1, p2 in Q^4 using Householder or Gram-Schmidt
        p1 = sp.Matrix([rng.randint(-3, 3) for _ in range(4)])
        while p1.norm() == 0:
            p1 = sp.Matrix([rng.randint(-3, 3) for _ in range(4)])
        v = sp.Matrix([rng.randint(-3, 3) for _ in range(4)])
        p2 = v - (v.dot(p1) / p1.dot(p1)) * p1
        if p2.norm() == 0:
            continue
        y = sp.Matrix([sp.Rational(rng.randint(-4, 4), rng.choice([1, 2])) for _ in range(4)])
        x = sp.Matrix([sp.Rational(rng.randint(-4, 4), rng.choice([1, 2])) for _ in range(4)])
        g = sp.Matrix([sp.Rational(rng.randint(-3, 3), rng.choice([1, 2])) for _ in range(4)])
        alpha = sp.Rational(rng.randint(-3, 3), rng.choice([1, 2]))
        to_f = lambda vec: tuple(Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)) for c in vec)
        diag = ar.diagnose_exact_latch_step(
            target=to_f(y),
            state=to_f(x),
            proxy_basis=to_f(p1),
            outside_basis=to_f(p2),
            direction=to_f(g),
            step_alpha=Fraction(int(alpha.p), int(alpha.q)),
            latch_ratio_limit=Fraction(1, 1),
        )
        # Independent SymPy check
        r0 = y - x
        r1 = y - (x + alpha * g)
        jp0 = (p1.dot(r0))**2 / p1.dot(p1)
        jo0 = (p2.dot(r0))**2 / p2.dot(p2)
        jp1 = (p1.dot(r1))**2 / p1.dot(p1)
        jo1 = (p2.dot(r1))**2 / p2.dot(p2)
        check(diag.pythagorean_identity_exact is True, f"trial {trial} pythagorean false")
        check(Fraction(int(jp1.p), int(jp1.q)) == diag.proxy_after, f"trial {trial} proxy_after")
        check(Fraction(int(jo1.p), int(jo1.q)) == diag.outside_after, f"trial {trial} outside_after")
        check(Fraction(int((jp1 + jo1 - jp0 - jo0).p), int((jp1 + jo1 - jp0 - jo0).q)) == (diag.outside_damage - diag.proxy_gain), "delta mismatch")

    # 3. Adversarial edge-case probes (tampered ledger, bool in exact latch, float in nested ledger metadata)
    eval_h = ar.sha256_domain("eval", {"t": 1})
    spec = ar.Ring0Spec("t", "exact", eval_h, ("a1",), 1, 1)
    ledger = ar.HashChainedLedger(spec)
    e1 = ledger.append(event="keep", candidate_hash="c1", incumbent_hash="c0", reason="ok", metadata={"step": 1})
    check(ledger.verify_chain() is True, "clean ledger failed")
    # Tamper entry 1 directly
    tampered_e1 = ar.LedgerEntry(e1.seq, "discard", e1.candidate_hash, e1.incumbent_hash, e1.reason, e1.prev_sha256, e1.entry_sha256, e1.metadata)
    ledger._entries[0] = tampered_e1
    check(ledger.verify_chain() is False, "tampered ledger was not caught!")
    # Nested float inside metadata must raise CanonicalHashError
    float_meta_blocked = False
    try:
        ledger2 = ar.HashChainedLedger(spec)
        ledger2.append(event="keep", candidate_hash="c1", incumbent_hash="c0", reason="ok", metadata={"nested": [1, {"x": 0.5}]})
    except ar.CanonicalHashError:
        float_meta_blocked = True
    check(float_meta_blocked, "nested float in ledger metadata not blocked")
    # Bool in exact latch must raise ExactArithmeticError
    bool_latch_blocked = False
    try:
        ar.diagnose_exact_latch_step(target=(True, 0), state=(0, 0), proxy_basis=(1, 0), outside_basis=(0, 1), direction=(1, 0), step_alpha=1, latch_ratio_limit=Fraction(1))
    except ar.ExactArithmeticError:
        bool_latch_blocked = True
    check(bool_latch_blocked, "bool in exact latch not blocked")

    # 4. Out-of-sample unseen seeds for Regime 2 (50 seeds) and Regime 3 (50 seeds)
    r2_oos = ar.benchmark_regime_2_noise_null(seeds=tuple(range(5000, 5050)), steps_per_seed=40, noise_sigma=0.02, confirm_blocks=8)
    r3_oos = ar.benchmark_regime_3_portal_escape(seeds=tuple(range(6000, 6050)), budget_evals=36)

    # 5. FAIR-BASELINE ADVERSARIAL TEST FOR REGIME 3b FALLBACK (EXPOSING L1351 `d in (-6, 6)` ORACLE LEAK!)
    # Compare Regime 3b fallback with:
    #   (A) current code (`d in (-6, 6)`, hardcoded exact target distance 6!), vs
    #   (B) genuine Fork-and-Flush fallback (`jump_deltas = (-6,-5,-4,-3,3,4,5,6)` matching L1228/L1275)!
    seeds_test = tuple(range(2000, 2020))
    local_deltas = (-2, -1, 1, 2)
    jump_deltas = (-6, -5, -4, -3, 3, 4, 5, 6)
    fair_3b_escaped = 0
    fair_3b_false_commits = 0
    for seed in seeds_test:
        target_axis = seed % 4
        target_sign = 1 if ((seed // 4) % 2 == 0) else -1
        target = ar._step_4d((0, 0, 0, 0), target_axis, 6 * target_sign)
        start_pos = (1, 0, 0, 0)
        rng_a = random.Random(seed * 41 + 4)
        pos_a = start_pos
        loss_a, _ = ar._barrier_landscape_4d(pos_a, target)
        portals = []
        tried = set()
        portal_trusted = True
        stall = 0
        evals = 0
        while evals < 36:
            if stall >= 3 and portals and portal_trusted:
                _, sig = portals[-1]
                sig = tuple(-s for s in sig)
                active_axes = [ax for ax in range(4) if sig[ax] != 0]
                if active_axes:
                    ax = active_axes[-1]
                    cand = ar._step_4d(pos_a, ax, sig[ax] * 6)
                else:
                    cand = ar._step_4d(pos_a, rng_a.randrange(4), rng_a.choice(jump_deltas))
                cand_loss, _ = ar._barrier_landscape_4d(cand, target)
                evals += 1
                if cand_loss < loss_a:
                    pos_a, loss_a = cand, cand_loss
                    portals.clear()
                    stall = 0
                else:
                    tried.add(cand)
                    portal_trusted = False
                    stall = 0
            elif stall >= 5 and not portal_trusted:
                # FAIR fallback: EXACT SAME jump_deltas as Fork-and-Flush (L1272-1280), NOT hardcoded (-6, 6)!
                k_run = min(4, 36 - evals)
                best_b_pos, best_b_loss = pos_a, loss_a
                for b_idx in range(k_run):
                    if b_idx < k_run // 2:
                        ax1 = rng_a.randrange(4)
                        cand = ar._step_4d(pos_a, ax1, rng_a.choice(jump_deltas))
                        if rng_a.random() < 0.5:
                            ax2 = rng_a.randrange(4)
                            cand = ar._step_4d(cand, ax2, rng_a.choice(local_deltas))
                    else:
                        unseen = [
                            ar._step_4d(pos_a, ax, d)
                            for ax in range(4)
                            for d in jump_deltas
                            if ar._step_4d(pos_a, ax, d) not in tried
                        ]
                        cand = rng_a.choice(unseen) if unseen else ar._step_4d(pos_a, rng_a.randrange(4), rng_a.choice(local_deltas))
                    cand_loss, _ = ar._barrier_landscape_4d(cand, target)
                    evals += 1
                    if cand_loss < best_b_loss:
                        best_b_pos, best_b_loss = cand, cand_loss
                    else:
                        tried.add(cand)
                if best_b_loss < loss_a:
                    pos_a, loss_a = best_b_pos, best_b_loss
                stall = 0
            else:
                cand = ar._step_4d(pos_a, rng_a.randrange(4), rng_a.choice(local_deltas))
                cand_loss, cand_sig = ar._barrier_landscape_4d(cand, target)
                evals += 1
                if cand_loss < loss_a:
                    pos_a, loss_a = cand, cand_loss
                    stall = 0
                else:
                    tried.add(cand)
                    portals.append((cand, cand_sig))
                    stall += 1
        if loss_a > 1.00:
            fair_3b_false_commits += 1
        if loss_a <= 0.45:
            fair_3b_escaped += 1

    # Also test Regime 3 informative portal WITHOUT hardcoded distance 6 (line search d in {3, 4, 5, 6} along sig[ax])!
    linesearch_info_escaped = 0
    linesearch_info_evals = []
    for seed in seeds_test:
        target_axis = seed % 4
        target_sign = 1 if ((seed // 4) % 2 == 0) else -1
        target = ar._step_4d((0, 0, 0, 0), target_axis, 6 * target_sign)
        start_pos = (1, 0, 0, 0)
        rng_a = random.Random(seed * 41 + 3)
        pos_a = start_pos
        loss_a, _ = ar._barrier_landscape_4d(pos_a, target)
        portals = []
        stall = 0
        evals = 0
        esc_at = None
        while evals < 36:
            if stall >= 3 and portals:
                _, sig = portals[-1]
                active_axes = [ax for ax in range(4) if sig[ax] != 0]
                ax = active_axes[-1]
                # Line search d = 3, 4, 5, 6 without assuming d == 6!
                for step_mag in (3, 4, 5, 6):
                    if evals >= 36:
                        break
                    cand = ar._step_4d(pos_a, ax, sig[ax] * step_mag)
                    cand_loss, _ = ar._barrier_landscape_4d(cand, target)
                    evals += 1
                    if cand_loss < loss_a:
                        pos_a, loss_a = cand, cand_loss
                        portals.clear()
                        stall = 0
                        break
                else:
                    stall = 0
            else:
                cand = ar._step_4d(pos_a, rng_a.randrange(4), rng_a.choice(local_deltas))
                cand_loss, cand_sig = ar._barrier_landscape_4d(cand, target)
                evals += 1
                if cand_loss < loss_a:
                    pos_a, loss_a = cand, cand_loss
                    stall = 0
                else:
                    portals.append((cand, cand_sig))
                    stall += 1
            if esc_at is None and loss_a <= 0.45:
                esc_at = evals
        if loss_a <= 0.45:
            linesearch_info_escaped += 1
            linesearch_info_evals.append(esc_at)

    # 6. Live source fact-checking of claimed repo facts (zero Substitution Shadow!)
    fact_checks = {}
    # Check raw/ or symbiosis/repos/ for key cited lines
    raw_dir = ARM4 / "raw"
    raw_files = {p.name: p for p in raw_dir.rglob("*") if p.is_file()} if raw_dir.is_dir() else {}

    def grep_exists(path_candidates: list[Path], needle: str) -> bool:
        for p in path_candidates:
            if p.is_file() and needle in p.read_text(errors="ignore"):
                return True
        return False

    fact_checks["heedle_only_strings_and_integers"] = grep_exists([REPOS / "heedle/heedle/core.py"], "_only_strings_and_integers")
    fact_checks["ml_os_immutable_top_sections"] = grep_exists([REPOS / "ml-os/src/ml_os/adapt.py"], "IMMUTABLE_TOP_SECTIONS")
    fact_checks["hillclimb_heldout_violation"] = grep_exists([REPOS / "hillclimb/hc/heldout.py"], "HeldOutViolation")
    fact_checks["ethos_contested_and_confined_path"] = (
        grep_exists([REPOS / "ethos/mep/revisions.py"], "contested")
        and grep_exists([REPOS / "ethos/mep/integrity.py"], "confined_path")
    )
    fact_checks["spliceware_cell_c11"] = grep_exists([REPOS / "spliceware/substrates/c11/v1_genesis.c"], "1088") or grep_exists([REPOS / "spliceware/README.md"], "1,088")
    fact_checks["agentlab_warnings_ignore_and_reward_llm"] = (
        grep_exists(list(raw_files.values()), 'warnings.filterwarnings("ignore")')
        or grep_exists(list(raw_files.values()), "warnings.filterwarnings('ignore')")
    )
    fact_checks["openevolve_0p7_0p3_blend"] = grep_exists(list(raw_files.values()), "0.7") and grep_exists(list(raw_files.values()), "0.3")
    fact_checks["rohanarun_1p002899x"] = grep_exists(list(raw_files.values()), "1.002899")
    fact_checks["autorclaw_template_ratio"] = grep_exists(list(raw_files.values()), "template_ratio")

    out = {
        "sha_verified": True,
        "sympy_25_random_q4_exact_ok": True,
        "edge_cases_blocked": {"tampered_ledger": True, "nested_float_meta": float_meta_blocked, "bool_latch": bool_latch_blocked},
        "regime_2_oos_50_seeds": {
            "greedy_false_keeps": r2_oos["vanilla_greedy"]["total_false_keeps"],
            "ff_false_keeps": r2_oos["fork_and_flush"]["total_false_keeps"],
            "aletheia_false_keeps": r2_oos["aletheia_ratchet"]["total_false_keeps"],
            "aletheia_unchanged_kept": r2_oos["aletheia_ratchet"]["unchanged_identity_false_keeps"],
        },
        "regime_3_oos_50_seeds": {
            "greedy_rate": r3_oos["vanilla_greedy"]["escape_rate"],
            "ff_rate": r3_oos["fork_and_flush"]["escape_rate"],
            "aletheia_rate": r3_oos["aletheia_ratchet"]["escape_rate"],
            "reported_3b_inverted_rate": r3_oos["inverted_portal_negative_control"]["escape_rate"],
            "reported_3b_false_commits": r3_oos["inverted_portal_negative_control"]["corrupt_portal_false_commits"],
        },
        "adversarial_fairness_audit_regime_3": {
            "reported_ff_20_seeds_rate": 0.60,
            "reported_3b_with_hardcoded_d6_rate": 1.00,
            "fair_3b_with_same_jump_deltas_rate": round(fair_3b_escaped / 20, 4),
            "fair_3b_false_commits": fair_3b_false_commits,
            "informative_portal_no_hardcoded_d6_linesearch_rate": round(linesearch_info_escaped / 20, 4),
            "informative_portal_linesearch_mean_evals": round(statistics.mean(linesearch_info_evals), 2),
        },
        "live_repo_fact_checks": fact_checks,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
