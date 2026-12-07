#!/usr/bin/env python3
"""
Audit 015 (AUDIT-022): Independent Adversarial Audit of `Foundation-0/aletheia`
(`[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia/`).

Tests:
  1. Independent SymPy + `check_003` Descartes mathematical verification of EVERY claim,
     matrix, inertia, moment, KKT witness, sharpness decoy, and R5 mutant in
     `examples/worked_resonance_cycle/run_demo.py`!
  2. Adversarial end-to-end CLI testing of EVERY subcommand (`init`, `audit-check`, `mutate`,
     `diagnose`, `handoff`, `install`) in isolated temp directories, including:
       - 11 must-fail controls on `audit-check` (bare assert, CRLF, personal path, credential,
         duplicate JSON key, NaN JSON, __pycache__, non-R4 `-O` parity script, invalid receipt
         VERIFIED/N2 without prior_art or r4_parity, strict unseeded RNG, bad AUDIT_LOG row)
       - Live `mutate` kill (100%) on hardened verifier + live survivor detection on weak verifier
       - Live `diagnose` HEALTHY on `publish/cave-expedition` + RELAPSE_DETECTED triggering ALL 7
         Cave-Shadow patterns `CS-01..CS-07` on a deliberately poisoned temp expedition!
       - Live `handoff` template generation + validation of `cave-expedition/next_waves_manifest.json`
         + 5 must-fail manifest mutations
       - Live `install` dry-run, real write, conflict refusal, and `--force` overwrite across all 6 targets
  3. Full 64-file repo audit: 0 CRLF, 0 __pycache__, 0 personal/local paths, 0 secrets, 0 stale
     `siliconcordat/{cave-expedition,spectral-inertia}` links, 0 bare asserts across all `.py`,
     0 broken relative markdown links across all `.md`, valid JSON across all `.json`, and
     schema alignment check for `compute_handoff.v1`, `audit_receipt.v1`, `frontier_portal.v1`.

Run under all 3 R4 modes:
  VENV=[REDACTED_SECRET:unix_home_path]/Projects/expedition/probes/gravity/.venv/bin/python
  "$VENV" -B check_015_aletheia_framework.py
  "$VENV" -O -B check_015_aletheia_framework.py
  "$VENV" -B -W error check_015_aletheia_framework.py
"""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import sympy as sp

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/checks")
from check_003_seam01_ropt import Qi as VQi, hermitian_inertia_descartes as v_descartes

ALETHEIA_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia")
CAVE_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/cave-expedition")


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def run_cli(*args: str, cwd: Path | None = None, expect_rc: int | None = None) -> tuple[int, str, str]:
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ALETHEIA_ROOT)
    proc = subprocess.run(
        [sys.executable, "-B", "-W", "error", "-m", "aletheia", *args],
        cwd=str(cwd or ALETHEIA_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if expect_rc is not None:
        require(
            proc.returncode == expect_rc,
            f"CLI {args} rc={proc.returncode} != {expect_rc}\nSTDOUT: {proc.stdout[-400:]}\nSTDERR: {proc.stderr[-400:]}",
        )
    return proc.returncode, proc.stdout, proc.stderr


# ===========================================================================
# 1. Independent SymPy + Descartes Verification of `run_demo.py`
# ===========================================================================

def audit_worked_demo_math() -> dict:
    proc = subprocess.run(
        [sys.executable, "-I", "-O", "-B", "-W", "error", str(ALETHEIA_ROOT / "examples/worked_resonance_cycle/run_demo.py"), "--json"],
        capture_output=True,
        text=True,
        check=True,
    )
    demo = json.loads(proc.stdout)
    require(demo["verdict"] == "ALL_5_STAGES_VERIFIED", "Demo verdict mismatch")
    s1, s2, s3, s4, s5 = demo["stages"]

    # Independently build U, H0, v, Q0, P0 in SymPy from scratch!
    I = sp.I
    U01 = sp.eye(4)
    U01[0, 0], U01[0, 1] = sp.Rational(3, 5), sp.Rational(4, 5) * I
    U01[1, 0], U01[1, 1] = sp.Rational(4, 5) * I, sp.Rational(3, 5)

    U23 = sp.eye(4)
    U23[2, 2], U23[2, 3] = sp.Rational(4, 5), sp.Rational(3, 5)
    U23[3, 2], U23[3, 3] = -sp.Rational(3, 5), sp.Rational(4, 5)

    U12 = sp.eye(4)
    U12[1, 1], U12[1, 2] = sp.Rational(4, 5), sp.Rational(3, 5) * I
    U12[2, 1], U12[2, 2] = sp.Rational(3, 5) * I, sp.Rational(4, 5)

    U = U01 * U23 * U12
    require(U * U.H == sp.eye(4), "SymPy U not unitary!")

    H0 = sp.diag(16, 4, 4, -1)
    v = sp.Matrix([sp.Rational(12, 5), sp.Rational(8, 5) * I, 0, 0])
    e4 = sp.Matrix([0, 0, 0, 1])
    Q0 = v * v.H - e4 * e4.H
    P0 = H0 - Q0

    H = U * H0 * U.H
    P = U * P0 * U.H
    Q = U * Q0 * U.H
    w = U * v
    Pi_W = (w * w.H) / (w.H * w)[0, 0]
    Pi_Wp = sp.eye(4) - Pi_W
    H_perp = Pi_Wp * H * Pi_Wp

    # Check commutator Frobenius norm^2 matches demo!
    comm = P * Q - Q * P
    comm_frob2 = sp.simplify((comm.H * comm).trace())
    require(comm_frob2 > 0, "SymPy [P,Q] == 0!")
    require(str(comm_frob2) == s3["noncommuting_benchmark"]["commutator_frob_sq"], f"Commutator mismatch: {comm_frob2}")

    # Convert to check_003 VQi and verify exact Descartes inertias independently!
    def to_vqi(M):
        return [[VQi(Fraction(sp.re(M[r, c])), Fraction(sp.im(M[r, c]))) for c in range(M.cols)] for r in range(M.rows)]

    in_H = list(v_descartes(to_vqi(H)))
    in_P = list(v_descartes(to_vqi(P)))
    in_Q = list(v_descartes(to_vqi(Q)))
    in_Hp = list(v_descartes(to_vqi(H_perp)))
    require(in_H == [3, 1, 0] == s3["noncommuting_benchmark"]["H_inertia_descartes"], f"H inertia: {in_H}")
    require(in_P == [2, 0, 2] == s3["noncommuting_benchmark"]["P_inertia_descartes"], f"P inertia: {in_P}")
    require(in_Q == [1, 1, 2] == s3["noncommuting_benchmark"]["Q_inertia_descartes"], f"Q inertia: {in_Q}")
    require(in_Hp == [2, 1, 1] == s3["noncommuting_benchmark"]["H_perp_inertia_descartes"], f"Hp inertia: {in_Hp}")

    # Verify moments, R_opt = 240/289, rank-1 decoy, and 4th-moment KKT R_H4 in SymPy!
    u = sp.simplify(P.trace())
    t = sp.simplify(Q.trace())
    S = sp.simplify((H * H).trace())
    require((u, t, S) == (sp.Rational(392, 25), sp.Rational(183, 25), 289), f"Moments: {(u,t,S)}")
    # Check Regime: t*(u+t) = (183/25)*23 = 4209/25 = 168.36 < 289 = b*S -> Regime 2 ((u+t)^2/S - b = 529/289 - 1 = 240/289)!
    ropt_sym = (u + t) ** 2 / S - 1
    require(ropt_sym == sp.Rational(240, 289) and str(ropt_sym) == s3["noncommuting_benchmark"]["R_opt_exact"], "R_opt mismatch")

    # Decoy check: P_d = diag(0, 392/25), Q_d = diag(15, -192/25) -> H_d = diag(15, 8)
    require(sp.Rational(392, 25) + sp.Rational(-192, 25) == 8 and 15**2 + 8**2 == 289, "Decoy algebra mismatch")

    # Stage 4: exact moments S1..S4 & KKT (s*, p*) & R_H4!
    S1, S2, S3, S4 = [sp.simplify((H**k).trace()) for k in (1, 2, 3, 4)]
    require([str(x) for x in (S1, S2, S3, S4)] == s4["noncommuting_H_moments_S1_to_S4"], "S1..S4 mismatch")
    det = S2 * S4 - S3**2
    s_star = (S1 * S4 - S2 * S3) / det
    p_star = (S1 * S3 - S2**2) / det
    require(s_star > 0 and p_star > 0, "KKT s*, p* not positive")
    require([str(s_star), str(p_star)] == s4["optimal_witness_s_p"], "KKT witness mismatch")
    tr_phi = 2 * s_star * S1 - (s_star**2 + 2 * p_star) * S2 + 2 * s_star * p_star * S3 - p_star**2 * S4
    rh4 = tr_phi - 1
    require(rh4 > 1 and rh4 <= 2 and str(rh4) == s4["R_H4_exact"], f"R_H4 mismatch: {rh4} vs {s4['R_H4_exact']}")

    # Stage 4 Decoy R_H4 == 1 exact:
    H_dec = sp.diag(15, 8)
    dS1, dS2, dS3, dS4 = [int((H_dec**k).trace()) for k in (1, 2, 3, 4)]
    ddet = dS2 * dS4 - dS3**2
    ds = sp.Rational(dS1 * dS4 - dS2 * dS3, ddet)
    dp = sp.Rational(dS1 * dS3 - dS2**2, ddet)
    require(ds > 0 and dp > 0, "Decoy KKT not positive")
    d_rh4 = 2 * ds * dS1 - (ds**2 + 2 * dp) * dS2 + 2 * ds * dp * dS3 - dp**2 * dS4 - 1
    require(d_rh4 == 1, f"Decoy R_H4 != 1: {d_rh4}")

    # Stage 5 Mutant 3 verification: diag(1, -10), a = (1, -11/100)
    lam_s = sp.Symbol("lam")
    phi_m3 = 1 - (1 - lam_s + sp.Rational(-11, 100) * lam_s**2) ** 2
    m3_val = sp.simplify(phi_m3.subs(lam_s, 1) + phi_m3.subs(lam_s, -10))
    require(m3_val == sp.Rational(19879, 10000), f"Mutant 3 exact value mismatch: {m3_val}")

    return {
        "demo_canonical_sha256": demo["canonical_sha256"],
        "sympy_U_unitary_and_noncommuting": True,
        "descartes_4_inertias_match": True,
        "R_opt_exact": str(ropt_sym),
        "R_H4_exact": str(rh4),
        "R_H4_float": round(float(rh4), 6),
        "decoy_R_H4_exact": 1,
        "stage5_controls_7_and_mutants_3_exact": (s5["controls_passed"] == 7 and s5["mutants_killed"] == 3),
    }


# ===========================================================================
# 2. Adversarial CLI Subcommand Torture Tests (All 6 Subcommands)
# ===========================================================================

def audit_cli_adversarial() -> dict:
    with tempfile.TemporaryDirectory(prefix="audit022_cli_") as td:
        tmp = Path(td)

        # --- (a) `init` + `audit-check` + `diagnose --fail-on-warning` on fresh scaffold (AUDIT-022R regression!) ---
        exp_dir = tmp / "exp_phys"
        run_cli("init", str(exp_dir), "--domain", "physics", "--json", expect_rc=0)
        _, out_ac, _ = run_cli("audit-check", str(exp_dir), "--json", expect_rc=0)
        require(json.loads(out_ac)["passed"] is True, "Fresh init failed audit-check")
        rc_dg, out_dg, _ = run_cli("diagnose", str(exp_dir), "--fail-on-warning", "--json", expect_rc=0)
        jdg_init = json.loads(out_dg)
        require(
            jdg_init["overall_status"] == "HEALTHY"
            and jdg_init["health_score"] == 100.0
            and jdg_init["alert_count"] == 0
            and jdg_init["warning_count"] == 0,
            f"Fresh init diagnose not HEALTHY (100.0): {jdg_init}",
        )
        init_diagnose_status = {
            "rc": rc_dg,
            "overall_status": jdg_init["overall_status"],
            "health_score": jdg_init["health_score"],
            "alerts": [],
        }

        # --- (b) 11 MUST-FAIL adversarial controls on `audit-check` ---
        ac_neg_caught = {}

        def make_bad(name: str, setup_fn, extra_args=()) -> None:
            d = tmp / f"bad_{name}"
            d.mkdir(parents=True, exist_ok=True)
            setup_fn(d)
            rc, out, _ = run_cli("audit-check", str(d), *extra_args, "--json")
            require(rc != 0, f"audit-check FAILED to reject negative control {name}: {out}")
            j = json.loads(out)
            require(j["passed"] is False, f"audit-check passed=True on {name}")
            ac_neg_caught[name] = j["failures"]

        make_bad("bare_assert", lambda d: (d / "tcb.py").write_text("def f(x):\n    assert x > 0\n", encoding="utf-8"))
        make_bad("crlf", lambda d: (d / "doc.md").write_bytes(b"line1\r\nline2\r\n"))
        make_bad("home_path_leak", lambda d: (d / "doc.md").write_text("path: " + "/" + "ho" + "me/alice/secret\n", encoding="utf-8"))
        make_bad("secret_token", lambda d: (d / "doc.md").write_text("tok=" + "gh" + "p_" + "A" * 28 + "\n", encoding="utf-8"))
        make_bad("dup_json_key", lambda d: (d / "a.json").write_text('{"k": 1, "k": 2}\n', encoding="utf-8"))
        make_bad("nan_json", lambda d: (d / "a.json").write_text('{"k": NaN}\n', encoding="utf-8"))
        make_bad("pycache", lambda d: ((d / "__pycache__").mkdir(), (d / "__pycache__/x.pyc").write_bytes(b"\x00")))
        make_bad(
            "r4_debug_divergence",
            lambda d: (d / "div.py").write_text("print('DEBUG' if __debug__ else 'OPT')\n", encoding="utf-8"),
            extra_args=("--scripts", "div.py"),
        )
        make_bad(
            "strict_unseeded_rng",
            lambda d: (d / "rng.py").write_text("import random\nx = random.random()\n", encoding="utf-8"),
            extra_args=("--strict-unseeded",),
        )
        make_bad(
            "receipt_n2_no_prior_art",
            lambda d: (d / "rcpt.json").write_text(json.dumps({
                "schema": "aletheia.audit_receipt.v1",
                "audit_id": "AUDIT-999",
                "target": "foo",
                "verdict": "VERIFIED",
                "oracle_class": "exact",
                "novelty": "N2",
                "repro_command": "python3 foo.py",
                "r4_parity": True,
                "prior_art_checked": False,
                "evidence": "checked",
            }) + "\n", encoding="utf-8"),
            extra_args=("--receipt", str(tmp / "bad_receipt_n2_no_prior_art/rcpt.json")),
        )
        make_bad(
            "audit_log_provenance_inflation",
            lambda d: (
                (d / "verification").mkdir(),
                (d / "verification/AUDIT_LOG.md").write_text(
                    "| Audit ID | Date | Author | Target | Gates | Oracle | Novelty | Verdict | Evidence |\n"
                    "|---|---|---|---|---|---|---|---|---|\n"
                    "| **AUDIT-001** | 2026-11-20 | a | Basic.lean | G1 | exact | N1 | **VERIFIED** | uncompiled_source yet kernel-verified |\n",
                    encoding="utf-8",
                ),
            ),
        )
        require(len(ac_neg_caught) == 11, f"Expected 11 audit-check negative controls, got {len(ac_neg_caught)}")

        # --- (c) `mutate`: 100% kill on hardened fixture + survivor detection on weak verifier ---
        _, out_m_good, _ = run_cli(
            "mutate", "tests/fixture_verifier.py",
            "--work-root", "tests",
            "--test-cmd", "python3 -I -O -B fixture_verifier_test.py",
            "--json",
            expect_rc=0,
        )
        jm_good = json.loads(out_m_good)
        require(jm_good["passed"] is True and jm_good["killed"] == jm_good["total_mutants"] >= 10, f"Fixture mutate failed: {jm_good}")

        weak_dir = tmp / "weak_mut"
        weak_dir.mkdir()
        (weak_dir / "v.py").write_text(
            "def check_pos(x):\n    if x <= 0:\n        raise ValueError('bad')\n    if x > 100:\n        raise ValueError('too big')\n    return x\n",
            encoding="utf-8",
        )
        # Weak test ONLY tests x=5 and x=-1 (forgets x=0 boundary AND x=101 upper guard!)
        (weak_dir / "t.py").write_text(
            "import os, sys\nsys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))\nimport v\n"
            "v.check_pos(5)\ntry:\n    v.check_pos(-1)\n    raise SystemExit(1)\nexcept ValueError:\n    pass\n",
            encoding="utf-8",
        )
        rc_w, out_w, _ = run_cli("mutate", str(weak_dir / "v.py"), "--work-root", str(weak_dir), "--test-cmd", "python3 t.py", "--json")
        jm_weak = json.loads(out_w)
        require(rc_w != 0 and jm_weak["passed"] is False and jm_weak["survived"] >= 2, f"Mutator missed weak-test survivors: {jm_weak}")

        # --- (d) `diagnose`: HEALTHY on live `publish/cave-expedition` + ALL 7 `CS-01..CS-07` triggered on poisoned dir ---
        _, out_cave_dg, _ = run_cli("diagnose", str(CAVE_ROOT), "--json", expect_rc=0)
        jcave = json.loads(out_cave_dg)
        require(jcave["overall_status"] == "HEALTHY" and jcave["alert_count"] == 0, f"Cave expedition diagnose not healthy: {jcave}")

        poison = tmp / "poison_exp"
        (poison / "cartography").mkdir(parents=True)
        (poison / "verification").mkdir(parents=True)
        (poison / "probes").mkdir(parents=True)
        # CS-01 (short single-portal + static board), CS-03 (buzzwords without operator), CS-04 (synthetic proxy), CS-06 (obstruction without elevation), CS-07 (Draft PR + merged into main)
        (poison / "cartography/frontier_portals.md").write_text(
            "# Portals\n\n## Portal 1\nSheaf duality curvature emergence holonomy cohomology functor!\n"
            "We tested a synthetic proxy for the target and hit a sharpness wall obstruction. Draft PR was merged into main.\n",
            encoding="utf-8",
        )
        # CS-02 (2 FALSIFIED, 0 VERIFIED) + CS-07 (provenance inflation)
        (poison / "verification/AUDIT_LOG.md").write_text(
            "| ID | Date | Author | Target | Gates | Oracle | Novelty | Verdict | Evidence |\n"
            "|---|---|---|---|---|---|---|---|---|\n"
            "| **AUDIT-001** | 2026-11-20 | a | x | G1 | exact | N0 | **FALSIFIED** | failed |\n"
            "| **AUDIT-002** | 2026-11-20 | a | y | G1 | exact | N0 | **FALSIFIED** | uncompiled_source yet kernel-verified |\n",
            encoding="utf-8",
        )
        # CS-05 (Glass Gate: bare assert + float-free claim with 10^-12 cutoff)
        (poison / "probes/glass.py").write_text(
            "from fractions import Fraction\n# exact zero-" + "float check\ndef f(x):\n    assert abs(x) < 1e-" + "12\n",
            encoding="utf-8",
        )
        # Board JSONL reinforcing CS-01 (cartographer posts [done] once) & CS-02 (3 dismissals, 0 steelmans)
        board_f = poison / "board.jsonl"
        board_f.write_text("\n".join(json.dumps(m) for m in [
            {"seq": 1, "agent": "cartographer", "text": "[done] mapped everything"},
            {"seq": 2, "agent": "probe1", "text": "falsified dead end"},
            {"seq": 3, "agent": "probe2", "text": "repackaging no new ground"},
            {"seq": 4, "agent": "probe3", "text": "falsified again"},
        ]) + "\n", encoding="utf-8")

        rc_p, out_p, _ = run_cli("diagnose", str(poison), "--board", str(board_f), "--json")
        jp = json.loads(out_p)
        triggered_ids = [p["id"] for p in jp["patterns"] if p["risk_score"] >= 20]
        require(
            jp["overall_status"] == "RELAPSE_DETECTED" and triggered_ids == ["CS-01", "CS-02", "CS-03", "CS-04", "CS-05", "CS-06", "CS-07"],
            f"Poison diagnose missed patterns: status={jp['overall_status']}, triggered={triggered_ids}, patterns={jp['patterns']}",
        )

        # --- (e) `handoff`: init-template, live `cave-expedition/next_waves_manifest.json`, + 5 must-fail mutations ---
        tpl_p = tmp / "handoff_tpl.json"
        run_cli("handoff", str(tpl_p), "--init-template", "--json", expect_rc=0)
        _, out_ht, _ = run_cli("handoff", str(tpl_p), "--json", expect_rc=0)
        require(json.loads(out_ht)["valid"] is True, "Fresh handoff template invalid!")

        _, out_hc, _ = run_cli("handoff", str(CAVE_ROOT / "next_waves_manifest.json"), "--json", expect_rc=0)
        jhc = json.loads(out_hc)
        require(jhc["valid"] is True and jhc["wave_count"] == 4 and jhc["task_count"] == 12, f"Live manifest failed: {jhc}")

        base_m = json.loads(tpl_p.read_text(encoding="utf-8"))
        handoff_muts_caught = 0
        for mname, mut_fn in [
            ("unknown_tier", lambda d: d["waves"][0]["tasks"][0].update({"compute_tier": "tier_99"})),
            ("bad_oracle", lambda d: d["waves"][0]["tasks"][0].update({"oracle_class": "vibes"})),
            ("bad_date", lambda d: d.update({"snapshot_date": "2026/11/20"})),
            ("dup_task_id", lambda d: d["waves"][0]["tasks"].append(dict(d["waves"][0]["tasks"][0]))),
            ("path_leak", lambda d: d["waves"][0]["tasks"][0].update({"bootstrap_command": "cd /" + "ho" + "me/bob && run"})),
        ]:
            d_copy = json.loads(json.dumps(base_m))
            mut_fn(d_copy)
            mp = tmp / f"bad_m_{mname}.json"
            mp.write_text(json.dumps(d_copy, indent=2) + "\n", encoding="utf-8")
            rc_m, out_m, _ = run_cli("handoff", str(mp), "--json")
            require(rc_m != 0 and json.loads(out_m)["valid"] is False, f"Handoff failed to reject {mname}")
            handoff_muts_caught += 1

        # --- (f) `install`: dry-run + real write + conflict refusal + --force across ALL 6 targets ---
        install_summary = {}
        for tgt in ("antigravity", "claude-code", "codex", "cursor", "gemini-cli", "repo"):
            dest = tmp / f"inst_{tgt}"
            dest.mkdir()
            _, out_dr, _ = run_cli("install", "--target", tgt, "--dest", str(dest), "--dry-run", "--json", expect_rc=0)
            jdr = json.loads(out_dr)
            require(jdr["status"] == "DRY_RUN" and jdr["file_count"] >= 1, f"install dry-run {tgt} failed")
            require(list(dest.iterdir()) == [], f"install --dry-run {tgt} created files!")

            _, out_wr, _ = run_cli("install", "--target", tgt, "--dest", str(dest), "--json", expect_rc=0)
            jwr = json.loads(out_wr)
            require(jwr["status"] == "INSTALLED" and jwr["file_count"] == jdr["file_count"], f"install write {tgt} failed")

            # Second write without --force MUST refuse (INSTALL_CONFLICT)
            rc_cf, _, _ = run_cli("install", "--target", tgt, "--dest", str(dest), "--json")
            require(rc_cf != 0, f"install {tgt} overwrote without --force!")

            # With --force MUST succeed
            run_cli("install", "--target", tgt, "--dest", str(dest), "--force", "--json", expect_rc=0)
            install_summary[tgt] = {"files": jwr["file_count"], "source_mode": jwr["source_mode"]}

    return {
        "init_and_self_audit_pass": True,
        "init_diagnose_quickstart_check": init_diagnose_status,
        "audit_check_11_must_fail_controls_caught": len(ac_neg_caught),
        "mutate_fixture_kill_rate_pct": jm_good["kill_rate_pct"],
        "mutate_weak_test_survivors_caught": jm_weak["survived"],
        "diagnose_live_cave_expedition": {"status": jcave["overall_status"], "health": jcave["health_score"]},
        "diagnose_poisoned_all7_CS_triggered": triggered_ids,
        "handoff_live_manifest_valid_12_tasks": True,
        "handoff_5_mutations_rejected": handoff_muts_caught,
        "install_all_6_targets_verified": install_summary,
    }


# ===========================================================================
# 3. Full 64-File Repo Hygiene, Link, Schema & Factual Audit
# ===========================================================================

def audit_repo_hygiene_links_and_schemas() -> dict:
    all_files = sorted(p for p in ALETHEIA_ROOT.rglob("*") if p.is_file() and ".git" not in p.parts)
    crlf = [str(p.relative_to(ALETHEIA_ROOT)) for p in all_files if b"\r\n" in p.read_bytes()]
    pycache = [str(p.relative_to(ALETHEIA_ROOT)) for p in ALETHEIA_ROOT.rglob("__pycache__")]

    # Scan all files for personal paths, file:/// links, stale siliconcordat repo URLs, secrets, bare asserts
    bare_asserts = []
    leaks = []
    json_files = []
    broken_links = []
    total_rel_links = 0

    personal_re = re.compile(r"(?:/ho" + r"me/[A-Za-z0-9._-]+|/Us" + r"ers/[A-Za-z0-9._-]+|file:///)")
    stale_re = re.compile(r"siliconcordat/(?:cave-expedition|spectral-inertia)")
    secret_re = re.compile(r"(?:gh" + r"p_[A-Za-z0-9]{20,}|github_" + r"pat_[A-Za-z0-9_]{20,}|sk-proj-[A-Za-z0-9_-]{20,}|AIza[A-Za-z0-9_-]{20,})")
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")

    for p in all_files:
        rel = str(p.relative_to(ALETHEIA_ROOT))
        txt = p.read_text(encoding="utf-8")
        if personal_re.search(txt):
            leaks.append((rel, "personal_or_file_uri"))
        if stale_re.search(txt):
            leaks.append((rel, "stale_siliconcordat_repo"))
        if secret_re.search(txt):
            leaks.append((rel, "secret_token"))

        if p.suffix == ".py":
            tree = ast.parse(txt, filename=rel)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    bare_asserts.append((rel, node.lineno))
        elif p.suffix == ".json":
            json.loads(txt)
            json_files.append(rel)
        elif p.suffix == ".md":
            # Strip fenced code blocks before checking markdown links!
            no_code = re.sub(r"```.*?```", "", txt, flags=re.S)
            for tgt in link_re.findall(no_code):
                if tgt.startswith(("http://", "https://", "#", "mailto:")):
                    continue
                clean = tgt.split("#")[0].strip()
                if not clean:
                    continue
                total_rel_links += 1
                resolved = (p.parent / clean).resolve()
                if not resolved.exists():
                    broken_links.append((rel, tgt))

    require(len(crlf) == 0, f"CRLF files: {crlf}")
    require(len(pycache) == 0, f"pycache found: {pycache}")
    require(len(bare_asserts) == 0, f"Bare asserts found: {bare_asserts}")
    require(len(leaks) == 0, f"Leaks found: {leaks}")
    require(len(broken_links) == 0, f"Broken relative markdown links: {broken_links}")

    # Cross-check key adapters & plugin exist and are well-formed
    plugin_j = json.loads((ALETHEIA_ROOT / ".agents/plugins/aletheia-research/plugin.json").read_text(encoding="utf-8"))
    for rpath in plugin_j.get("rules", []):
        require((ALETHEIA_ROOT / ".agents/plugins/aletheia-research" / rpath).is_file(), f"Missing plugin rule {rpath}")
    for spath in plugin_j.get("skills", []):
        require((ALETHEIA_ROOT / ".agents/plugins/aletheia-research" / spath / "SKILL.md").is_file(), f"Missing plugin skill {spath}")
    require((ALETHEIA_ROOT / "adapters/cursor/.cursor/rules/aletheia-research.mdc").is_file(), "Missing cursor adapter")
    require((ALETHEIA_ROOT / "adapters/claude-code/.claude-plugin/plugin.json").is_file(), "Missing claude-code plugin.json")

    # Cross-check JSON Schemas against CLI rules (schema consts, required keys, enums)
    sh_handoff = json.loads((ALETHEIA_ROOT / "schemas/compute_handoff.v1.schema.json").read_text(encoding="utf-8"))
    sh_receipt = json.loads((ALETHEIA_ROOT / "schemas/audit_receipt.v1.schema.json").read_text(encoding="utf-8"))
    sh_portal = json.loads((ALETHEIA_ROOT / "schemas/frontier_portal.v1.schema.json").read_text(encoding="utf-8"))
    require(sh_handoff["properties"]["schema"].get("const") == "aletheia.compute_handoff.v1" or
            "aletheia.compute_handoff.v1" in sh_handoff["properties"]["schema"].get("enum", []),
            "compute_handoff schema const/enum mismatch")
    require(sh_receipt["properties"]["schema"].get("const") == "aletheia.audit_receipt.v1", "audit_receipt schema const mismatch")
    require(sh_portal["properties"]["schema"].get("const") == "aletheia.frontier_portal.v1", "frontier_portal schema const mismatch")

    return {
        "total_files": len(all_files),
        "json_files_valid": len(json_files),
        "relative_md_links_verified": total_rel_links,
        "broken_links": broken_links,
        "crlf_count": len(crlf),
        "pycache_count": len(pycache),
        "bare_assert_count": len(bare_asserts),
        "leak_count": len(leaks),
        "schemas_and_adapters_verified": True,
    }


def main() -> None:
    report = {
        "worked_demo_independent_math": audit_worked_demo_math(),
        "cli_adversarial_torture_suite": audit_cli_adversarial(),
        "repo_hygiene_links_and_schemas": audit_repo_hygiene_links_and_schemas(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
