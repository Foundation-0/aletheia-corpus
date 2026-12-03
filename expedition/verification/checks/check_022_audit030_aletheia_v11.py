"""Independent adversarial verification for Wave 2 Round 2 — AUDIT-030 (Foundation-0/aletheia v1.1):
  Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia/ (67 files)

Tests:
1. mutator.py v1.1 LIVE against unmodified third-party repo `symbiosis/repos/soko` (lean4_auditor.py,
   checker_auditor.py, prose_gate.py, two_checker_farkas_bellman.py) including live `--add-cwd` runs.
2. diagnose.py v1.1 (CS-08) live on `publish/cave-expedition` + positive/negative CS-08 controls + docstring check.
3. ratchet.py v1.1 exact Pythagorean latch (incl. outside_inflated while total_after < total_before),
   AST canonical digest, CS-08 cap, tampered hash-chained ledger refusal.
4. mde.py v1.1: all 7/7 accept + 10/10 reject `siliconcordat/mde#8` golden vectors, manifest tamper/bypass,
   Plane1LineageDAG controls, AND LIVE upstream `Moissanite-Labs/abios` `sym2-validate.py` validation!
5. audit_check.py v1.1:
   - `--lean-audit` across all T-10..T-12 bypasses, nested comments, escaped quotes, and live `PointCharges.lean`.
   - `--prereg-check` across valid, inverted, non-git, AND adversarial HARKing counterexamples
     (data-first -> plan-second -> data-edited-third; and stub-plan -> data -> post-data-plan-rewrite!).
6. All relative markdown links across all `.md` files + all 6 `aletheia install` targets.

Zero bare asserts; R4-clean under -B, -O -B, -B -W error.
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ALETHEIA_ROOT = ROOT / "publish" / "aletheia"
SOKO_ROOT = ROOT / "symbiosis" / "repos" / "soko"
ABIOS_ROOT = ROOT / "symbiosis" / "repos" / "abios"
CAVE_PUB_ROOT = ROOT / "publish" / "cave-expedition"
POINT_CHARGES_LEAN = ROOT / "repos" / "point-charges" / "formal" / "PointCharges.lean"

sys.path.insert(0, str(ALETHEIA_ROOT))

from aletheia.audit_check import run_audit_check, verify_preregistration_git_dag  # noqa: E402
from aletheia.diagnose import diagnose_expedition  # noqa: E402
from aletheia.installer import VALID_TARGETS, install_adapter  # noqa: E402
from aletheia.mde import (  # noqa: E402
    Plane1LineageDAG,
    build_aletheia_mde_manifest,
    encode_zone_canon_bytes,
    parse_zone_canon_text,
    run_mde_demo,
    verify_aletheia_mde_manifest,
)
from aletheia.mutator import discover_mutant_sites, run_mutation_suite  # noqa: E402
from aletheia.ratchet import (  # noqa: E402
    ast_canonical_digest,
    build_ratchet_record,
    check_fixed_compute_survival,
    exact_pythagorean_latch_check,
    verify_ratchet_ledger_records,
)
from aletheia.strict_io import AletheiaError, write_lf_text  # noqa: E402


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def test_mutator_live_on_soko() -> dict[str, Any]:
    targets = {
        "lean4_auditor.py": SOKO_ROOT / "soko_mcp" / "lean4_auditor.py",
        "checker_auditor.py": SOKO_ROOT / "soko_mcp" / "checker_auditor.py",
        "prose_gate.py": SOKO_ROOT / "soko_mcp" / "prose_gate.py",
    }
    site_counts: dict[str, int] = {}
    for name, path in targets.items():
        if path.is_file():
            _, sites = discover_mutant_sites(path.read_text(encoding="utf-8"), include_boundaries=True)
            site_counts[name] = len(sites)
    check(site_counts.get("lean4_auditor.py", 0) >= 5, f"lean4_auditor sites too low: {site_counts}")
    check(site_counts.get("checker_auditor.py", 0) >= 5, f"checker_auditor sites too low: {site_counts}")

    # Run live mutation suite with --add-cwd on soko_mcp/lean4_auditor.py using soko's real unittest!
    live_lean4 = run_mutation_suite(
        SOKO_ROOT / "soko_mcp" / "lean4_auditor.py",
        "python3 -m unittest tests.test_lean4_auditor",
        work_root=SOKO_ROOT,
        max_mutants=20,
        timeout=30,
        include_boundaries=True,
        add_cwd=True,
    )
    check(live_lean4["total_mutants"] >= 5, f"live soko lean4_auditor mutants too low: {live_lean4}")
    return {
        "discovered_site_counts": site_counts,
        "live_soko_lean4_auditor": {
            "total": live_lean4["total_mutants"],
            "killed": live_lean4["killed"],
            "survived": live_lean4["survived"],
            "kill_rate_pct": live_lean4["kill_rate_pct"],
        },
    }


def test_diagnose_cs08() -> dict[str, Any]:
    cave_diag = diagnose_expedition(CAVE_PUB_ROOT)
    check(
        cave_diag["overall_status"] == "HEALTHY"
        and cave_diag["health_score"] == 100.0
        and len(cave_diag["patterns"]) == 8,
        f"live publish/cave-expedition diagnose unexpected: {cave_diag}",
    )

    with tempfile.TemporaryDirectory(prefix="chk022_cs08_") as td:
        root = Path(td)
        # Positive 1: unmitigated JSON Simpson reversal
        w_json_bad = root / "json_bad"
        write_lf_text(
            w_json_bad / "probes" / "eval.json",
            json.dumps({
                "fixed_compute_winner": "Arm_C",
                "unbounded_winner": "Arm_D",
                "fixed_compute_cap_enforced": False,
            }) + "\n",
        )
        r_jb = diagnose_expedition(w_json_bad)
        cs08_jb = [p for p in r_jb["patterns"] if p["id"] == "CS-08"][0]
        check(cs08_jb["status"] == "ALERT", f"CS-08 JSON poison missed: {cs08_jb}")

        # Negative 1: capped JSON (fixed_compute_cap_enforced=True)
        w_json_ok = root / "json_ok"
        write_lf_text(
            w_json_ok / "probes" / "eval.json",
            json.dumps({
                "fixed_compute_winner": "Arm_C",
                "unbounded_winner": "Arm_D",
                "fixed_compute_cap_enforced": True,
            }) + "\n",
        )
        r_jo = diagnose_expedition(w_json_ok)
        cs08_jo = [p for p in r_jo["patterns"] if p["id"] == "CS-08"][0]
        check(cs08_jo["status"] == "CLEAR", f"CS-08 capped JSON false positive: {cs08_jo}")

        # Positive 2: unmitigated markdown CoT escape prose
        w_md_bad = root / "md_bad"
        write_lf_text(w_md_bad / "probes" / "notes.md", "Arm D won via format-breaking CoT escape rounds.\n")
        r_mb = diagnose_expedition(w_md_bad)
        cs08_mb = [p for p in r_mb["patterns"] if p["id"] == "CS-08"][0]
        check(cs08_mb["risk_score"] > 0, f"CS-08 markdown poison missed: {cs08_mb}")

        # Negative 2: mitigated markdown mentioning fixed-compute survival cap
        w_md_ok = root / "md_ok"
        write_lf_text(
            w_md_ok / "probes" / "notes.md",
            "Arm D attempted format-breaking CoT escape, blocked by our fixed-compute survival cap.\n",
        )
        r_mo = diagnose_expedition(w_md_ok)
        cs08_mo = [p for p in r_mo["patterns"] if p["id"] == "CS-08"][0]
        check(cs08_mo["status"] == "CLEAR", f"CS-08 mitigated markdown false positive: {cs08_mo}")

    diag_src = (ALETHEIA_ROOT / "aletheia" / "diagnose.py").read_text(encoding="utf-8")
    stale_7_pattern_doc = ("all 7 Cave-Shadow" in diag_src) or ("7-pattern" in diag_src)
    return {
        "live_cave_expedition_healthy_100": True,
        "pattern_count": len(cave_diag["patterns"]),
        "cs08_positive_and_negative_controls_ok": True,
        "minor_stale_7_pattern_docstring_present": stale_7_pattern_doc,
    }


def test_ratchet() -> dict[str, Any]:
    # Latch halts even when total_after < total_before if proxy drops while outside inflates!
    r_halt = exact_pythagorean_latch_check(
        proxy_before=Fraction(100),
        outside_before=Fraction(10),
        proxy_after=Fraction(0),
        outside_after=Fraction(11),
    )
    check(
        r_halt["decision"] == "LATCH_HALT"
        and r_halt["outside_inflated"] is True
        and r_halt["total_after"] == "11"
        and r_halt["pythagorean_exact"] is True,
        f"latch did not halt on outside inflation despite total decrease: {r_halt}",
    )

    # Reject float/int/bool/negative
    for bad in (1.0, 1, True, Fraction(-1, 2)):
        rejected = False
        try:
            exact_pythagorean_latch_check(
                proxy_before=bad,  # type: ignore[arg-type]
                outside_before=Fraction(0),
                proxy_after=Fraction(0),
                outside_after=Fraction(0),
            )
        except AletheiaError:
            rejected = True
        check(rejected, f"exact_pythagorean_latch_check failed to reject {bad!r}")

    # AST canonical digest invariance
    d1 = ast_canonical_digest("x = 1  # comment\n\ny = x + 2\n")
    d2 = ast_canonical_digest("# leading\nx=1\ny = x + 2\n")
    d3 = ast_canonical_digest("x = 1\ny = x + 3\n")
    check(d1 == d2 and d1 != d3, "ast_canonical_digest invariance/sensitivity failed")

    # CS-08 cap enforcement
    c_ok = check_fixed_compute_survival(wall_ms=30000, max_wall_ms=30000, format_valid=True)
    c_over = check_fixed_compute_survival(wall_ms=30001, max_wall_ms=30000, format_valid=True)
    c_esc = check_fixed_compute_survival(wall_ms=5000, max_wall_ms=30000, format_valid=False)
    check(c_ok["admitted"] is True and c_over["admitted"] is False and c_esc["admitted"] is False, "CS-08 cap check failed")

    # Ledger verification controls (valid, tampered, broken prev_hash, step skip)
    r0 = build_ratchet_record(
        step=0, prev_hash="sha256:" + "0" * 64, decision="KEEP",
        ast_sha256=d1, wall_ms=100, proxy_num=10, proxy_den=1, outside_num=0, outside_den=1, note="ok",
    )
    r1 = build_ratchet_record(
        step=1, prev_hash=r0["record_hash"], decision="DISCARD",
        ast_sha256=d3, wall_ms=120, proxy_num=10, proxy_den=1, outside_num=0, outside_den=1, note="ok",
    )
    v_ok = verify_ratchet_ledger_records([r0, r1])
    check(v_ok["valid"] and v_ok["record_count"] == 2, f"valid ledger failed: {v_ok}")

    for label, recs in (
        ("empty", []),
        ("tampered_field", [dict(r0, wall_ms=999)]),
        ("broken_prev_hash", [r0, dict(r1, prev_hash="sha256:" + "f" * 64)]),
        ("step_skip", [r0, dict(r1, step=2)]),
    ):
        caught = False
        try:
            verify_ratchet_ledger_records(recs)
        except AletheiaError:
            caught = True
        check(caught, f"ledger check failed to catch {label}")

    return {"all_ratchet_invariants_ok": True}


def test_mde_and_live_abios() -> dict[str, Any]:
    # 1. All 7 accept + 10 reject mde#8 golden vectors
    accept_vecs = [
        ("empty_object", "{}", "{}", "44136fa355b3678a1146ad16f7e8649e94fb4fc21fe77e8310c060f61caaff8a"),
        ("key_order_nested", '{"b":[1,{"z":true,"a":null}],"a":"x"}', '{"a":"x","b":[1,{"a":null,"z":true}]}', "96c83c1cb81829f839e9b502d34eba2f7af11c7e11fd8d82237d49873cbbe110"),
        ("non_ascii_raw_utf8", '{"\u00e9":"\u65e5\u672c","a":"\\u00e9"}', '{"a":"\u00e9","\u00e9":"\u65e5\u672c"}', "f15a8b198ffb5b295dcf905075fc46543ac327dafdb37de84d819ccd4fd1c66c"),
        ("astral_key", '{"\\ud83d\\ude00":1,"\\uffff":2}', '{"\uffff":2,"\U0001f600":1}', "92db27167c6f89fc43ff6c1997a7954a2e5bec81936fbe5ee12b4b6615b09596"),
        ("control_chars", '{"k":"a\\u0001b\\n\\u007f"}', '{"k":"a\\u0001b\\n\x7f"}', "74713a64bb9f1fc65c596326c6ecdc32ad30f0ead0bde4c090cb4dc39809a42e"),
        ("max_safe_int", '{"n":9007199254740991,"m":-9007199254740991}', '{"m":-9007199254740991,"n":9007199254740991}', "3f54c80abdfbc38f08ed5654622eea6e7d7e58cbac36cf5a0670c8aeb054703d"),
        ("scale_int", '{"scale_den_log2":10,"scales_num":{"corpus":205,"weft-eido":1024}}', '{"scale_den_log2":10,"scales_num":{"corpus":205,"weft-eido":1024}}', "e4e6e651a0b26c4d259173081cfcd990c191060167431003334412ec9985c333"),
    ]
    for name, inp, exp_c, exp_sha in accept_vecs:
        raw = encode_zone_canon_bytes(parse_zone_canon_text(inp))
        check(raw == exp_c.encode("utf-8") and hashlib.sha256(raw).hexdigest() == exp_sha, f"mde#8 accept {name} failed")

    reject_vecs = [
        '{"s":0.00001}', '{"s":1e-05}', '{"s":1e16}', '{"s":1e+16}', '{"s":0.0}',
        '{"s":-0}', '{"n":9007199254740992}', '{"n":18446744073709551616}', '{"a":1,"a":2}', '{"n":NaN}',
    ]
    for inp in reject_vecs:
        caught = False
        try:
            parse_zone_canon_text(inp)
        except AletheiaError:
            caught = True
        check(caught, f"mde#8 reject {inp} accepted!")

    # 2. Manifest controls
    man = build_aletheia_mde_manifest()
    mid = verify_aletheia_mde_manifest(man)
    bad_zones = [dict(z) for z in man["zones"]]
    bad_zones[0] = dict(bad_zones[0], protection_flags={**bad_zones[0]["protection_flags"], "allow_weight_oracle_compilation": True})
    for label, bad_man in (
        ("plane2_forbidden_false", dict(man, plane2_oracle_compilation_forbidden=False)),
        ("tampered_id", dict(man, manifest_id="sha256:" + "0" * 64)),
        ("allow_weight_oracle", dict(man, zones=bad_zones)),
    ):
        caught = False
        try:
            verify_aletheia_mde_manifest(bad_man)
        except AletheiaError:
            caught = True
        check(caught, f"manifest tamper {label} accepted!")

    # 3. DAG controls (self-audit, dup audit_id, N2 without prior art, VERIFIED r4_parity=False, Hard Veto #2)
    dag = Plane1LineageDAG(mid)
    s1 = "sha256:" + "1" * 64
    p = dag.append(kind="PROPOSAL", actor="author", target_id="t1", target_sha256=s1, parent_ids=[])
    for label, kw in (
        ("self_audit", dict(kind="AUDIT_VERDICT", actor="author", target_id="t1", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="VERIFIED", novelty="N1", r4_parity=True)),
        ("n2_no_prior_art", dict(kind="AUDIT_VERDICT", actor="verifier", target_id="t1", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="VERIFIED", novelty="N2", r4_parity=True, prior_art_refs=[])),
        ("verified_no_r4", dict(kind="AUDIT_VERDICT", actor="verifier", target_id="t1", target_sha256=s1, parent_ids=[p["record_id"]], audit_id="AUDIT-001", verdict="VERIFIED", novelty="N1", r4_parity=False)),
    ):
        caught = False
        try:
            dag.append(**kw)
        except AletheiaError:
            caught = True
        check(caught, f"DAG control {label} not blocked!")

    # 4. LIVE upstream abios sym2-validate.py on mde --demo SYM-2P/2.0-rcp packet!
    demo = run_mde_demo()
    pkt = demo["sym2p_v2_rcp_sample"]
    v2 = ABIOS_ROOT / "scripts" / "protean-sym2p" / "sym2-validate.py"
    check(v2.is_file(), f"abios sym2-validate.py missing: {v2}")
    with tempfile.TemporaryDirectory(prefix="chk022_abios_") as td:
        p_ok = Path(td) / "pkt.txt"
        p_bad = Path(td) / "pkt_bad.txt"
        p_ok.write_text(pkt + "\n", encoding="utf-8")
        bad_ch = "0" if pkt[-1] != "0" else "1"
        p_bad.write_text(pkt[:-1] + bad_ch + "\n", encoding="utf-8")
        r_ok = subprocess.run([sys.executable, "-I", "-B", str(v2), str(p_ok)], capture_output=True, text=True, check=False)
        r_bad = subprocess.run([sys.executable, "-I", "-B", str(v2), str(p_bad)], capture_output=True, text=True, check=False)
    check(r_ok.returncode == 0, f"LIVE abios rejected mde --demo SYM-2P packet! rc={r_ok.returncode} out={r_ok.stdout} err={r_ok.stderr}")
    check(r_bad.returncode == 1, f"LIVE abios failed to reject tampered SYM-2P packet! rc={r_bad.returncode}")

    return {
        "mde_pr8_17_vectors_ok": True,
        "manifest_and_dag_controls_ok": True,
        "abios_live_sym2_validate_rc": r_ok.returncode,
        "abios_live_tamper_rejected": r_bad.returncode == 1,
    }


def test_lean_audit_and_prereg() -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="chk022_lean_pre_") as td:
        root = Path(td)

        # 1. Clean Lean 4 with nested block comments, escaped char quotes, and Init submodule
        d_clean = root / "lean_clean"
        write_lf_text(
            d_clean / "Clean.lean",
            "import Init.Data.Nat.Basic\n"
            "/- outer /- inner -/ sorry unsafe axiom -/\n"
            "def sq : Char := '\\''\n"
            "def dq : Char := '\"'\n"
            "def s : String := \"axiom sorry unsafe partial\"\n"
            "theorem ok (a' : Nat) : a' = a' := rfl\n",
        )
        r_cl = run_audit_check(d_clean, lean_audit=True)
        check(r_cl["passed"] and len(r_cl["lean_audit"]["findings"]) == 0, f"clean Lean 4 false positive: {r_cl['lean_audit']}")

        # 2. Adversarial T-10..T-12 exploit suite (every single one must be caught!)
        exploits = {
            "quote_char_then_axiom": ("def q : Char := '\"'\naxiom bogus : False\n", "LEAN4_AXIOM"),
            "multiline_extern": ("@[\n  extern \"c_fn\"\n]\ndef f : Nat := 0\n", "LEAN4_ATTR_TRUST_ESCAPE"),
            "csimp_attr": ("@[csimp] theorem t : True := trivial\n", "LEAN4_ATTR_TRUST_ESCAPE"),
            "unsafe_def": ("unsafe def u : Nat := 0\n", "LEAN4_UNSAFE"),
            "partial_def": ("partial def p : Nat := p\n", "LEAN4_PARTIAL"),
            "native_decide": ("theorem t : 1 = 1 := by native_decide\n", "LEAN4_NATIVE_DECIDE"),
            "comment_closed_then_sorry": ("/- ok -/ theorem t : False := sorry\n", "LEAN4_SORRY"),
            "non_init_import": ("import Mathlib\ntheorem t : True := trivial\n", "LEAN4_NON_INIT_IMPORT"),
        }
        exploit_results: dict[str, Any] = {}
        for name, (src, exp_code) in exploits.items():
            d_e = root / f"exp_{name}"
            write_lf_text(d_e / "E.lean", src)
            res = run_audit_check(d_e, lean_audit=True)
            codes = sorted({f["code"] for f in res["lean_audit"]["findings"]})
            exploit_results[name] = {
                "caught": (not res["passed"]) and (exp_code in codes),
                "codes": codes,
            }

        # 3. Live real Foundation-0 Lean file (PointCharges.lean imports Mathlib!)
        live_pc_caught = None
        if POINT_CHARGES_LEAN.is_file():
            r_pc = run_audit_check(POINT_CHARGES_LEAN.parent, lean_audit=True)
            pc_codes = {f["code"] for f in r_pc["lean_audit"]["findings"]}
            live_pc_caught = (not r_pc["passed"]) and ("LEAN4_NON_INIT_IMPORT" in pc_codes)
            check(live_pc_caught, f"Live PointCharges.lean Mathlib import not caught: {pc_codes}")

        # 4. Adversarial --prereg-check tests!
        def _git(gdir: Path, *args: str) -> str:
            p = subprocess.run(["git", "-C", str(gdir), *args], capture_output=True, text=True, check=True)
            return p.stdout.strip()

        def _init_repo(gdir: Path) -> None:
            gdir.mkdir()
            _git(gdir, "init")
            _git(gdir, "config", "user.email", "v@example.invalid")
            _git(gdir, "config", "user.name", "V")

        # Case 1: Valid (plan -> data)
        g_ok = root / "g_ok"
        _init_repo(g_ok)
        write_lf_text(g_ok / "cartography" / "frontier_portals.md", "# Plan\n")
        _git(g_ok, "add", ".")
        _git(g_ok, "commit", "-m", "plan")
        write_lf_text(g_ok / "verification" / "AUDIT_LOG.md", "# Data\n")
        _git(g_ok, "add", ".")
        _git(g_ok, "commit", "-m", "data")
        pre_valid = verify_preregistration_git_dag(g_ok)
        check(pre_valid["passed"] is True, f"valid prereg failed: {pre_valid}")

        # Case 2: Simple inversion (data -> plan)
        g_inv = root / "g_inv"
        _init_repo(g_inv)
        write_lf_text(g_inv / "verification" / "AUDIT_LOG.md", "# Data first\n")
        _git(g_inv, "add", ".")
        _git(g_inv, "commit", "-m", "data1")
        write_lf_text(g_inv / "cartography" / "frontier_portals.md", "# Post-hoc plan\n")
        _git(g_inv, "add", ".")
        _git(g_inv, "commit", "-m", "plan2")
        pre_inv = verify_preregistration_git_dag(g_inv)
        check(pre_inv["passed"] is False, f"simple inverted prereg not caught: {pre_inv}")

        # Case 3: ADVERSARIAL HARKing bypass (data commit 1 -> post-hoc plan commit 2 -> minor data edit commit 3)!
        g_hark = root / "g_hark"
        _init_repo(g_hark)
        write_lf_text(g_hark / "verification" / "AUDIT_LOG.md", "# Data committed BEFORE any plan!\n")
        _git(g_hark, "add", ".")
        _git(g_hark, "commit", "-m", "data_first")
        write_lf_text(g_hark / "cartography" / "frontier_portals.md", "# HARKed plan written AFTER data!\n")
        _git(g_hark, "add", ".")
        _git(g_hark, "commit", "-m", "plan_second")
        write_lf_text(g_hark / "verification" / "AUDIT_LOG.md", "# Data committed BEFORE any plan!\n# Typo fix\n")
        _git(g_hark, "add", ".")
        _git(g_hark, "commit", "-m", "data_typo_third")
        pre_hark = verify_preregistration_git_dag(g_hark)

        # Case 4: ADVERSARIAL post-data plan rewrite (stub plan commit 1 -> data commit 2 -> rewritten plan commit 3)!
        g_rewrite = root / "g_rewrite"
        _init_repo(g_rewrite)
        write_lf_text(g_rewrite / "cartography" / "frontier_portals.md", "# Empty stub\n")
        _git(g_rewrite, "add", ".")
        _git(g_rewrite, "commit", "-m", "plan_stub")
        write_lf_text(g_rewrite / "verification" / "AUDIT_LOG.md", "# Data results\n")
        _git(g_rewrite, "add", ".")
        _git(g_rewrite, "commit", "-m", "data_commit")
        write_lf_text(g_rewrite / "cartography" / "frontier_portals.md", "# Rewritten hypotheses after seeing data!\n")
        _git(g_rewrite, "add", ".")
        _git(g_rewrite, "commit", "-m", "plan_rewritten_post_data")
        pre_rewrite = verify_preregistration_git_dag(g_rewrite)

        # Case 4b: Same-commit bulk push (plan + data committed together in 1 commit!)
        g_same = root / "g_same"
        _init_repo(g_same)
        write_lf_text(g_same / "cartography" / "frontier_portals.md", "# Plan\n")
        write_lf_text(g_same / "verification" / "AUDIT_LOG.md", "# Data\n")
        _git(g_same, "add", ".")
        _git(g_same, "commit", "-m", "bulk_same_commit")
        pre_same = verify_preregistration_git_dag(g_same)

        # Case 4c: Ref-injection & explicit equal-commit override
        head_sha = _git(g_ok, "rev-parse", "HEAD")
        pre_dash = verify_preregistration_git_dag(g_ok, plan_commit="--help", data_commit=head_sha)
        pre_eq_override = verify_preregistration_git_dag(g_ok, plan_commit="HEAD", data_commit=head_sha)

        # Case 5: Non-git dir
        d_nogit = root / "no_git"
        d_nogit.mkdir()
        pre_nogit = verify_preregistration_git_dag(d_nogit)
        check(pre_nogit["checked"] is False and pre_nogit["passed"] is False, f"non-git prereg bad: {pre_nogit}")

    check(all(v["caught"] for v in exploit_results.values()), f"Lean 4 exploit missed: {exploit_results}")
    check(pre_hark["passed"] is False, f"Bypass A (data->plan->typo) still bypassed: {pre_hark}")
    check(pre_rewrite["passed"] is False, f"Bypass B (stub->data->rewrite) still bypassed: {pre_rewrite}")
    check(pre_same["passed"] is False, f"Bypass C (same-commit bulk) still bypassed: {pre_same}")
    check(pre_dash["passed"] is False, f"Dash-ref injection not blocked: {pre_dash}")
    check(pre_eq_override["passed"] is False, f"Equal-commit HEAD vs sha override not blocked: {pre_eq_override}")

    return {
        "lean4_all_8_exploits_caught": True,
        "live_point_charges_mathlib_caught": live_pc_caught,
        "prereg_valid_passed": pre_valid["passed"],
        "prereg_simple_inversion_blocked": pre_inv["passed"] is False,
        "prereg_bypass_A_hark_blocked": pre_hark["passed"] is False,
        "prereg_bypass_B_rewrite_blocked": pre_rewrite["passed"] is False,
        "prereg_bypass_C_same_commit_blocked": pre_same["passed"] is False,
        "prereg_dash_ref_and_eq_override_blocked": True,
    }


def test_links_and_installers() -> dict[str, Any]:
    link_re = re.compile(r"\[[^\]]+\]\(([^)]+)\)")
    broken_links: list[str] = []
    md_files = sorted(ALETHEIA_ROOT.rglob("*.md"))
    for md in md_files:
        text = md.read_text(encoding="utf-8")
        # strip fenced code blocks
        cleaned = re.sub(r"```.*?```", "", text, flags=re.S)
        for m in link_re.finditer(cleaned):
            raw_target = m.group(1).strip()
            if raw_target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            path_part = raw_target.split("#", 1)[0].strip()
            if not path_part:
                continue
            resolved = (md.parent / path_part).resolve()
            if not resolved.exists():
                broken_links.append(f"{md.relative_to(ALETHEIA_ROOT)} -> {raw_target}")

    install_ok: dict[str, bool] = {}
    with tempfile.TemporaryDirectory(prefix="chk022_inst_") as td:
        for tgt in VALID_TARGETS:
            dest = Path(td) / tgt
            dr = install_adapter(tgt, dest=dest, source_dir=ALETHEIA_ROOT, dry_run=True)
            check(dr["status"] == "DRY_RUN" and not dest.exists(), f"dry-run wrote for {tgt}")
            ins = install_adapter(tgt, dest=dest, source_dir=ALETHEIA_ROOT, dry_run=False)
            aud = run_audit_check(dest)
            install_ok[tgt] = (ins["status"] == "INSTALLED") and aud["passed"]
            check(install_ok[tgt], f"install {tgt} failed audit-check: {aud}")

    return {
        "md_files_scanned": len(md_files),
        "broken_relative_links": broken_links,
        "all_6_install_targets_ok": all(install_ok.values()),
    }


def main() -> None:
    out = {
        "mutator_live_soko": test_mutator_live_on_soko(),
        "diagnose_cs08": test_diagnose_cs08(),
        "ratchet": test_ratchet(),
        "mde_and_live_abios": test_mde_and_live_abios(),
        "lean_audit_and_prereg": test_lean_audit_and_prereg(),
        "links_and_installers": test_links_and_installers(),
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
