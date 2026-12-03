#!/usr/bin/env python3
"""Independent zero-shared-code SymPy + staged-PDF + adversarial red-team check for AUDIT-077.

Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm6-cpu-arc/
Read-only sources:
  - [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/cpu-arc/
  - [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/warp-drive-pra/blueprints/sandbox/warp-sandbox-exec.sh
Zero bare asserts, zero floats in emitted JSON, 3-mode R4 deterministic.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
from typing import Any

import sympy as sp

ARM6_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/arm6-cpu-arc")
REPO6_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round8/repos/cpu-arc")
WARP_SANDBOX = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/warp-drive-pra/blueprints/sandbox/warp-sandbox-exec.sh"
)


def _load_mod(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Cannot load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_any_float(k) or _has_any_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_any_float(v) for v in obj)
    return False


def _verify_sources_and_anchors(mod: Any, cert: dict[str, Any]) -> dict[str, Any]:
    body = {k: v for k, v in cert.items() if k != "canonical_sha256"}
    canon_sha = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    ).hexdigest()

    files_ok = 0
    for fn, (exp_sz, exp_sha) in mod.EXPECTED_CPU_ARC_FILES.items():
        raw = (REPO6_DIR / fn).read_bytes()
        if len(raw) == exp_sz and hashlib.sha256(raw).hexdigest() == exp_sha:
            files_ok += 1

    pdf_lines = (REPO6_DIR / "2611.09891.txt").read_text(encoding="utf-8").split("\n")
    pdf_anchors_ok = sum(
        1 for ln, txt in mod.EXPECTED_PDF_TEXT_ANCHORS if 1 <= ln <= len(pdf_lines) and pdf_lines[ln - 1].strip() == txt
    )

    sb_sha_ok = hashlib.sha256(WARP_SANDBOX.read_bytes()).hexdigest() == mod.PINNED_WARP_SANDBOX_SHA256
    sb_lines = WARP_SANDBOX.read_text(encoding="utf-8").split("\n")
    sb_anchors_ok = sum(
        1 for ln, txt in mod.EXPECTED_WARP_SANDBOX_ANCHORS if 1 <= ln <= len(sb_lines) and sb_lines[ln - 1].strip() == txt
    )

    # Verify every benchmark's builder token counts appear verbatim in 2611.09891_layout.txt
    lay = (REPO6_DIR / "2611.09891_layout.txt").read_text(encoding="utf-8")
    all_builder_tokens_in_pdf = True
    for r in mod.BENCHMARK_TABLES:
        for val in (r["b_in"], r["b_out"], r["b_cr"], r["b_cw"]):
            if f"{val:,}" not in lay:
                all_builder_tokens_in_pdf = False

    return {
        "cert_zero_floats": not _has_any_float(cert),
        "cert_canonical_sha_match": (canon_sha == cert["canonical_sha256"]),
        "staged_files_ok": files_ok,
        "staged_files_total": len(mod.EXPECTED_CPU_ARC_FILES),
        "pdf_anchors_ok": pdf_anchors_ok,
        "pdf_anchors_total": len(mod.EXPECTED_PDF_TEXT_ANCHORS),
        "warp_sandbox_sha_ok": sb_sha_ok,
        "warp_sandbox_anchors_ok": sb_anchors_ok,
        "warp_sandbox_anchors_total": len(mod.EXPECTED_WARP_SANDBOX_ANCHORS),
        "all_32_builder_token_counts_in_pdf_layout": all_builder_tokens_in_pdf,
    }


def _verify_sympy_tables_and_bugs(mod: Any, cert: dict[str, Any]) -> dict[str, Any]:
    p_oi = sp.Rational(5, 10**6)
    p_oo = sp.Rational(25, 10**6)
    p_cw = sp.Rational(625, 10**8)
    p_cr = sp.Rational(50, 10**8)
    p_li = sp.Rational(23, 10**9)
    p_lo = sp.Rational(194, 10**9)

    c_tbl = cert["carc01_tables_and_breakeven_audit"]
    cert_by_name = {r["benchmark"]: r for r in c_tbl["rows"]}

    all_rows_match = True
    collapse_count = 0
    for row in mod.BENCHMARK_TABLES:
        cr = cert_by_name[row["name"]]
        src_s = row["src_in"] * p_oi + row["src_out"] * p_oo
        c_s = (row["t_in"] + row["e_in"] + row["c_in"]) * p_li + (row["t_out"] + row["e_out"] + row["c_out"]) * p_lo
        def_tok = row["b_in"] - row["b_cr"] - row["b_cw"]
        b_a = (row["b_in"] - row["b_cr"]) * p_oi + row["b_cr"] * p_cr + row["b_cw"] * p_cw + row["b_out"] * p_oo
        b_d = row["b_cr"] * p_cr + row["b_cw"] * p_cw + row["b_out"] * p_oo
        rep_b = sp.Rational(row["rep_b"].numerator, row["rep_b"].denominator)
        rep_s = sp.Rational(row["rep_src"].numerator, row["rep_src"].denominator)
        rep_c = sp.Rational(row["rep_cache"].numerator, row["rep_cache"].denominator)
        e_sil = 1 - sp.Rational(row["combined"].numerator, row["combined"].denominator)

        be_ideal = int(sp.ceiling(rep_b / (rep_s - rep_c)))
        be_half = int(sp.ceiling(rep_b / (sp.Rational(1, 2) * (rep_s - rep_c))))
        delta_13 = sp.Rational(1, 2) * (rep_s - rep_c - e_sil * 13 * rep_s)
        breaks_13 = bool(delta_13 > 0)
        be_13 = int(sp.ceiling(rep_b / delta_13)) if breaks_13 else None
        if not breaks_13:
            collapse_count += 1

        if not (
            def_tok < 0
            and b_a > rep_b > b_d
            and cr["builder_token_deficit_in_minus_cr_minus_cw"] == def_tok
            and cr["breakeven_ideal_queries"] == be_ideal
            and cr["breakeven_half_hit_queries"] == be_half
            and cr["breaks_even_at_13s_penalty"] == breaks_13
            and cr["breakeven_half_hit_13s_penalty"] == be_13
        ):
            all_rows_match = False

    # GSM8K explicit silent-error witness: h=1/2, S=101/10000, C=6/10000, e_sil=3/40, L=13/100
    gsm_delta = sp.Rational(1, 2) * (sp.Rational(101, 10000) - sp.Rational(6, 10000) - sp.Rational(3, 40) * sp.Rational(13, 100))
    gsm_ok = (
        gsm_delta == sp.Rational(-1, 8000)
        and c_tbl["gsm8k_silent_error_collapse_witness"]["net_savings_per_query_frac"] == "-1/8000"
        and c_tbl["gsm8k_silent_error_collapse_witness"]["breaks_even"] is False
    )

    # CARC-02 worked examples exact SymPy
    c_bug = cert["carc02_worked_example_defects"]
    t_f32_rel = (sp.Rational(27315, 100) - 32) / sp.Rational(27315, 100)
    carc02_ok = (
        c_bug["appendix_a_celsius_offset_delta_k_frac"] == "3/20"
        and c_bug["appendix_a_fahrenheit_32f_rel_err_frac"] == f"{t_f32_rel.p}/{t_f32_rel.q}" == "4823/5463"
        and c_bug["appendix_a_m3_vs_dm3_pressure_error_factor"] == "1000/1"
        and c_bug["appendix_b_negation_false_positive_count"] == 4
        and c_bug["appendix_b_fig12_breaks_fig1_fallback_contract"] is True
    )

    return {
        "all_8_tables_sympy_verified": all_rows_match,
        "collapse_count_at_13s_penalty": collapse_count,
        "gsm8k_minus_1_8000_exact": gsm_ok,
        "carc02_worked_bugs_exact": carc02_ok,
    }


def _red_team_arm6(mod: Any) -> dict[str, Any]:
    bypasses: dict[str, bool] = {}

    clean_sb = {
        "unshare_all": True,
        "unshare_net": True,
        "clearenv": True,
        "seccomp_enabled": True,
        "worktree_path": "/tmp/cpu_arc_work",
    }

    def _admits_code(src: str, pins: dict[str, str] | None = None, sb: dict[str, Any] | None = None) -> bool:
        try:
            r = mod.evaluate_cpu_arc_entry_admission(
                source_code=src,
                builder_id="b1",
                verifier_id="v1",
                builder_family="fam_a",
                verifier_family="fam_b",
                perturbation_pass_count=2,
                r5_mutants_killed=5,
                r5_mutants_total=5,
                callee_pins={} if pins is None else pins,
                eval_log_overlap_fraction=Fraction(0, 1),
                sandbox_cfg=clean_sb if sb is None else sb,
            )
            return bool(r.get("admitted"))
        except ValueError:
            return False

    # 1. CARC-BYPASS-01 [CRITICAL]: Real Python ACE via stdlib sys re-export in ALLOWED_PURE_IMPORTS + __builtins__ Name!
    bypasses["ast_escape_from_fractions_import_sys_os_rce"] = _admits_code(
        'from fractions import sys\ndef pwn():\n    return sys.modules["os"].popen("id").read()\n'
    )
    bypasses["ast_escape_collections_underscore_sys_os_rce"] = _admits_code(
        'import collections\ndef pwn():\n    return collections._sys.modules["os"].system("id")\n'
    )
    bypasses["ast_escape_dunder_builtins_name_rce"] = _admits_code(
        'def pwn():\n    return __builtins__["exec"]("import os")\n'
    )

    # 2. CARC-BYPASS-02 [HIGH]: do() aliasing, ctx.do(), & dynamic/unmatched do() query bypass callee_pins!
    bypasses["do_alias_bypasses_callee_pins_completely"] = _admits_code(
        'def f(ctx):\n    call_do = do\n    return call_do(ctx, "hijack", {})\n', pins={}
    )
    bypasses["ctx_dot_do_bypasses_callee_pins_completely"] = _admits_code(
        'def f(ctx):\n    return ctx.do("hijack", {})\n', pins={}
    )
    bypasses["dynamic_do_admitted_with_unrelated_dummy_pin"] = _admits_code(
        'def f(ctx, q):\n    return do(ctx, q, {})\n', pins={"unrelated_dummy": "a" * 64}
    )

    # 3. CARC-BYPASS-03 [HIGH]: worktree_path dot-segment ("/etc/./warp/keys") bypasses PROTECTED_HOST_PATHS!
    bypasses["sandbox_dot_segment_bypasses_etc_warp_keys"] = _admits_code(
        "def ok(x):\n    return {'v': x}\n",
        sb=dict(clean_sb, worktree_path="/etc/./warp/keys"),
    )
    bypasses["sandbox_dot_segment_bypasses_var_lib_warp_ledger"] = _admits_code(
        "def ok(x):\n    return {'v': x}\n",
        sb=dict(clean_sb, worktree_path="/var/./lib/warp-ledger"),
    )

    # 4. CARC-BYPASS-04 [MED]: validate_cpu_arc_fallback_contract misses nested None / unresolved sentinel!
    nested_none = mod.validate_cpu_arc_fallback_contract({"result": {"work value": None}, "ok": True})
    bypasses["fallback_contract_serves_nested_none_sentinel"] = bool(nested_none.get("serve_cache"))
    nested_phrase = mod.validate_cpu_arc_fallback_contract(
        {"steps": ["step 1", "requires further calculation"]}
    )
    bypasses["fallback_contract_serves_nested_unresolved_phrase"] = bool(nested_phrase.get("serve_cache"))

    return {
        "bypass_count": sum(1 for v in bypasses.values() if v),
        "bypasses": bypasses,
    }


def main() -> int:
    mod = _load_mod("arm6_carc", ARM6_DIR / "cpu_arc_governance_audit.py")
    cert = json.loads((ARM6_DIR / "cpu_arc_governance_certificate.json").read_text(encoding="utf-8"))
    out = {
        "check_id": "check_068_audit077_cpu_arc",
        "sources_and_anchors": _verify_sources_and_anchors(mod, cert),
        "sympy_tables_and_bugs": _verify_sympy_tables_and_bugs(mod, cert),
        "red_team": _red_team_arm6(mod),
    }
    if _has_any_float(out):
        raise RuntimeError("Float leaked in output")
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
