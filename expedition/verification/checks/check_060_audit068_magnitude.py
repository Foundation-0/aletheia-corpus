#!/usr/bin/env python3
"""Independent zero-shared-code verification & adversarial red-team for AUDIT-068.

Target: [REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/arm1-magnitude/
Upstream read-only target: magnitudedev/magnitude @ d89dfffcbb2f27251e99163934c04770b453339c
Zero bare asserts, zero floats in output JSON, 3-mode R4 deterministic.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import sys
from typing import Any

import sympy as sp

ARM1_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/arm1-magnitude")
REPO_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round7/repos/magnitude")
PINNED_COMMIT = "d89dfffcbb2f27251e99163934c04770b453339c"


def _load_arm1_module() -> Any:
    spec = importlib.util.spec_from_file_location(
        "arm1_magnitude_mod", ARM1_DIR / "magnitude_autotune_bridge_audit.py"
    )
    if spec is None or spec.loader is None:
        raise RuntimeError("Failed to create module spec for arm1")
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


def _exact_rust_rounding_cell_width(val: sp.Rational, fmt: str) -> sp.Rational:
    """Exact pure-Q implementation of Rust RoundingCells::width (lattice.rs:448-462).

    For IEEE binary formats (F32, F16, BF16):
      - Half gap below + half gap above on the format's finite representable lattice.
      - At an exact normal power of two 2^e with e > min_normal_exp:
          gap_above = 2^(e - p), gap_below = 2^(e - 1 - p) = gap_above / 2
          => width = (3/4) * 2^(e - p).
      - At 2^min_normal_exp: both gap_above and gap_below equal 2^min_subnormal_exp
          => width = 2^min_subnormal_exp.
      - At non-power-of-2 normal values in (2^e, 2^(e+1)): width = 2^(e - p).
      - At subnormals and zero: width = 2^min_subnormal_exp.
    """
    params = {
        "F32": (23, -126, -149),
        "F16": (10, -14, -24),
        "BF16": (7, -126, -133),
    }
    if fmt not in params:
        raise ValueError(f"Unsupported format {fmt}")
    p, min_norm_exp, min_sub_exp = params[fmt]
    mag = abs(val)
    if mag == 0:
        return sp.Rational(2) ** min_sub_exp
    # Find floor(log2(mag)) exactly via integer bit_length
    num = int(mag.p)
    den = int(mag.q)
    exp = num.bit_length() - den.bit_length()
    pow2 = sp.Rational(2) ** exp
    if mag < pow2:
        exp -= 1
        pow2 = sp.Rational(2) ** exp
    if exp < min_norm_exp:
        return sp.Rational(2) ** min_sub_exp
    ulp_above = sp.Rational(2) ** (exp - p)
    if mag == pow2 and exp > min_norm_exp:
        return sp.Rational(3, 4) * ulp_above
    return ulp_above


def _rust_rms_ratio_sq(
    ref: list[sp.Rational], cand: list[sp.Rational], step_fmt: str
) -> sp.Rational:
    err_sq = sum((c - d) ** 2 for d, c in zip(ref, cand))
    step_pow = sum(_exact_rust_rounding_cell_width(d, step_fmt) ** 2 for d in ref) / sp.Rational(12)
    return sp.simplify(err_sq / step_pow)


def _sympy_ville_exact(n: int, s: int) -> sp.Rational:
    """Independent SymPy Beta-integral derivation of M_n(s) = integral_{1/2}^1 2*(2p)^s*(2(1-p))^(n-s) dp."""
    p = sp.Symbol("p", positive=True)
    integrand = 2 * (2 * p) ** s * (2 * (1 - p)) ** (n - s)
    return sp.Rational(sp.integrate(integrand, (p, sp.Rational(1, 2), 1)))


def _verify_cert_and_anchors(mod: Any) -> dict[str, Any]:
    cert_path = ARM1_DIR / "magnitude_bridge_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    no_floats = not _has_any_float(cert)

    body = dict(cert)
    claimed_sha = body.pop("canonical_sha256")
    recomputed_sha = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    head_raw = (REPO_DIR / ".git" / "HEAD").read_text(encoding="utf-8").strip()
    if head_raw.startswith("ref: "):
        observed_head = (REPO_DIR / ".git" / head_raw[5:]).read_text(encoding="utf-8").strip()
    else:
        observed_head = head_raw

    # Check all 15 declared ANCHOR_SPECS directly
    anchor_checks = []
    for fid, rel_path, line_no, needle in mod.ANCHOR_SPECS:
        lines = (REPO_DIR / rel_path).read_text(encoding="utf-8").splitlines()
        ok = 1 <= line_no <= len(lines) and needle in lines[line_no - 1]
        anchor_checks.append({"id": fid, "ok": ok})

    # Check factual accuracy of MAG-06 weight_lineage.rs tensor selection
    wl_text = (REPO_DIR / "inference/service/models/src/weight_lineage.rs").read_text(encoding="utf-8")
    wl_samples_only_1d_norms = (
        'const SAMPLED_BLOCKS: [&str; 2] = ["blk.0.", "blk.1."];' in wl_text
        and 'const OUTPUT_NORM: &str = "output_norm.weight";' in wl_text
        and 'rest.ends_with("norm") && !rest.contains(\'.\')' in wl_text
        and "tensor.shape.len() == 1" in wl_text
        and "1.0 - correlation(values, other)" in wl_text
    )
    report_text = (ARM1_DIR / "MAGNITUDE_AUTOTUNE_AUDIT_REPORT.md").read_text(encoding="utf-8")
    report_misnames_mag06_tensors = (
        "`blk.0.attn_q`, `blk.1.ffn_gate`, and `output_norm`" in report_text
    )

    # Check lattice.rs exact RoundingCells::width formula
    lattice_text = (REPO_DIR / "inference/seismic/lang/src/lattice.rs").read_text(encoding="utf-8")
    rust_uses_half_below_half_above = (
        "Some(0.5 * below.unwrap_or(inward) + 0.5 * above.unwrap_or(inward))" in lattice_text
    )

    # Check formation.rs crate location vs report citation
    formation_actual_exists = (REPO_DIR / "inference/seismic/runtime/src/formation.rs").is_file()
    formation_report_ambiguous = (
        "`formation.rs:542-559`" in report_text
        and "inference/seismic/runtime/src/formation.rs" not in report_text
    )

    return {
        "cert_zero_floats": no_floats,
        "cert_canonical_sha_match": claimed_sha == recomputed_sha,
        "repo_head_matches_pinned": observed_head == PINNED_COMMIT,
        "declared_anchors_ok": sum(1 for a in anchor_checks if a["ok"]),
        "declared_anchors_total": len(anchor_checks),
        "rust_uses_half_below_half_above_rounding_cells": rust_uses_half_below_half_above,
        "wl_samples_only_1d_norms_and_signed_r": wl_samples_only_1d_norms,
        "report_misnames_mag06_tensors": report_misnames_mag06_tensors,
        "formation_actual_exists": formation_actual_exists,
        "formation_report_ambiguous_path": formation_report_ambiguous,
    }


def _verify_sympy_math(mod: Any) -> dict[str, Any]:
    # 1. MAG-01a: N=4096 at 3/2 (non-power-of-2 -> Rust width == ULP == 1/128)
    ref_1a = [sp.Rational(3, 2)] * 4096
    cand_1a = list(ref_1a)
    cand_1a[0] = sp.Rational(3, 2) + sp.Rational(147, 128)
    mag01a_rust_rsq = _rust_rms_ratio_sq(ref_1a, cand_1a, "BF16")
    mag01a_rel_pct = sp.Rational(147, 128) / sp.Rational(3, 2)

    # 2. MAG-01b: [4096] + [1]*4095 (ALL exact powers of 2!)
    ref_1b = [sp.Rational(4096)] + [sp.Rational(1)] * 4095
    cand_1b = [sp.Rational(4096)] + [sp.Rational(0)] * 4095
    mag01b_rust_rsq = _rust_rms_ratio_sq(ref_1b, cand_1b, "BF16")
    # Also verify non-power-of-2 constructive repair: [6144] + [1]*4095 -> w(6144)=32 exact
    ref_1b_fixed = [sp.Rational(6144)] + [sp.Rational(1)] * 4095
    cand_1b_fixed = [sp.Rational(6144)] + [sp.Rational(0)] * 4095
    mag01b_fixed_rust_rsq = _rust_rms_ratio_sq(ref_1b_fixed, cand_1b_fixed, "BF16")

    # 3. MAG-02: F32 recurrent state at 1.0 perturbed by 16384 F32 ULPs = 1/512
    ref_2 = [sp.Rational(1)] * 8
    cand_2 = [sp.Rational(1) + sp.Rational(1, 512)] * 8
    mag02_rust_act_rsq = _rust_rms_ratio_sq(ref_2, cand_2, "BF16")
    mag02_rust_subj_rsq = _rust_rms_ratio_sq(ref_2, cand_2, "F32")

    # Compare arm1 ieee_rounding_step against exact Rust RoundingCells::width at power of 2
    arm1_step_4096 = mod.ieee_rounding_step(Fraction(4096, 1), "BF16")
    rust_width_4096 = _exact_rust_rounding_cell_width(sp.Rational(4096), "BF16")
    arm1_step_1 = mod.ieee_rounding_step(Fraction(1, 1), "BF16")
    rust_width_1 = _exact_rust_rounding_cell_width(sp.Rational(1), "BF16")

    # Check arm1 ieee_rounding_step vs exact Rust RoundingCells::width across 200 rational test points
    # PLUS exact powers of 2, subnormals, F16 min_normal boundary, and zero!
    rust_width_mismatches = 0
    test_pts: list[tuple[Fraction, str]] = [
        (Fraction(0, 1), "F16"),
        (Fraction(0, 1), "BF16"),
        (Fraction(0, 1), "F32"),
        (Fraction(1, 2**14), "F16"),
        (Fraction(1, 2**13), "F16"),
        (Fraction(1, 2**15), "F16"),
        (Fraction(4096, 1), "BF16"),
        (Fraction(6144, 1), "BF16"),
        (Fraction(1, 1), "BF16"),
        (Fraction(1, 1), "F32"),
        (Fraction(3, 2), "BF16"),
        (Fraction(-8, 1), "BF16"),
    ]
    for num in range(1, 21):
        for den in range(1, 11):
            test_pts.append((Fraction(num, den), "BF16"))
    for fr, fmt in test_pts:
        got = mod.ieee_rounding_step(fr, fmt)
        exp_sp = _exact_rust_rounding_cell_width(sp.Rational(fr.numerator, fr.denominator), fmt)
        if got != Fraction(int(exp_sp.p), int(exp_sp.q)):
            rust_width_mismatches += 1

    # Also verify mod.magnitude_rms_admission now REJECTS [4096]+[1]*4095 and ADMITS [6144]+[1]*4095
    arm1_4096_res = mod.magnitude_rms_admission(
        [Fraction(4096, 1)] + [Fraction(1, 1)] * 4095,
        [Fraction(4096, 1)] + [Fraction(0, 1)] * 4095,
        "BF16",
        "BF16",
        Fraction(8, 1),
        "activation",
    )
    arm1_6144_res = mod.magnitude_rms_admission(
        [Fraction(6144, 1)] + [Fraction(1, 1)] * 4095,
        [Fraction(6144, 1)] + [Fraction(0, 1)] * 4095,
        "BF16",
        "BF16",
        Fraction(8, 1),
        "activation",
    )
    # Check committed cert MAG-01b & MAG-02 values match SymPy
    cert = json.loads((ARM1_DIR / "magnitude_bridge_certificate.json").read_text(encoding="utf-8"))
    cert_1b = cert["proofs"]["mag01b_outlier_masking"]
    cert_2 = cert["proofs"]["mag02_recurrent_step_relaxation"]
    expected_bulk_1b = sp.Rational(4095) / (sp.Rational(4095) * sp.Rational(3, 512) ** 2 / sp.Rational(12))
    cert_math_matches_sympy = (
        cert_1b["legacy_admitted"] is True
        and cert_1b["hardened_admitted"] is False
        and cert_1b["legacy_ratio_sq"] == {"num": int(mag01b_fixed_rust_rsq.p), "den": int(mag01b_fixed_rust_rsq.q)}
        and cert_1b["hardened_bulk_ratio_sq"] == {"num": int(expected_bulk_1b.p), "den": int(expected_bulk_1b.q)}
        and cert_2["legacy_admitted"] is True
        and cert_2["hardened_admitted"] is False
        and cert_2["legacy_ratio_sq"] == {"num": int(mag02_rust_act_rsq.p), "den": int(mag02_rust_act_rsq.q)}
        and cert_2["hardened_bulk_ratio_sq"] == {"num": int(mag02_rust_subj_rsq.p), "den": int(mag02_rust_subj_rsq.q)}
    )

    # 4. MAG-03: Independent SymPy Beta-integral verification of Ville mixture supermartingale
    m6_6 = _sympy_ville_exact(6, 6)
    m7_7 = _sympy_ville_exact(7, 7)
    m8_8 = _sympy_ville_exact(8, 8)
    # Check martingale identity across all (n, s) for 0 <= s <= n <= 8
    martingale_all_hold = True
    for n in range(0, 9):
        for s in range(0, n + 1):
            lhs = (_sympy_ville_exact(n + 1, s) + _sympy_ville_exact(n + 1, s + 1)) / 2
            rhs = _sympy_ville_exact(n, s)
            if lhs != rhs or mod.ville_mixture_ratio(n, s) != Fraction(int(rhs.p), int(rhs.q)):
                martingale_all_hold = False
    fwer_20 = sp.Rational(1) - sp.Rational(19, 20) ** 20

    # 5. MAG-06: Signed correlation vs |r| check
    xs = [Fraction(1, 1), Fraction(2, 1), Fraction(3, 1), Fraction(4, 1)]
    ys_neg = [-x for x in xs]
    arm1_admits_neg_affine = mod.weight_sample_matches(xs, ys_neg)

    return {
        "mag01a_rust_ratio_sq": f"{mag01a_rust_rsq.p}/{mag01a_rust_rsq.q}",
        "mag01a_matches_64827_1024": mag01a_rust_rsq == sp.Rational(64827, 1024),
        "mag01a_rel_pct_exact": f"{mag01a_rel_pct.p}/{mag01a_rel_pct.q}",
        "mag01a_rust_admitted_at_alpha_8": bool(mag01a_rust_rsq <= 64),
        "mag01b_arm1_claimed_ratio_sq": "805109760/16781311",
        "mag01b_actual_rust_ratio_sq": f"{mag01b_rust_rsq.p}/{mag01b_rust_rsq.q}",
        "mag01b_actual_rust_admitted_at_alpha_8": bool(mag01b_rust_rsq <= 64),
        "mag01b_ratio_mismatch_factor": f"{(mag01b_rust_rsq / sp.Rational(805109760, 16781311)).p}/{(mag01b_rust_rsq / sp.Rational(805109760, 16781311)).q}",
        "mag01b_fixed_6144_rust_ratio_sq": f"{mag01b_fixed_rust_rsq.p}/{mag01b_fixed_rust_rsq.q}",
        "mag01b_fixed_6144_rust_admitted_at_alpha_8": bool(mag01b_fixed_rust_rsq <= 64),
        "mag01b_bulk_ratio_sq_sympy": f"{expected_bulk_1b.p}/{expected_bulk_1b.q}",
        "mag02_actual_rust_activation_ratio_sq": f"{mag02_rust_act_rsq.p}/{mag02_rust_act_rsq.q}",
        "mag02_actual_rust_activation_admitted": bool(mag02_rust_act_rsq <= 64),
        "mag02_actual_rust_subject_ratio_sq": f"{mag02_rust_subj_rsq.p}/{mag02_rust_subj_rsq.q}",
        "mag02_actual_rust_subject_admitted": bool(mag02_rust_subj_rsq <= 64),
        "arm1_step_4096_vs_rust_width_4096": [
            f"{arm1_step_4096.numerator}/{arm1_step_4096.denominator}",
            f"{rust_width_4096.p}/{rust_width_4096.q}",
        ],
        "arm1_step_1_vs_rust_width_1": [
            f"{arm1_step_1.numerator}/{arm1_step_1.denominator}",
            f"{rust_width_1.p}/{rust_width_1.q}",
        ],
        "rust_width_mismatches_212_pts": rust_width_mismatches,
        "arm1_4096_now_rejected": not arm1_4096_res["admitted"],
        "arm1_6144_now_admitted": bool(arm1_6144_res["admitted"]),
        "cert_math_matches_sympy": cert_math_matches_sympy,
        "ville_m6_m7_m8_exact": [
            f"{m6_6.p}/{m6_6.q}",
            f"{m7_7.p}/{m7_7.q}",
            f"{m8_8.p}/{m8_8.q}",
        ],
        "ville_martingale_all_n_le_8": martingale_all_hold,
        "fwer_20_exact_match": (
            mod.uncorrected_fwer(20, Fraction(1, 20)) == Fraction(int(fwer_20.p), int(fwer_20.q))
        ),
        "mag06_arm1_falsely_matches_neg_correlation": bool(arm1_admits_neg_affine),
    }


def _red_team_bypasses(mod: Any) -> dict[str, Any]:
    sha = hashlib.sha256(b"red-team-baseline").hexdigest()
    base = {
        "bind_host": "127.0.0.1",
        "auth_token": "0123456789abcdef",
        "verifier_mode": True,
        "temperature": Fraction(0, 1),
        "top_p": Fraction(1, 1),
        "explicit_seed": 42,
        "tuning_identity_sha256": sha,
        "cache_privacy": "owner",
        "cache_mode": 0o700,
        "cache_o_nofollow": True,
        "evidence_digest_hex": sha,
        "evidence_hash_verified": True,
        "jit_pointer_authenticated": True,
        "jit_library_symbols": ["expf", "sqrtf"],
        "checkpoint_sha256": sha,
        "expected_checkpoint_sha256": sha,
        "prefix_cache_reused": True,
        "request_tenant_id": "tenant-a",
        "cached_prefix_tenant_id": "tenant-a",
        "tainted_rows": 0,
        "active_banks": ["ConvWindow", "DeltaState"],
        "zeroed_banks": ["ConvWindow", "DeltaState"],
    }

    bypasses: dict[str, bool] = {}

    # 1. World-readable 0o755 cache admitted as Privacy::Owner (since 0o755 & 0o022 == 0!)
    bypasses["trust_admits_world_readable_0755_cache"] = bool(
        mod.evaluate_trust_boundary(dict(base, cache_mode=0o755))["admitted"]
    )
    # 2. Negative cache_mode (-0o700) and >0o777 (0o4700 setuid) admitted
    bypasses["trust_admits_negative_cache_mode"] = bool(
        mod.evaluate_trust_boundary(dict(base, cache_mode=-0o700))["admitted"]
    )
    bypasses["trust_admits_setuid_04700_cache_mode"] = bool(
        mod.evaluate_trust_boundary(dict(base, cache_mode=0o4700))["admitted"]
    )
    # 3. Whitespace / non-str auth_token on 0.0.0.0 admitted
    bypasses["trust_admits_whitespace_auth_token_on_0000"] = bool(
        mod.evaluate_trust_boundary(dict(base, bind_host="0.0.0.0", auth_token=" " * 16))["admitted"]
    )
    bypasses["trust_admits_list_auth_token_on_0000"] = bool(
        mod.evaluate_trust_boundary(dict(base, bind_host="0.0.0.0", auth_token=["x"] * 16))["admitted"]
    )
    # 4. Non-bool verifier_mode="yes" bypasses sampling & tuning_identity gates
    bypasses["trust_nonbool_verifier_mode_bypasses_determinism"] = bool(
        mod.evaluate_trust_boundary(
            dict(
                base,
                verifier_mode="yes",
                temperature=Fraction(1, 1),
                explicit_seed=None,
                tuning_identity_sha256="unpinned",
            )
        )["admitted"]
    )
    # 5. Non-bool prefix_cache_reused="yes" bypasses tenant check
    bypasses["trust_nonbool_prefix_reused_bypasses_tenant"] = bool(
        mod.evaluate_trust_boundary(
            dict(
                base,
                prefix_cache_reused="yes",
                request_tenant_id="tenant-b",
                cached_prefix_tenant_id="tenant-a",
            )
        )["admitted"]
    )
    # 6. Whitespace or bool tenant_id admitted
    bypasses["trust_admits_whitespace_tenant_id"] = bool(
        mod.evaluate_trust_boundary(
            dict(base, request_tenant_id="   ", cached_prefix_tenant_id="   ")
        )["admitted"]
    )
    bypasses["trust_admits_bool_tenant_id"] = bool(
        mod.evaluate_trust_boundary(
            dict(base, request_tenant_id=True, cached_prefix_tenant_id=True)
        )["admitted"]
    )
    # 7. Empty active_banks == zeroed_banks == [] admitted
    bypasses["trust_admits_empty_active_banks"] = bool(
        mod.evaluate_trust_boundary(dict(base, active_banks=[], zeroed_banks=[]))["admitted"]
    )
    # 8. Float temperature=0.0 / top_p=1.0 admitted in zero-float gate
    bypasses["trust_admits_float_temp_and_top_p"] = bool(
        mod.evaluate_trust_boundary(dict(base, temperature=0.0, top_p=1.0))["admitted"]
    )

    # 9a. hardened_supermartingale_gate admits bool speedup (True == 1)
    try:
        res_sm_bool = mod.hardened_supermartingale_gate(
            8, 0, Fraction(1, 20), 1, True, True, True
        )
        bypasses["supermartingale_admits_bool_speedup"] = bool(res_sm_bool["promote"])
    except (ValueError, TypeError):
        bypasses["supermartingale_admits_bool_speedup"] = False

    # 9b. hardened_supermartingale_gate crashes with unhandled AttributeError on float alpha
    try:
        mod.hardened_supermartingale_gate(
            8, 0, 0.05, 1, Fraction(1, 10), Fraction(1, 50), True
        )
        bypasses["supermartingale_unhandled_crash_on_float_alpha"] = False
    except AttributeError:
        bypasses["supermartingale_unhandled_crash_on_float_alpha"] = True
    except (ValueError, TypeError):
        bypasses["supermartingale_unhandled_crash_on_float_alpha"] = False

    # 10. hardened_dual_norm_admission admits non-bool is_recurrent_state="no" & float limits
    try:
        res_dn = mod.hardened_dual_norm_admission(
            [Fraction(1, 1)], [Fraction(1, 1)], "F32", "BF16", 8.0, 16.0, 16.0, "no"
        )
        bypasses["dual_norm_admits_float_limits_and_str_recurrent_flag"] = bool(
            res_dn["admitted"] and res_dn["step_fmt"] == "F32"
        )
    except (ValueError, TypeError):
        bypasses["dual_norm_admits_float_limits_and_str_recurrent_flag"] = False

    return {
        "bypass_count": sum(1 for v in bypasses.values() if v),
        "bypasses": bypasses,
    }


def main() -> int:
    mod = _load_arm1_module()
    out = {
        "check_id": "check_060_audit068_magnitude",
        "anchors_and_sources": _verify_cert_and_anchors(mod),
        "sympy_exact_math": _verify_sympy_math(mod),
        "red_team": _red_team_bypasses(mod),
    }
    if _has_any_float(out):
        raise RuntimeError("Float leaked into verification output")
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
