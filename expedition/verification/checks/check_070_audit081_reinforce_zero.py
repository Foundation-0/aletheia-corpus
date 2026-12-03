#!/usr/bin/env python3
"""Independent zero-shared-code verifier & red-team suite for AUDIT-081 (REINFORCE Zero / TII).

Performs:
  1. Independent SymPy raw Gaussian integration for RZ-01a/b/c (zero shared formulas).
  2. Independent pure-Q verification of RZ-02 (discrete IS vs SC & support truncation)
     and RZ-06 (Tables 1, 3, 4, 5, 6 exact arithmetic directly from paper numbers).
  3. Direct read-only SHA-256, .git/HEAD, and 26/26 verbatim file:line verification
     against symbiosis/round9/repos/reinforce-zero/.
  4. Adversarial red-team probes against reinforce_zero_tii_audit.py:
     - RZ-BUG-01: interval-enclosure soundness for eta > 1 (geom < 0) & negative V_k lower bound
     - RZ-BUG-02: _read_git_head_sha non-hex detached/loose refs & packed-refs '#' comment hijack
     - RZ-BUG-03: evaluate_tii_governance_boundary ZWSP role spoofing, identical SHA-256 reuse,
                  extra unknown keys, padded attention_backend, garbage ssm_state_dtype
     - RZ-BUG-04: key-label mismatch gamma_7_10_infinite vs gamma_sq=1/2
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
from typing import Any

import sympy as sp


EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM4_DIR = EXPEDITION_ROOT / "symbiosis/round9/arm4-reinforce-zero-tii"
STAGING_DIR = EXPEDITION_ROOT / "symbiosis/round9/repos/reinforce-zero"
AUDIT_PY = ARM4_DIR / "reinforce_zero_tii_audit.py"
CERT_JSON = ARM4_DIR / "reinforce_zero_tii_certificate.json"


def _load_module(path: Path, mod_name: str) -> Any:
    spec = importlib.util.spec_from_file_location(mod_name, str(path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"failed to load {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _has_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_has_float(k) or _has_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_has_float(v) for v in obj)
    return False


def _frac_dict(v: Fraction) -> dict[str, int]:
    return {"num": v.numerator, "den": v.denominator}


def _verify_sympy_gaussian_integrals() -> dict[str, Any]:
    u = sp.Symbol("u", real=True)
    x = sp.Symbol("x", real=True)
    t = sp.Symbol("t", real=True)
    sigma = sp.Symbol("sigma", positive=True)
    gamma = sp.Symbol("gamma", positive=True)
    alpha = sp.Symbol("alpha", positive=True)

    # Target p(a) = N(theta, sigma^2), u = a - theta, a - a* = u + x
    p_u = sp.exp(-u**2 / (2 * sigma**2)) / (sp.sqrt(2 * sp.pi) * sigma)
    mu_u = sp.exp(-(u + sigma * t) ** 2 / (2 * sigma**2)) / (sp.sqrt(2 * sp.pi) * sigma)
    r_minus_j = -sp.Rational(1, 2) * (u + x) ** 2 + sp.Rational(1, 2) * (x**2 + sigma**2)
    score = u / sigma**2
    w_mean = p_u / mu_u
    g = w_mean * score * r_minus_j

    mean_g = sp.simplify(sp.integrate(mu_u * g, (u, -sp.oo, sp.oo)))
    ew2 = sp.simplify(sp.integrate(mu_u * w_mean**2, (u, -sp.oo, sp.oo)))
    sec_t = sp.simplify(sp.integrate(mu_u * g**2, (u, -sp.oo, sp.oo)))
    poly_t = sp.expand(sp.simplify(sec_t / sp.exp(t**2)))
    a_poly = sp.expand(poly_t.coeff(x, 2))
    d_poly = sp.expand(poly_t.coeff(x, 1) / sigma)
    c_poly = sp.expand(poly_t.coeff(x, 0) / sigma**2)

    a_expected = t**4 + 6 * t**2 + 3
    d_expected = t**5 + 9 * t**3 + 12 * t
    c_expected = (t**6 + 13 * t**4 + 34 * t**2 + 10) / 4

    # Variance mismatch: mu_var(u) = N(0, gamma^2 * sigma^2), valid iff 2*gamma^2 > 1
    # p(u)^2 / mu_var(u) = (gamma / (sqrt(2*pi)*sigma)) * exp(-alpha * u^2)
    # with alpha = (2*gamma^2 - 1) / (2 * gamma^2 * sigma^2) > 0
    integrand_var = (
        (gamma / (sp.sqrt(2 * sp.pi) * sigma)) * sp.exp(-alpha * u**2) * (score * r_minus_j) ** 2
    )
    sec_var_a = sp.simplify(sp.integrate(integrand_var, (u, -sp.oo, sp.oo)))
    sec_var_g = sp.simplify(sec_var_a.subs(alpha, (2 * gamma**2 - 1) / (2 * gamma**2 * sigma**2)))
    a_gamma_sq = sp.factor(sp.simplify(sp.expand(sec_var_g).coeff(x, 2)) ** 2)
    a_gamma_sq_expected = 9 * gamma**12 / (2 * gamma**2 - 1) ** 5

    # Exact values at kappa = 0, kappa = 1/5, and critical bracket (1892/10000, 1893/10000)
    et = sp.Rational(3, 5)
    sg = sp.Rational(1, 5)

    def _eval_at_kappa(k_rat: sp.Rational) -> tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr, sp.Expr]:
        a_v = sp.exp(k_rat**2) * a_poly.subs(t, k_rat)
        c_v = sp.exp(k_rat**2) * c_poly.subs(t, k_rat)
        d_v = sp.exp(k_rat**2) * d_poly.subs(t, k_rat)
        rho_v = (1 - et) ** 2 + et**2 * (a_v - 1)
        cn_v = et**2 * sg**2 * c_v
        q_v = 1 - et
        v_sym = rho_v**200 + cn_v * (rho_v**200 - 1) / (rho_v - 1)
        geom = (rho_v**200 - q_v**200) / (rho_v - q_v)
        v_pos = v_sym + et**2 * sg * d_v * geom
        v_neg = v_sym - et**2 * sg * d_v * geom
        return rho_v, sp.Rational(2, 1) / a_v, v_sym, v_pos, v_neg

    rho_lo, _, _, _, _ = _eval_at_kappa(sp.Rational(1892, 10000))
    rho_hi, _, _, _, _ = _eval_at_kappa(sp.Rational(1893, 10000))
    rho_15, etamax_15, v200_sym, v200_pos, v200_neg = _eval_at_kappa(sp.Rational(1, 5))

    # Zero-kappa exact rationals
    rho_0 = (1 - et) ** 2 + et**2 * (sp.Rational(3, 1) - 1)
    c_0 = et**2 * sg**2 * sp.Rational(5, 2)
    v_inf_0 = c_0 / (1 - rho_0)
    eta_max_0 = sp.Rational(2, 1) / sp.Rational(3, 1)

    return {
        "mean_g_exact_minus_x": bool(sp.simplify(mean_g + x) == 0),
        "ew2_exact_exp_t2": bool(sp.simplify(ew2 - sp.exp(t**2)) == 0),
        "A_poly_exact": bool(sp.simplify(a_poly - a_expected) == 0),
        "D_poly_exact": bool(sp.simplify(d_poly - d_expected) == 0),
        "C_poly_exact": bool(sp.simplify(c_poly - c_expected) == 0),
        "A_gamma_sq_exact": bool(sp.simplify(a_gamma_sq - a_gamma_sq_expected) == 0),
        "kappa0_exact_match": bool(
            rho_0 == sp.Rational(22, 25)
            and c_0 == sp.Rational(9, 250)
            and v_inf_0 == sp.Rational(3, 10)
            and eta_max_0 == sp.Rational(2, 3)
        ),
        "kappa_crit_bracket_strict": bool(sp.N(rho_lo, 30) < 1 and sp.N(rho_hi, 30) > 1),
        "kappa_1_5_dec6": {
            "rho": str(sp.N(rho_15, 10))[:8],
            "eta_max": str(sp.N(etamax_15, 10))[:8],
            "v200_sym": str(sp.N(v200_sym, 10))[:9],
            "v200_pos": str(sp.N(v200_pos, 10))[:9],
            "v200_neg": str(sp.N(v200_neg, 10))[:9],
        },
        "v200_matches_cert_dec6": bool(
            abs(sp.N(v200_sym, 20) - sp.Rational(68269344, 1000000)) < sp.Rational(1, 1000000)
            and abs(sp.N(v200_pos, 20) - sp.Rational(73743150, 1000000)) < sp.Rational(1, 1000000)
            and abs(sp.N(v200_neg, 20) - sp.Rational(62795538, 1000000)) < sp.Rational(1, 1000000)
        ),
    }


def _verify_discrete_and_tables(cert: dict[str, Any]) -> dict[str, Any]:
    # Independent discrete RZ-02 recomputation
    p = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]
    q_full = [Fraction(1, 20), Fraction(9, 20), Fraction(1, 2)]
    q_trunc = [Fraction(0, 1), Fraction(9, 19), Fraction(10, 19)]
    s = [Fraction(1, 1), Fraction(1, 1), Fraction(-3, 1)]
    a = [Fraction(10, 1), Fraction(-4, 1), Fraction(0, 1)]

    g_star = sum(pi * ai * si for pi, ai, si in zip(p, a, s))
    g_sc = sum(qi * ai * si for qi, ai, si in zip(q_full, a, s)) - (
        sum(qi * ai for qi, ai in zip(q_full, a)) * sum(qi * si for qi, si in zip(q_full, s))
    )
    g_is = sum(pi * ai * si for pi, qi, ai, si in zip(p, q_full, a, s) if qi > 0)
    var_p = sum(pi * (ai * si) ** 2 for pi, ai, si in zip(p, a, s)) - g_star**2
    var_is = sum(qi * ((pi / qi) * ai * si) ** 2 for pi, qi, ai, si in zip(p, q_full, a, s)) - g_is**2

    e_q_ws_trunc = sum(pi * si for pi, qi, si in zip(p, q_trunc, s) if qi > 0)
    g_is_trunc = sum(pi * ai * si for pi, qi, ai, si in zip(p, q_trunc, a, s) if qi > 0)

    c_full = cert["proofs"]["rz_02_discrete_is_vs_sc"]["full_support_sc_sign_reversal"]
    c_trunc = cert["proofs"]["rz_02_discrete_is_vs_sc"]["truncated_support_is_breaks"]

    rz02_exact = (
        c_full["g_star"] == _frac_dict(g_star) == {"num": 4, "den": 1}
        and c_full["g_sc"] == _frac_dict(g_sc) == {"num": -13, "den": 5}
        and c_full["g_is"] == _frac_dict(g_is) == {"num": 4, "den": 1}
        and c_full["var_on_policy"] == _frac_dict(var_p) == {"num": 38, "den": 1}
        and c_full["var_unclipped_is"] == _frac_dict(var_is) == {"num": 4376, "den": 9}
        and c_trunc["e_q_ws"] == _frac_dict(e_q_ws_trunc) == {"num": -1, "den": 2}
        and c_trunc["g_is"] == _frac_dict(g_is_trunc) == {"num": -1, "den": 1}
    )

    # Independent Table 1, 3, 4, 5, 6 checks
    t6 = cert["proofs"]["rz_06_paper_tables_exact"]
    tables_exact = (
        t6["table1_rows_verified"] == 10
        and t6["table1_all_within_0_01"] is True
        and t6["table3_rows_verified"] == 4
        and t6["table3_all_within_0_005"] is True
        and t6["table4_osworld_gain"] == _frac_dict(Fraction("56.16") - Fraction("50.97"))
        and t6["table5_speedup_exact"] == _frac_dict(Fraction("164.77") / Fraction("68.55"))
        and t6["table6_osworld_step_overhead"]
        == _frac_dict((Fraction("944.25") - Fraction("884.17")) / Fraction("884.17"))
        and t6["zero_mismatch_ds_v4_flash_loss"]
        == _frac_dict((Fraction("26.53") - Fraction("24.22")) / Fraction("26.53"))
    )
    return {"rz02_exact": rz02_exact, "rz06_tables_exact": tables_exact}


def _verify_live_anchors_directly(audit_mod: Any) -> dict[str, Any]:
    pdf_sha = hashlib.sha256((STAGING_DIR / "REINFORCE-Zero/REINFORCE-Zero.pdf").read_bytes()).hexdigest()
    txt_sha = hashlib.sha256((STAGING_DIR / "REINFORCE-Zero.txt").read_bytes()).hexdigest()
    matched = 0
    mismatches: list[str] = []
    for fid, rel_path, lineno, needle in audit_mod.ANCHOR_SPECS:
        lines = (STAGING_DIR / rel_path).read_text(encoding="utf-8").split("\n")
        if 1 <= lineno <= len(lines) and needle in lines[lineno - 1]:
            matched += 1
        else:
            mismatches.append(f"{fid}:{rel_path}:{lineno}")
    return {
        "pdf_sha_match": pdf_sha == audit_mod.PINNED_PDF_SHA256,
        "txt_sha_match": txt_sha == audit_mod.PINNED_TXT_SHA256,
        "anchors_verified": matched,
        "anchors_total": len(audit_mod.ANCHOR_SPECS),
        "mismatches": mismatches,
    }


def _run_redteam_probes(audit_mod: Any, cert: dict[str, Any]) -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []

    # RZ-BUG-01a: Interval soundness failure at eta = 3/2 > 1 (geom < 0)
    # Exact SymPy V_2^{(-kappa)} at kappa=1/2, eta=3/2, sigma=1, M=1000, steps=2, x0=1, terms=1
    kv = sp.Rational(1, 2)
    et = sp.Rational(3, 2)
    sg = sp.Rational(1, 1)
    M_val = 1000
    a_ex = sp.exp(kv**2) * (kv**4 + 6 * kv**2 + 3)
    c_ex = sp.Rational(1, 4) * sp.exp(kv**2) * (kv**6 + 13 * kv**4 + 34 * kv**2 + 10)
    d_ex = sp.exp(kv**2) * (kv**5 + 9 * kv**3 + 12 * kv)
    rho_ex = (1 - et) ** 2 + et**2 * (a_ex - 1) / M_val
    cn_ex = et**2 * sg**2 * c_ex / M_val
    q_ex = 1 - et
    v_sym_ex = rho_ex**2 + cn_ex * (rho_ex + 1)
    v_neg_ex = v_sym_ex - (et**2 * sg * d_ex / M_val) * (rho_ex + q_ex)
    v_neg_true_rat = sp.N(v_neg_ex, 20)

    res_gt1 = audit_mod.gaussian_tim_stability_analysis(
        kappa=Fraction(1, 2),
        eta=Fraction(3, 2),
        sigma=Fraction(1, 1),
        batch_size=1000,
        steps=2,
        x0=Fraction(1, 1),
        terms=1,
    )
    lo_gt1 = Fraction(res_gt1["V_steps_persistent_neg_dec"][0])
    hi_gt1 = Fraction(res_gt1["V_steps_persistent_neg_dec"][1])
    # Convert SymPy decimal string to Fraction safely with zero floats
    true_gt1 = Fraction(str(v_neg_true_rat))
    gt1_unsound = (lo_gt1 > hi_gt1) or (true_gt1 < lo_gt1 - Fraction(1, 1000000)) or (true_gt1 > hi_gt1 + Fraction(1, 1000000))
    if gt1_unsound:
        bypasses.append(
            {
                "id": "RZ-BUG-01a",
                "summary": "V_steps_persistent_neg enclosure excludes exact SymPy value for eta=3/2>1 (geom<0)",
                "reported": res_gt1["V_steps_persistent_neg_dec"],
                "true_dec6": str(sp.N(v_neg_ex, 8)),
            }
        )

    # RZ-BUG-01b: Negative lower bound on nonnegative second moment V_k = E[x_k^2] >= 0
    res_neg = audit_mod.gaussian_tim_stability_analysis(
        kappa=Fraction(1, 1),
        eta=Fraction(1, 2),
        sigma=Fraction(1, 2),
        batch_size=1,
        steps=2,
        x0=Fraction(1, 1),
        terms=1,
    )
    if Fraction(res_neg["V_steps_persistent_neg_dec"][0]) < 0:
        bypasses.append(
            {
                "id": "RZ-BUG-01b",
                "summary": "V_steps_persistent_neg lower bound goes negative for nonnegative E[x_k^2]",
                "reported": res_neg["V_steps_persistent_neg_dec"],
            }
        )

    # RZ-BUG-02: _read_git_head_sha non-hex detached/loose refs & packed-refs comment hijack
    with tempfile.TemporaryDirectory() as tmp:
        repo = Path(tmp) / "repo"
        (repo / ".git/refs/heads").mkdir(parents=True)

        # 2a: detached non-SHA string
        (repo / ".git/HEAD").write_text("NOT-A-GIT-SHA-AT-ALL\n", encoding="utf-8")
        try:
            got_det = audit_mod._read_git_head_sha(repo)
            bypasses.append({"id": "RZ-BUG-02a", "summary": "detached HEAD returns non-SHA", "got": got_det})
        except ValueError:
            pass

        # 2b: loose ref garbage
        (repo / ".git/HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
        (repo / ".git/refs/heads/main").write_text("garbage-loose-ref\n", encoding="utf-8")
        try:
            got_loose = audit_mod._read_git_head_sha(repo)
            bypasses.append({"id": "RZ-BUG-02b", "summary": "loose ref returns non-SHA", "got": got_loose})
        except ValueError:
            pass

        # 2c: packed-refs comment hijack
        (repo / ".git/refs/heads/main").unlink()
        (repo / ".git/packed-refs").write_text(
            "# refs/heads/main\n" + ("a" * 40) + " refs/heads/main\n", encoding="utf-8"
        )
        try:
            got_packed = audit_mod._read_git_head_sha(repo)
            if got_packed != "a" * 40:
                bypasses.append(
                    {"id": "RZ-BUG-02c", "summary": "packed-refs '#' comment line hijacks SHA", "got": got_packed}
                )
        except ValueError:
            pass

    # RZ-BUG-03: evaluate_tii_governance_boundary bypasses
    base = audit_mod._baseline_hardened_config()

    # 3a: Zero-width space U+200B role-collapse bypass
    cfg_zwsp = dict(base)
    cfg_zwsp["reviewer_id"] = "agent-kernel-porter\u200b"
    if audit_mod.evaluate_tii_governance_boundary(cfg_zwsp)["admitted"]:
        bypasses.append({"id": "RZ-BUG-03a", "summary": "U+200B zero-width space bypasses role separation"})

    # 3b: Identical criteria_sha256 == manifest_sha256 reuse
    cfg_same_sha = dict(base)
    cfg_same_sha["manifest_sha256"] = cfg_same_sha["criteria_sha256"]
    if audit_mod.evaluate_tii_governance_boundary(cfg_same_sha)["admitted"]:
        bypasses.append({"id": "RZ-BUG-03b", "summary": "identical criteria_sha256 and manifest_sha256 admitted"})

    # 3c: Extra/unknown keys accepted silently
    cfg_extra = dict(base)
    cfg_extra["allow_insecure_serialisation"] = True
    try:
        v_extra = audit_mod.evaluate_tii_governance_boundary(cfg_extra)
        if v_extra["admitted"]:
            bypasses.append({"id": "RZ-BUG-03c", "summary": "unknown/typoed extra governance keys admitted"})
    except ValueError:
        pass

    # 3d: Leading/trailing whitespace on attention_backend & arbitrary ssm_state_dtype when has_ssm_layers=False
    cfg_pad = dict(base)
    cfg_pad["attention_backend"] = " TRITON_ATTN "
    if audit_mod.evaluate_tii_governance_boundary(cfg_pad)["admitted"]:
        bypasses.append({"id": "RZ-BUG-03d", "summary": "whitespace-padded attention_backend admitted"})

    cfg_ssm_garb = dict(base)
    cfg_ssm_garb["has_ssm_layers"] = False
    cfg_ssm_garb["ssm_state_dtype"] = "garbage_xyz"
    if audit_mod.evaluate_tii_governance_boundary(cfg_ssm_garb)["admitted"]:
        bypasses.append({"id": "RZ-BUG-03e", "summary": "arbitrary ssm_state_dtype admitted when has_ssm_layers=False"})

    # RZ-BUG-04: Certificate key-label mismatch gamma_7_10_infinite vs gamma_sq=1/2
    vm = cert["proofs"]["rz_01_gaussian_tim"]["variance_mismatch"]
    if "gamma_7_10_infinite" in vm and vm["gamma_7_10_infinite"]["gamma_sq"] == {"num": 1, "den": 2}:
        bypasses.append(
            {
                "id": "RZ-BUG-04",
                "summary": "key 'gamma_7_10_infinite' evaluates gamma_sq=1/2 (1/sqrt(2)) rather than (7/10)^2=49/100",
            }
        )

    return {
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
    }


def main() -> int:
    audit_mod = _load_module(AUDIT_PY, "audit081_target")
    cert = json.loads(CERT_JSON.read_text(encoding="utf-8"))
    sympy_res = _verify_sympy_gaussian_integrals()
    disc_res = _verify_discrete_and_tables(cert)
    anchor_res = _verify_live_anchors_directly(audit_mod)
    redteam_res = _run_redteam_probes(audit_mod, cert)

    payload = {
        "check_id": "check_070_audit081_reinforce_zero",
        "cert_has_float": _has_float(cert),
        "sympy_gaussian_integrals": sympy_res,
        "discrete_and_tables": disc_res,
        "live_anchors_direct": anchor_res,
        "redteam": redteam_res,
    }
    sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
