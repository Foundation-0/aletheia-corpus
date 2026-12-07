"""Independent zero-shared-code SymPy + LaTeX + adversarial verifier for AUDIT-083 (arXiv:2609.15987 BPO).

Verifies symbiosis/round9/arm6-bellman-bpo/ independently using SymPy symbolic
differentiation/integration, direct raw LaTeX/SHA-256 inspection, and adversarial
red-teaming of bpo_bellman_oracle.py and bpo_bellman_audit.py.

Zero floats in emitted JSON. Zero bare asserts. Deterministic across -B / -O -B / -B -W error.
Strictly read-only on all external/staged artifacts.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile
from typing import Any

import sympy as sp

EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM6_DIR = EXPEDITION_ROOT / "symbiosis" / "round9" / "arm6-bellman-bpo"
REPO_BPO_DIR = EXPEDITION_ROOT / "symbiosis" / "round9" / "repos" / "bpo"

if str(ARM6_DIR) not in sys.path:
    sys.path.insert(0, str(ARM6_DIR))

import bpo_bellman_audit as audit_mod  # noqa: E402
import bpo_bellman_oracle as oracle_mod  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_074_ASSERTION_FAILED: {msg}")


def _sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _rat_str(val: sp.Rational) -> str:
    r = sp.Rational(val)
    return f"{int(r.p)}/{int(r.q)}"


def _check_no_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise RuntimeError(f"FLOAT_DETECTED at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_no_floats(k, f"{path}.<key>")
            _check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _check_no_floats(item, f"{path}[{idx}]")


def verify_artifacts_and_tex() -> dict[str, Any]:
    expected_shas = {
        "2609.15987.pdf": "92c83c177a22d2a708d246c71468fdddbdda28a6f6fdd04ffd8590060f6dc31a",
        "2609.15987.txt": "6ea4059c62f3c27438857e361095ce4928b5edb50226e6f22a8f53f553d4015a",
        "latex_src/main.tex": "a12f6d1ceab55b74334cbeeae1130e5e99c0ecfed4203344cc84d0f0aaa9c483",
        "2609.15987.src.tar.gz": "32a82df1094761791d14d03da527cd89fa847451d472afd65bc4a32cc1eff319",
    }
    actual_shas: dict[str, str] = {}
    for rel, exp in expected_shas.items():
        p = REPO_BPO_DIR / rel
        _req(p.is_file(), f"missing staged file {rel}")
        got = _sha256_file(p)
        _req(got == exp, f"SHA mismatch for {rel}: {got} != {exp}")
        actual_shas[rel] = got

    tex = (REPO_BPO_DIR / "latex_src" / "main.tex").read_text(encoding="utf-8")
    lines = tex.splitlines()
    _req(len(lines) == 1320, f"expected 1320 lines in main.tex, got {len(lines)}")

    # Independent line-level anchor checks
    _req("11.0" in lines[598] and "7.0" in lines[598] and "3.1" in lines[598] and "4.1" in lines[598], "L599 gains")
    _req(r"\wt^i_t = \frac{1 + \eps - \mu(y^i_t|x, y^i_{<t})}{1 + \eps - \pi(y^i_t|x, y^i_{<t})}" in lines[814], "L815 wt")
    _req(r"\eps_{\text{high}}" in lines[822] and r"\eps_{\text{low}}" in lines[823], "L823-824 mask")
    _req("full reverse KL divergence" in lines[967] and "full reverse KL divergence" in lines[1001], "reverse KL misnomer")
    _req("rollout-router replay (R3)" in lines[1033] and r"\epsilon=0.1" in lines[1033] and "C=3.0" in lines[1033], "L1034 R3+BPO")
    _req(r"49.4\%" in lines[1041] and r"45.5\%" in lines[1041], "L1042 step-400 final")
    _req("highest mean Avg@32" in lines[1245], "L1246 peak selection")
    _req("BPO uses the default setting $\\epsilon=0.1$ and $C=3.0$" in lines[1247], "L1248 BPO default")

    # Full-document scan for any eps_low / eps_high occurrence
    eps_lh_lines = [
        idx + 1
        for idx, ln in enumerate(lines)
        if re.search(r"\\eps(?:ilon)?_\{?(?:\\mathrm|\\text)?\{?(?:low|high)", ln)
    ]
    _req(eps_lh_lines == [684, 697, 823, 824], f"unexpected eps_low/high lines: {eps_lh_lines}")
    # Confirm ZERO numeric assignments anywhere in main.tex for eps_low/eps_high
    numeric_eps_lh = [
        idx + 1
        for idx, ln in enumerate(lines)
        if re.search(r"\\eps(?:ilon)?_\{?(?:\\mathrm|\\text)?\{?(?:low|high)\}?\s*=\s*\d", ln)
    ]
    _req(numeric_eps_lh == [], f"unexpected numeric eps_low/high lines: {numeric_eps_lh}")

    # Verify live and standalone certificate hashes match report
    cert_disk = json.loads((ARM6_DIR / "bpo_bellman_certificate.json").read_text(encoding="utf-8"))
    _check_no_floats(cert_disk, "cert_disk")
    cert_live = audit_mod.run_audit(standalone=False, repo_dir=REPO_BPO_DIR)
    cert_standalone = audit_mod.run_audit(standalone=True)
    _check_no_floats(cert_live, "cert_live")
    _check_no_floats(cert_standalone, "cert_standalone")
    _req(cert_disk == cert_live, "live audit diverges from committed bpo_bellman_certificate.json")

    return {
        "staged_file_count": len(actual_shas),
        "main_tex_lines": len(lines),
        "eps_low_high_symbolic_lines": eps_lh_lines,
        "eps_low_high_numeric_lines": numeric_eps_lh,
        "live_cert_sha256": cert_live["certificate_sha256"],
        "standalone_cert_sha256": cert_standalone["certificate_sha256"],
        "cert_matches_disk": True,
    }


def verify_pillar1_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    """Independent SymPy verification of Theorem 1, Pi_mu necessity, and Step-1 linearization."""
    # Exact T=2 binary tree: R(00)=1, R(01)=R(10)=R(11)=0, uniform mu=(1/2,1/2), eta = 4*ln(2)
    r = {"00": sp.Rational(1), "01": sp.Rational(0), "10": sp.Rational(0), "11": sp.Rational(0)}
    mu_r = (sp.Rational(1, 2), sp.Rational(1, 2))
    mu_0 = (sp.Rational(1, 2), sp.Rational(1, 2))
    mu_1 = (sp.Rational(1, 2), sp.Rational(1, 2))
    eta = 4 * sp.log(2)

    v0 = mu_0[0] * r["00"] + mu_0[1] * r["01"]
    v1 = mu_1[0] * r["10"] + mu_1[1] * r["11"]
    vr = mu_r[0] * v0 + mu_r[1] * v1
    _req(v0 == sp.Rational(1, 2) and v1 == 0 and vr == sp.Rational(1, 4), "Bellman V^mu mismatch")

    adv = {
        "root": (v0 - vr, v1 - vr),
        "s0": (r["00"] - v0, r["01"] - v0),
        "s1": (r["10"] - v1, r["11"] - v1),
    }
    mu_map = {"root": mu_r, "s0": mu_0, "s1": mu_1}
    pi_plus = {}
    z_mu = {}
    for s in ("root", "s0", "s1"):
        w0 = sp.simplify(mu_map[s][0] * sp.exp(eta * adv[s][0]))
        w1 = sp.simplify(mu_map[s][1] * sp.exp(eta * adv[s][1]))
        z_s = sp.simplify(w0 + w1)
        pi_plus[s] = (sp.simplify(w0 / z_s), sp.simplify(w1 / z_s))
        z_mu[s] = z_s
        # Check log(Z_mu) == D_KL(mu || pi^+) symbolically
        kl_s = sp.simplify(
            mu_map[s][0] * sp.log(mu_map[s][0] / pi_plus[s][0])
            + mu_map[s][1] * sp.log(mu_map[s][1] / pi_plus[s][1])
        )
        _req(sp.simplify(sp.log(z_s) - kl_s) == 0, f"log(Z_mu) != D_KL at {s}")

    _req(pi_plus["root"] == (sp.Rational(4, 5), sp.Rational(1, 5)), "pi_plus[root]")
    _req(pi_plus["s0"] == (sp.Rational(16, 17), sp.Rational(1, 17)), "pi_plus[s0]")
    _req(pi_plus["s1"] == (sp.Rational(1, 2), sp.Rational(1, 2)), "pi_plus[s1]")
    _req(z_mu["root"] == sp.Rational(5, 4) and z_mu["s0"] == sp.Rational(17, 8) and z_mu["s1"] == 1, "z_mu")

    # Trajectory residuals delta(x, y; pi^+, mu) == 0 for all 4 trajectories
    def _kl(m: tuple[sp.Expr, sp.Expr], p: tuple[sp.Expr, sp.Expr]) -> sp.Expr:
        out = sp.Integer(0)
        for ma, pa in zip(m, p):
            if ma != 0:
                out += ma * sp.log(ma / pa)
        return sp.simplify(out)

    def _delta_traj(traj: str, pi_map: dict[str, tuple[sp.Expr, sp.Expr]]) -> sp.Expr:
        a1, a2 = int(traj[0]), int(traj[1])
        s2 = "s0" if a1 == 0 else "s1"
        lhs = eta * (r[traj] - vr)
        t1 = sp.log(pi_map["root"][a1] / mu_map["root"][a1]) + _kl(mu_map["root"], pi_map["root"])
        t2 = sp.log(pi_map[s2][a2] / mu_map[s2][a2]) + _kl(mu_map[s2], pi_map[s2])
        return sp.simplify(lhs - t1 - t2)

    for traj in ("00", "01", "10", "11"):
        _req(_delta_traj(traj, pi_plus) == 0, f"delta != 0 at pi^+ for {traj}")

    # Perturbed reachable policy witness: s0=(1/2,1/2)
    pi_pert = {"root": pi_plus["root"], "s0": (sp.Rational(1, 2), sp.Rational(1, 2)), "s1": pi_plus["s1"]}
    exp2_pert = {traj: sp.simplify(sp.exp(2 * _delta_traj(traj, pi_pert))) for traj in ("00", "01", "10", "11")}
    _req(exp2_pert == {"00": 16, "01": sp.Rational(1, 16), "10": 1, "11": 1}, f"perturbed exp2 mismatch: {exp2_pert}")

    # Strict necessity of pi in Pi_mu: mu=(1,0), pi_off=(1/2,1/2) gives log(pi/mu) + D_KL(mu||pi) == 0!
    pi_off_res = sp.simplify(sp.log(sp.Rational(1, 2) / sp.Rational(1)) + sp.Rational(1) * sp.log(sp.Rational(1) / sp.Rational(1, 2)))
    _req(pi_off_res == 0, "off-support Pi_mu counterexample failed")

    # Symbolic Step-1 linearization fixed-point destruction via SymPy sp.diff on binary softmax logit z0
    z0, m0_sym, v0_sym, v1_sym = sp.symbols("z0 m0_sym v0_sym v1_sym", real=True)
    p0_sym = 1 / (1 + sp.exp(-z0))
    p1_sym = 1 - p0_sym
    m1_sym = 1 - m0_sym
    vr_sym = m0_sym * v0_sym + m1_sym * v1_sym
    kl_sym = m0_sym * sp.log(m0_sym / p0_sym) + m1_sym * sp.log(m1_sym / p1_sym)
    # Expected Step-1 linearized gradient wrt z0: E_{y1~mu}[-(V^mu(s_{y1}) - V^mu(x)) * d/dz0(log pi(y1) + D_KL(mu||pi))]
    g_lin_z0 = sp.simplify(
        -(
            m0_sym * (v0_sym - vr_sym) * sp.diff(sp.log(p0_sym) + kl_sym, z0)
            + m1_sym * (v1_sym - vr_sym) * sp.diff(sp.log(p1_sym) + kl_sym, z0)
        )
    )
    expected_formula = -m0_sym * (1 - m0_sym) * (v0_sym - v1_sym)
    _req(sp.simplify(g_lin_z0 - expected_formula) == 0, f"symbolic Step-1 grad mismatch: {g_lin_z0}")
    g_lin_tree = sp.simplify(g_lin_z0.subs({m0_sym: sp.Rational(1, 2), v0_sym: v0, v1_sym: v1}))
    _req(g_lin_tree == sp.Rational(-1, 8), f"tree Step-1 grad mismatch: {g_lin_tree}")

    # Cross-check against certificate
    c_opt = cert["pillar1_theorem1_pmd_bellman"]["optimal_policy_witness"]
    _req(c_opt["v_root"] == "1/4" and c_opt["v_s0"] == "1/2" and c_opt["v_s1"] == "0/1", "cert V mismatch")
    _req(c_opt["linearized_step1_grad_root_z0_at_pi_plus"] == "-1/8", "cert Step-1 grad mismatch")

    return {
        "v_mu": {"root": _rat_str(vr), "s0": _rat_str(v0), "s1": _rat_str(v1)},
        "z_mu": {k: _rat_str(v) for k, v in z_mu.items()},
        "symbolic_step1_grad_matches_neg_cov": True,
        "step1_grad_tree_at_pi_plus": _rat_str(g_lin_tree),
        "pi_mu_off_support_zero_verified": True,
    }


def verify_pillar2_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    """Independent SymPy softmax differentiation & 2D integration for Pillar 2."""
    # Symbolic 3-token softmax logits (z0, z1, z2) and positive rollout probs (q0, q1, q2) summing to 1
    z0, z1, z2 = sp.symbols("z0 z1 z2", real=True)
    q0, q1 = sp.symbols("q0 q1", positive=True)
    q2 = 1 - q0 - q1
    denom = sp.exp(z0) + sp.exp(z1) + sp.exp(z2)
    p = [sp.exp(z0) / denom, sp.exp(z1) / denom, sp.exp(z2) / denom]
    q = [q0, q1, q2]
    zs = [z0, z1, z2]

    # 1. BPO-DUAL-01: full KL grad wrt logits z equals e_0 - q (full Score Centering)
    kl_full = sum(q[j] * sp.log(q[j] / p[j]) for j in range(3))
    f_full = sp.log(p[0]) + kl_full
    for k in range(3):
        dk = sp.simplify(sp.diff(f_full, zs[k]))
        expected = (1 if k == 0 else 0) - q[k]
        _req(sp.simplify(dk - expected) == 0, f"BPO-DUAL-01 mismatch at k={k}: {dk}")

    # 2. BPO-DUAL-02 & BPO-CANCEL-03: binary KL grad wrt logits z equals ((1-q0)/(1-p0))*(e_0 - p) == e_0 - q_hat_top1
    kl_bin = q0 * sp.log(q0 / p[0]) + (1 - q0) * sp.log((1 - q0) / (1 - p[0]))
    f_bin = sp.log(p[0]) + kl_bin
    rho_top1 = (1 - q0) / (1 - p[0])
    q_hat = [q0, rho_top1 * p[1], rho_top1 * p[2]]
    _req(sp.simplify(sum(q_hat) - 1) == 0, "q_hat does not sum to 1")
    for k in range(3):
        dk = sp.simplify(sp.diff(f_bin, zs[k]))
        exp_bpo = sp.simplify(rho_top1 * ((1 if k == 0 else 0) - p[k]))
        exp_sc1 = sp.simplify((1 if k == 0 else 0) - q_hat[k])
        _req(sp.simplify(dk - exp_bpo) == 0, f"BPO-DUAL-02 diff vs rho*(e-p) mismatch at k={k}")
        _req(sp.simplify(dk - exp_sc1) == 0, f"BPO-DUAL-02 diff vs e-q_hat mismatch at k={k}")
        # Verify cancellation of (1 - p0) in k=0 component: dk[0] == 1 - q0 identically!
    dk0 = sp.simplify(sp.diff(f_bin, z0))
    _req(sp.simplify(dk0 - (1 - q0)) == 0, f"k=0 cancellation failed: {dk0}")
    # Since dk[0] = 1 - q0 > 0 and dk[1], dk[2] = -(1-q0)*p[j]/(1-p0) < 0 summing to -(1-q0), L1 == 2*(1-q0)!
    neg_tail_sum = sp.simplify(sp.diff(f_bin, z1) + sp.diff(f_bin, z2))
    _req(sp.simplify(neg_tail_sum + (1 - q0)) == 0, f"tail sum cancellation failed: {neg_tail_sum}")

    # 3. Symbolic 2D integration of cap-active triangle area in [0,1]^2 for (1+eps-mu)/(1+eps-pi) > C
    pi_s, mu_s, eps_s, C_s = sp.symbols("pi_s mu_s eps_s C_s", positive=True)
    # Inequality: mu < 1 + eps - C*(1 + eps - pi), with pi in [pi_min, 1]
    pi_min_sym = (C_s - 1) * (1 + eps_s) / C_s
    mu_upper_sym = 1 + eps_s - C_s * (1 + eps_s - pi_s)
    area_sym = sp.simplify(sp.integrate(sp.integrate(1, (mu_s, 0, mu_upper_sym)), (pi_s, pi_min_sym, 1)))
    expected_area_sym = (1 + eps_s - C_s * eps_s) ** 2 / (2 * C_s)
    _req(sp.simplify(area_sym - expected_area_sym) == 0, f"2D integral mismatch: {area_sym}")

    # Check all 6 ablation entries against certificate
    ablation_expected = {
        "eps_1/20_C_3": (sp.Rational(1, 20), sp.Rational(3)),
        "eps_1/10_C_2": (sp.Rational(1, 10), sp.Rational(2)),
        "eps_1/10_C_3": (sp.Rational(1, 10), sp.Rational(3)),
        "eps_1/10_C_4": (sp.Rational(1, 10), sp.Rational(4)),
        "eps_1/5_C_3": (sp.Rational(1, 5), sp.Rational(3)),
        "eps_3/10_C_3": (sp.Rational(3, 10), sp.Rational(3)),
    }
    cert_ab = cert["pillar2_duality_cancellation_and_cap_geometry"]["cap_ablation_unit_square_geometry"]
    checked_areas: dict[str, str] = {}
    for key, (ev, cv) in ablation_expected.items():
        val = sp.simplify(area_sym.subs({eps_s: ev, C_s: cv}))
        _req(cert_ab[key]["cap_active_area_unit_square"] == _rat_str(val), f"cap area mismatch for {key}")
        checked_areas[key] = _rat_str(val)

    # Check rare and confident regime values
    rare = cert["pillar2_duality_cancellation_and_cap_geometry"]["rare_exploration_token_10x_is"]
    conf = cert["pillar2_duality_cancellation_and_cap_geometry"]["confident_token_pi_099"]
    _req(rare["importance_ratio_r"] == "10/1" and rare["smoothed_weight_omega"] == "1099/1090", "rare regime mismatch")
    _req(
        conf["unsmoothed_weight_rho_top1"] == "50/1"
        and conf["smoothed_weight_omega"] == "60/11"
        and conf["effective_weight"] == "3/1"
        and conf["smoothing_damping_ratio"] == "1/11"
        and conf["unsmoothed_logit_grad_l1"] == "1/1",
        "confident regime mismatch",
    )

    return {
        "full_kl_score_centering_identity_symbolic": True,
        "binary_kl_top1_sc_duality_symbolic": True,
        "logit_jacobian_cancellation_symbolic": True,
        "cap_area_2d_integral_symbolic": True,
        "checked_cap_areas": checked_areas,
    }


def verify_pillar3_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    """Independent SymPy verification of |V|=2 vs |V|>=3 off-policy drift dichotomy."""
    # Symbolic |V|=2 proof
    p0, q0, eps = sp.symbols("p0 q0 eps", positive=True)
    p_bin = [p0, 1 - p0]
    q_bin = [q0, 1 - q0]
    w_unsm = [(1 - q_bin[j]) / (1 - p_bin[j]) for j in range(2)]
    mean_unsm = sum(q_bin[j] * w_unsm[j] for j in range(2))
    d_unsm_bin = [sp.simplify(q_bin[k] * w_unsm[k] - p_bin[k] * mean_unsm) for k in range(2)]
    _req(d_unsm_bin == [0, 0], f"binary unsmoothed drift non-zero: {d_unsm_bin}")

    w_sm = [(1 + eps - q_bin[j]) / (1 + eps - p_bin[j]) for j in range(2)]
    mean_sm = sum(q_bin[j] * w_sm[j] for j in range(2))
    d_sm_bin_0 = sp.factor(q_bin[0] * w_sm[0] - p_bin[0] * mean_sm)
    # Substitute witness p0=1/4, q0=1/2, eps=1/10
    d_bin_eps01 = sp.Rational(d_sm_bin_0.subs({p0: sp.Rational(1, 4), q0: sp.Rational(1, 2), eps: sp.Rational(1, 10)}))
    _req(d_bin_eps01 == sp.Rational(6, 119), f"binary smoothed drift[0] mismatch: {d_bin_eps01}")
    _req(2 * abs(d_bin_eps01) == sp.Rational(12, 119), "binary smoothed L1 mismatch")

    # Trinary witness: pi=(1/4,1/2,1/4), mu=(1/2,1/4,1/4)
    p3 = [sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(1, 4)]
    q3 = [sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 4)]

    def _drift(pv: list[sp.Rational], qv: list[sp.Rational], ev: sp.Rational) -> tuple[list[sp.Rational], sp.Rational]:
        ws = [(1 + ev - qv[j]) / (1 + ev - pv[j]) for j in range(len(pv))]
        mw = sum(qv[j] * ws[j] for j in range(len(pv)))
        dv = [qv[k] * ws[k] - pv[k] * mw for k in range(len(pv))]
        return dv, sum(abs(x) for x in dv)

    d3_0, l1_3_0 = _drift(p3, q3, sp.Rational(0))
    d3_01, l1_3_01 = _drift(p3, q3, sp.Rational(1, 10))
    _req(d3_0 == [sp.Rational(3, 32), sp.Rational(-5, 48), sp.Rational(1, 96)], f"d3_0: {d3_0}")
    _req(l1_3_0 == sp.Rational(5, 24), f"l1_3_0: {l1_3_0}")
    _req(d3_01 == [sp.Rational(371, 3264), sp.Rational(-203, 1632), sp.Rational(35, 3264)], f"d3_01: {d3_01}")
    _req(l1_3_01 == sp.Rational(203, 816), f"l1_3_01: {l1_3_01}")

    c_p3 = cert["pillar3_drift_cancellation_dichotomy"]
    _req(c_p3["binary_vocab_eps0"]["bpo_unsmoothed_drift_l1"] == "0/1", "cert bin eps0")
    _req(c_p3["binary_vocab_eps01"]["bpo_smoothed_drift_l1"] == "12/119", "cert bin eps01")
    _req(c_p3["trinary_vocab_eps0"]["bpo_unsmoothed_drift_l1"] == "5/24", "cert tri eps0")
    _req(c_p3["trinary_vocab_eps01"]["bpo_smoothed_drift_l1"] == "203/816", "cert tri eps01")

    return {
        "binary_unsmoothed_symbolic_zero": True,
        "binary_smoothed_l1": _rat_str(2 * abs(d_bin_eps01)),
        "trinary_unsmoothed_l1": _rat_str(l1_3_0),
        "trinary_smoothed_l1": _rat_str(l1_3_01),
    }


def verify_pillar5_tables_direct(cert: dict[str, Any]) -> dict[str, Any]:
    """Independently parse Tables 1-3 from main.tex and verify all 14 rows in SymPy Rational."""
    tex = (REPO_BPO_DIR / "latex_src" / "main.tex").read_text(encoding="utf-8")
    table_blocks = {
        "Table1_30B": (r"\label{tab:mainaime}", 5),
        "Table2_4B_eps": (r"\label{tab:epsilonablation}", 5),
        "Table3_4B_C": (r"\label{tab:capablation}", 4),
    }
    row_re = re.compile(
        r"^\s*([^&\\][^&]*?)\s*&\s*(?:\\textbf\{)?(\d+\.\d+)\}?\s*&\s*(?:\\textbf\{)?(\d+\.\d+)\}?\s*&\s*(?:\\textbf\{)?(\d+\.\d+)\}?\s*&\s*(?:\\textbf\{)?(\d+\.\d+)\}?\s*\\\\"
    )
    parsed_count = 0
    max_diff = sp.Rational(0)
    t1_avgs: dict[str, sp.Rational] = {}

    for tname, (lbl, exp_n) in table_blocks.items():
        pos = tex.find(lbl)
        _req(pos != -1, f"missing table label {lbl}")
        end_pos = tex.find(r"\end{table}", pos)
        _req(end_pos != -1, f"missing end table for {lbl}")
        block_rows = []
        for ln in tex[pos:end_pos].splitlines():
            m = row_re.match(ln)
            if m is not None:
                method = m.group(1).strip()
                a24, a25, a26, rep = (sp.Rational(m.group(i)) for i in (2, 3, 4, 5))
                exact_avg = (a24 + a25 + a26) / 3
                diff = abs(exact_avg - rep)
                if diff > max_diff:
                    max_diff = diff
                # Exact 1-dp half-up check: floor(exact_avg * 10 + 1/2) / 10 == rep
                rounded = sp.Rational(sp.floor(exact_avg * 10 + sp.Rational(1, 2)), 10)
                _req(rounded == rep, f"1dp rounding mismatch in {tname} {method}: {rounded} vs {rep}")
                block_rows.append((method, rep))
                if tname == "Table1_30B":
                    t1_avgs[method] = rep
        _req(len(block_rows) == exp_n, f"{tname} row count {len(block_rows)} != {exp_n}")
        parsed_count += len(block_rows)

    _req(parsed_count == 14, f"total parsed rows {parsed_count} != 14")
    _req(max_diff == sp.Rational(1, 30), f"max_abs_diff {max_diff} != 1/30")

    gains = {
        "vs_GRPO_ClipHigher": _rat_str(t1_avgs["BPO"] - t1_avgs["GRPO-ClipHigher"]),
        "vs_GSPO": _rat_str(t1_avgs["BPO"] - t1_avgs["GSPO"]),
        "vs_CISPO": _rat_str(t1_avgs["BPO"] - t1_avgs["CISPO"]),
        "vs_DPPO": _rat_str(t1_avgs["BPO"] - t1_avgs["DPPO"]),
    }
    _req(gains == {"vs_GRPO_ClipHigher": "11/1", "vs_GSPO": "7/1", "vs_CISPO": "31/10", "vs_DPPO": "41/10"}, f"gains: {gains}")
    _req(cert["pillar5_empirical_tables_audit"]["headline_gains_pp"] == gains, "cert gains mismatch")
    _req(cert["pillar5_empirical_tables_audit"]["tables_check"]["max_abs_diff"] == "1/30", "cert max_diff mismatch")

    return {
        "parsed_rows": parsed_count,
        "all_1dp_exact": True,
        "max_abs_diff": _rat_str(max_diff),
        "headline_gains_pp": gains,
    }


def run_adversarial_red_team() -> dict[str, Any]:
    """Probe bpo_bellman_oracle.py and bpo_bellman_audit.py for concrete bypasses/contradictions."""
    bypasses: list[dict[str, Any]] = []

    # Probe 1 (BPO-BUG-01 [HIGH]): Binary smoothed off-policy drift witness (exact Pillar 3 witness L1=12/119 != 0)
    p1 = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/4",
        mu_token="1/2",
        advantage="-1",
        eps="1/10",
        cap_c="3",
        eps_low="1/5",
        eps_high="7/25",
        vocab_size=2,
        router_replay_enabled=True,
        use_canceled_logit_grad=False,
    )
    if p1["status"] == "CERTIFIED":
        bypasses.append(
            {
                "id": "BPO-BUG-01",
                "severity": "HIGH",
                "target": "bpo_bellman_oracle.evaluate_bpo_trust_region_gate (L582)",
                "detail": "Binary (|V|=2) smoothed (eps=1/10) off-policy witness (pi=1/4, mu=1/2) has exact drift L1=12/119 != 0 in Pillar 3, yet gate returns CERTIFIED.",
                "observed": p1,
            }
        )

    # Probe 2a (BPO-BUG-02a [HIGH]): Globally dead cap C >= (1+eps)/eps (cap_active_area == 0/1) returns CERTIFIED
    p2a = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2",
        mu_token="1/2",
        advantage="-1",
        eps="1/2",
        cap_c="3",
        eps_low="1/5",
        eps_high="7/25",
        vocab_size=2,
        router_replay_enabled=True,
        use_canceled_logit_grad=False,
    )
    if p2a["status"] == "CERTIFIED":
        bypasses.append(
            {
                "id": "BPO-BUG-02a",
                "severity": "HIGH",
                "target": "bpo_bellman_oracle.evaluate_bpo_trust_region_gate (L580)",
                "detail": "Globally unreachable cap C=3 >= (1+eps)/eps=3 at eps=1/2 (cap_active_area=0/1 on all of [0,1]^2) returns CERTIFIED when adv<0.",
                "observed": p2a,
            }
        )

    # Probe 2b (BPO-BUG-02b [MED]): Self-contradiction in analyze_bpo_complementary_weight_and_duality
    p2b = oracle_mod.analyze_bpo_complementary_weight_and_duality(
        pi_vec=["1/2", "1/2"],
        mu_vec=["1/2", "1/2"],
        token_idx=0,
        eps="1/2",
        cap_c="3",
        eps_low="1/5",
        eps_high="3",
        advantage="1",
    )
    if p2b["cap_active_area_unit_square"] == "0/1" and p2b["cap_dead_for_positive_adv"] is False:
        bypasses.append(
            {
                "id": "BPO-BUG-02b",
                "severity": "MED",
                "target": "bpo_bellman_oracle.analyze_bpo_complementary_weight_and_duality (L462)",
                "detail": "Reports cap_active_area_unit_square=='0/1' (cap globally dead) simultaneously with cap_dead_for_positive_adv==False.",
                "observed": {
                    "cap_active_area_unit_square": p2b["cap_active_area_unit_square"],
                    "cap_dead_for_positive_adv": p2b["cap_dead_for_positive_adv"],
                    "omega_max_global": p2b["omega_max_global"],
                },
            }
        )

    # Probe 3a (BPO-BUG-03a [HIGH]): Dead unused eps_low — globally dead lower mask 1 - eps_low <= eps/(1+eps)
    p3a = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2",
        mu_token="1/2",
        advantage="-1",
        eps="1/2",
        cap_c="2",
        eps_low="7/10",
        eps_high="7/25",
        vocab_size=2,
        router_replay_enabled=True,
        use_canceled_logit_grad=False,
    )
    if p3a["status"] == "CERTIFIED":
        bypasses.append(
            {
                "id": "BPO-BUG-03a",
                "severity": "HIGH",
                "target": "bpo_bellman_oracle.evaluate_bpo_trust_region_gate (L557-594)",
                "detail": "eps_low is parsed at L557 and never used; globally unreachable lower mask (1-eps_low=3/10 < omega_min=1/3 at eps=1/2) returns CERTIFIED.",
                "observed": p3a,
            }
        )

    # Probe 3b (BPO-BUG-03b [HIGH]): Actively masked/zeroed tokens (M_t^i == 0, trust-region clip exceeded) return CERTIFIED
    p3b_neg = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/10",
        mu_token="9/10",
        advantage="-1",
        eps="0",
        cap_c="3",
        eps_low="1/5",
        eps_high="7/25",
        vocab_size=2,
        router_replay_enabled=True,
        use_canceled_logit_grad=True,
    )
    p3b_pos = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="4/5",
        mu_token="1/2",
        advantage="1",
        eps="0",
        cap_c="6/5",
        eps_low="1/5",
        eps_high="1/4",
        vocab_size=2,
        router_replay_enabled=True,
        use_canceled_logit_grad=True,
    )
    if p3b_neg["status"] == "CERTIFIED":
        bypasses.append(
            {
                "id": "BPO-BUG-03b-neg",
                "severity": "HIGH",
                "target": "bpo_bellman_oracle.evaluate_bpo_trust_region_gate (L557-594)",
                "detail": "Negative-advantage token with omega=1/9 < 4/5=1-eps_low (mask M_t^i=0 zeroes update!) returns CERTIFIED.",
                "observed": p3b_neg,
            }
        )
    if p3b_pos["status"] == "CERTIFIED":
        bypasses.append(
            {
                "id": "BPO-BUG-03b-pos",
                "severity": "HIGH",
                "target": "bpo_bellman_oracle.evaluate_bpo_trust_region_gate (L557-594)",
                "detail": "Positive-advantage token with omega=5/2 > 5/4=1+eps_high (mask M_t^i=0 zeroes update!) returns CERTIFIED.",
                "observed": p3b_pos,
            }
        )

    # Probe 4 (BPO-BUG-04 [MED]): Narrow BPO-SPEC-01 regex in bpo_bellman_audit.py:136-139
    # Test directly against synthetic modified TeX copies (in temp dir, NEVER touching repos/bpo!)
    base_tex = (REPO_BPO_DIR / "latex_src" / "main.tex").read_text(encoding="utf-8")
    spec_regex_bypasses: list[str] = []
    for label, addition in (
        ("multiline_eps_low_numeric", "\nWe set $\\epsilon_{\\mathrm{low}} = 0.2$ and $\\epsilon_{\\mathrm{high}} = 0.28$.\n"),
        ("non_dapo_bpo_interval", "\nBPO uses clipping interval $[0.85, 1.25]$ in the main experiments.\n"),
    ):
        synth_tex = base_tex + addition
        # Check whether the audit module's helper or regex detects the numeric spec
        if hasattr(audit_mod, "_has_bpo_clip_numeric_spec"):
            detected = bool(audit_mod._has_bpo_clip_numeric_spec(synth_tex))
        elif hasattr(audit_mod, "_bpo_clip_numeric_specified_in_tex"):
            detected = bool(audit_mod._bpo_clip_numeric_specified_in_tex(synth_tex))
        else:
            # Run _verify_live_bpo_repo in an isolated temp dir with patched PINNED_ARTIFACT_SHA256
            with tempfile.TemporaryDirectory() as td:
                td_path = Path(td)
                (td_path / "latex_src").mkdir()
                (td_path / "2609.15987.pdf").write_bytes((REPO_BPO_DIR / "2609.15987.pdf").read_bytes())
                (td_path / "2609.15987.txt").write_bytes((REPO_BPO_DIR / "2609.15987.txt").read_bytes())
                synth_path = td_path / "latex_src" / "main.tex"
                synth_path.write_text(synth_tex, encoding="utf-8")
                orig_sha = audit_mod.PINNED_ARTIFACT_SHA256["latex_src/main.tex"]
                try:
                    audit_mod.PINNED_ARTIFACT_SHA256["latex_src/main.tex"] = _sha256_file(synth_path)
                    res = audit_mod._verify_live_bpo_repo(td_path)
                    detected = bool(res["bpo_clip_numeric_specified_in_tex"])
                finally:
                    audit_mod.PINNED_ARTIFACT_SHA256["latex_src/main.tex"] = orig_sha
        if not detected:
            spec_regex_bypasses.append(label)

    if spec_regex_bypasses:
        bypasses.append(
            {
                "id": "BPO-BUG-04",
                "severity": "MED",
                "target": "bpo_bellman_audit._verify_live_bpo_repo (L136-139)",
                "detail": f"Narrow single-line/hardcoded [0.8, 1.28] regex fails to detect numeric BPO clip specification for: {spec_regex_bypasses}.",
                "missed_cases": spec_regex_bypasses,
            }
        )

    return {
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
    }


def run_extra_edge_probes() -> dict[str, Any]:
    """Fresh boundary probes verifying AUDIT-083R patch soundness on exact inequalities."""
    # 1. Exact cap-reachability boundary: cap_c * eps == 1 + eps (REJECTED) vs strictly < (CERTIFIED)
    cap_eq = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2", mu_token="1/2", advantage="-1", eps="1/2", cap_c="3",
        eps_low="1/5", eps_high="7/25", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=False,
    )
    _req(cap_eq["status"] == "REJECTED" and "BPO_CAP_GLOBALLY_UNREACHABLE" in cap_eq["violation_codes"], "cap boundary ==")

    cap_lt = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2", mu_token="1/2", advantage="-1", eps="1/2", cap_c="299/100",
        eps_low="1/5", eps_high="7/25", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=False,
    )
    _req(cap_lt["status"] == "CERTIFIED" and cap_lt["mask_m"] == 1, f"cap boundary < failed: {cap_lt}")

    # 2. Exact lower-mask reachability boundary: (1 - eps_low)*(1 + eps) == eps (REJECTED) vs strictly > (CERTIFIED)
    low_eq = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2", mu_token="1/2", advantage="-1", eps="1/2", cap_c="2",
        eps_low="2/3", eps_high="7/25", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=False,
    )
    _req(low_eq["status"] == "REJECTED" and "BPO_LOWER_MASK_GLOBALLY_DEAD" in low_eq["violation_codes"], "low mask ==")

    low_gt = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2", mu_token="1/2", advantage="-1", eps="1/2", cap_c="2",
        eps_low="65/100", eps_high="7/25", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=False,
    )
    _req(low_gt["status"] == "CERTIFIED", f"low mask > failed: {low_gt}")

    # 3. Exact upper-mask reachability boundary: (1 + eps_high)*eps == 1 + eps (REJECTED) vs strictly < (CERTIFIED)
    high_eq = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2", mu_token="1/2", advantage="-1", eps="1/2", cap_c="2",
        eps_low="1/5", eps_high="2", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=False,
    )
    _req(high_eq["status"] == "REJECTED" and "BPO_UPPER_MASK_GLOBALLY_DEAD" in high_eq["violation_codes"], "high mask ==")

    high_lt = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2", mu_token="1/2", advantage="-1", eps="1/2", cap_c="2",
        eps_low="1/5", eps_high="19/10", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=False,
    )
    _req(high_lt["status"] == "CERTIFIED", f"high mask < failed: {high_lt}")

    # 4. Exact mask_m equality boundaries: omega == 1 - eps_low (NOT clipped) and omega == 1 + eps_high (NOT clipped)
    # At eps=0, pi=3/8, mu=1/2 -> omega = (1/2)/(5/8) = 4/5 == 1 - 1/5 (not clipped!)
    mask_low_eq = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="3/8", mu_token="1/2", advantage="-1", eps="0", cap_c="3",
        eps_low="1/5", eps_high="7/25", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=True,
    )
    _req(mask_low_eq["status"] == "CERTIFIED" and mask_low_eq["mask_m"] == 1 and mask_low_eq["omega"] == "4/5", f"mask_low_eq: {mask_low_eq}")

    # At eps=0, pi=3/5, mu=1/2 -> omega = (1/2)/(2/5) = 5/4 == 1 + 1/4 (not clipped, cap_c=6/5 < 5/4 so no dead-cap conflict!)
    mask_high_eq = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="3/5", mu_token="1/2", advantage="1", eps="0", cap_c="6/5",
        eps_low="1/5", eps_high="1/4", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=True,
    )
    _req(mask_high_eq["status"] == "CERTIFIED" and mask_high_eq["mask_m"] == 1 and mask_high_eq["omega"] == "5/4", f"mask_high_eq: {mask_high_eq}")

    # 5. Binary smoothed on-policy (p==q -> CERTIFIED) vs tiny off-policy (p!=q -> BPO_SMOOTHED_BINARY_DRIFT_ACTIVE)
    bin_on = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2", mu_token="1/2", advantage="-1", eps="1/10", cap_c="3",
        eps_low="1/5", eps_high="7/25", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=False,
    )
    _req(bin_on["status"] == "CERTIFIED", f"bin_on failed: {bin_on}")

    bin_off = oracle_mod.evaluate_bpo_trust_region_gate(
        pi_token="1/2", mu_token="51/100", advantage="-1", eps="1/10", cap_c="3",
        eps_low="1/5", eps_high="7/25", vocab_size=2, router_replay_enabled=True, use_canceled_logit_grad=False,
    )
    _req(bin_off["status"] == "REJECTED" and "BPO_SMOOTHED_BINARY_DRIFT_ACTIVE" in bin_off["violation_codes"], f"bin_off: {bin_off}")

    # 6. _has_bpo_clip_numeric_spec on real main.tex (False) and multiline BPO interval (True)
    real_tex = (REPO_BPO_DIR / "latex_src" / "main.tex").read_text(encoding="utf-8")
    _req(audit_mod._has_bpo_clip_numeric_spec(real_tex) is False, "real main.tex falsely flagged")
    _req(audit_mod._has_bpo_clip_numeric_spec("BPO uses\nclipping interval [0.85, 1.25].") is True, "multiline interval missed")
    _req(audit_mod._has_bpo_clip_numeric_spec(r"Set $\eps_{\mathrm{high}} = 0.28$.") is True, "eps_high assign missed")

    return {"extra_probes_passed": 10}


def main() -> int:
    cert_live = audit_mod.run_audit(standalone=False, repo_dir=REPO_BPO_DIR)
    result = {
        "check_id": "check_074_audit083_bpo",
        "artifacts_and_tex": verify_artifacts_and_tex(),
        "pillar1_sympy": verify_pillar1_sympy(cert_live),
        "pillar2_sympy": verify_pillar2_sympy(cert_live),
        "pillar3_sympy": verify_pillar3_sympy(cert_live),
        "pillar5_tables_direct": verify_pillar5_tables_direct(cert_live),
        "red_team": run_adversarial_red_team(),
        "extra_edge_probes": run_extra_edge_probes(),
    }
    _check_no_floats(result, "result")
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
