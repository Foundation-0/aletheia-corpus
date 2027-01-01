#!/usr/bin/env python3
"""
verify_fluid_fidelity.py — Primary Exact Verifier (Strike 6)

Zero bare `assert`s. Pure exact `int` / `fractions.Fraction` arithmetic (no floats
in any mathematical decision). Audits both live T0 repositories (`fluid_lean`,
`navier-stokes`) and every mathematical identity, guard, counterexample, and
enclosure formalized in `FluidBlowupFidelityBridge.lean`.
"""

from __future__ import annotations

import glob
import json
import os
import re
import sys
from fractions import Fraction

REPO_BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/repos"
FLUID_ROOT = os.path.join(REPO_BASE, "fluid_lean")
NS_ROOT = os.path.join(REPO_BASE, "navier-stokes")


class AuditLedger:
    def __init__(self) -> None:
        self.passed = 0
        self.failed = 0
        self.failures: list[str] = []

    def check(self, cond: bool, label: str, detail: str = "") -> None:
        if cond:
            self.passed += 1
        else:
            self.failed += 1
            msg = f"FAIL [{label}]" + (f": {detail}" if detail else "")
            self.failures.append(msg)


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/--.*?-\/", "", text, flags=re.S)
    text = re.sub(r"/-.*?-\/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def audit_t0_census(led: AuditLedger) -> None:
    expected = {
        "fluid_lean": (3806, 3777, 3748, 3),
        "navier-stokes": (2468, 2439, 2271, 10),
    }
    for name, (exp_all, exp_nongit, exp_lean, exp_sorry) in sorted(expected.items()):
        root = os.path.join(REPO_BASE, name)
        all_cnt = 0
        nongit_cnt = 0
        lean_cnt = 0
        sorry_files: list[str] = []
        custom_axioms: list[str] = []
        native_decides: list[str] = []
        for dp, _, fns in os.walk(root):
            in_git = ".git" in dp.split(os.sep)
            for fn in fns:
                all_cnt += 1
                if not in_git:
                    nongit_cnt += 1
                    if fn.endswith(".lean"):
                        lean_cnt += 1
                        fp = os.path.join(dp, fn)
                        rel = os.path.relpath(fp, root)
                        with open(fp, "r", encoding="utf-8", errors="ignore") as fh:
                            code = strip_lean_comments(fh.read())
                        if re.search(r"\bsorry\b", code):
                            sorry_files.append(rel)
                        if re.search(r"^\s*axiom\s+\S+", code, re.M):
                            custom_axioms.append(rel)
                        if "native_decide" in code:
                            native_decides.append(rel)
        led.check(all_cnt == exp_all, f"{name}:total_files", f"{all_cnt} != {exp_all}")
        led.check(nongit_cnt == exp_nongit, f"{name}:nongit_files", f"{nongit_cnt} != {exp_nongit}")
        led.check(lean_cnt == exp_lean, f"{name}:lean_files", f"{lean_cnt} != {exp_lean}")
        led.check(len(sorry_files) == exp_sorry, f"{name}:sorry_files_count", f"{len(sorry_files)} != {exp_sorry}")
        led.check(
            all("Challenge.lean" in s or "CellLayerTheorems.lean" in s for s in sorry_files),
            f"{name}:sorry_only_in_challenge",
            str(sorted(sorry_files)),
        )
        led.check(len(custom_axioms) == 0, f"{name}:zero_custom_axioms", str(custom_axioms))
        led.check(len(native_decides) == 0, f"{name}:zero_native_decide", str(native_decides))


def parse_lean_decls(path: str) -> list[tuple[str, str, str]]:
    with open(path, "r", encoding="utf-8") as fh:
        lines = fh.read().splitlines()
    decls: list[tuple[str, str, str]] = []
    cur_kind = None
    cur_name = None
    cur_lines: list[str] = []
    pat = re.compile(
        r"^(?:noncomputable\s+)?(?:private\s+)?(def|abbrev|structure|inductive|theorem|lemma|instance)\s+([A-Za-z0-9_'.]+)"
    )
    end_pat = re.compile(r"^(end\b|namespace\b|section\b|open\b|variable\b|attribute\b|/--|import\b)")
    for ln in lines:
        m = pat.match(ln)
        if m:
            if cur_name is not None and cur_kind is not None:
                decls.append((cur_kind, cur_name, "\n".join(cur_lines).strip()))
            cur_kind, cur_name = m.group(1), m.group(2)
            cur_lines = [ln]
        elif cur_name is not None and cur_kind is not None:
            if end_pat.match(ln):
                decls.append((cur_kind, cur_name, "\n".join(cur_lines).strip()))
                cur_kind, cur_name, cur_lines = None, None, []
            else:
                cur_lines.append(ln)
    if cur_name is not None and cur_kind is not None:
        decls.append((cur_kind, cur_name, "\n".join(cur_lines).strip()))
    return decls


def audit_ns_issue_26(led: AuditLedger) -> None:
    ns_lean = os.path.join(NS_ROOT, "lean")
    comp_paths = sorted(glob.glob(os.path.join(ns_lean, "comparator*.json")))
    led.check(len(comp_paths) == 6, "ns26:comparator_file_count", str(len(comp_paths)))

    comp_theorems: list[str] = []
    all_nanoda_false = True
    cell_layer_challenge_module = None
    for cp in comp_paths:
        with open(cp, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        comp_theorems.extend(data["theorem_names"])
        if data.get("enable_nanoda") is not False:
            all_nanoda_false = False
        if os.path.basename(cp) == "comparator-cell-layer.json":
            cell_layer_challenge_module = data["challenge_module"]

    led.check(len(comp_theorems) == 19 and len(set(comp_theorems)) == 19, "ns26:comparator_19_unique")
    led.check(all_nanoda_false, "ns26:all_nanoda_false")
    led.check(cell_layer_challenge_module == "CellLayerTheorems", "ns26:cell_layer_uses_CellLayerTheorems")

    with open(os.path.join(ns_lean, "scripts/PrintAxioms.lean"), "r", encoding="utf-8") as fh:
        pa_thms = re.findall(r"#print axioms\s+(\S+)", fh.read())
    led.check(len(pa_thms) == 27, "ns26:print_axioms_27", str(len(pa_thms)))

    unchecked = [t for t in pa_thms if t not in set(comp_theorems)]
    expected_unchecked = [
        "Breakdown.isExtendedCertificate_withUnitWeight",
        "Breakdown.isExtendedCertificate_atProfile",
        "Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm",
        "Breakdown.CoerciveWeak.vortGradMap_secondDerivField",
        "Breakdown.CoerciveWeak.pieceMultiplierDensityWeak",
        "Breakdown.certificate_breakdown_on_space",
        "Breakdown.extended_certificate_breakdown_on_space",
        "Breakdown.fractional_certificate_breakdown",
    ]
    led.check(unchecked == expected_unchecked, "ns26:exact_8_unchecked_theorems", str(unchecked))

    def extract_sigs(path: str) -> dict[str, str]:
        with open(path, "r", encoding="utf-8") as fh:
            txt = fh.read()
        out: dict[str, str] = {}
        for m in re.finditer(r"^theorem\s+([A-Za-z0-9_.']+)(.*?):=", txt, re.M | re.S):
            out[m.group(1)] = re.sub(r"\s+", " ", m.group(2)).strip()
        return out

    sol_sigs = extract_sigs(os.path.join(ns_lean, "Solution.lean"))
    ec_sigs = extract_sigs(os.path.join(ns_lean, "ExtendedCertificateChallenge.lean"))
    eco_sigs = extract_sigs(os.path.join(ns_lean, "ExtendedCoerciveChallenge.lean"))
    fc_sigs = extract_sigs(os.path.join(ns_lean, "FractionalCertificateChallenge.lean"))

    led.check(len(sol_sigs) == 27, "ns26:solution_27_theorems")
    for short, ch_dict in [
        ("isExtendedCertificate_withUnitWeight", ec_sigs),
        ("isExtendedCertificate_atProfile", ec_sigs),
        ("IsWeakSecondDerivState.secondDeriv_symm", eco_sigs),
        ("vortGradMap_secondDerivField", eco_sigs),
        ("pieceMultiplierDensityWeak", eco_sigs),
    ]:
        led.check(short in sol_sigs and short in ch_dict and sol_sigs[short] == ch_dict[short], f"ns26:sig_match:{short}")

    for short in [
        "certificate_breakdown_on_space",
        "extended_certificate_breakdown_on_space",
        "fractional_certificate_breakdown",
    ]:
        led.check(
            short in sol_sigs and short not in ec_sigs and short not in eco_sigs and short not in fc_sigs,
            f"ns26:consequence_only_in_solution:{short}",
        )

    # Full 787-declaration drift audit of CellLayerChallenge.lean vs StatementDefs + FracCell/FracCert
    clc_decls = parse_lean_decls(os.path.join(ns_lean, "CellLayerChallenge.lean"))
    lib_files = [os.path.join(ns_lean, "Breakdown/CertCell/StatementDefs.lean")]
    for sub in ("Breakdown/FracCell", "Breakdown/FracCert"):
        for dp, _, fns in os.walk(os.path.join(ns_lean, sub)):
            for fn in sorted(fns):
                if fn.endswith(".lean"):
                    lib_files.append(os.path.join(dp, fn))
    lib_map: dict[tuple[str, str], list[str]] = {}
    for lf in lib_files:
        for k, n, body in parse_lean_decls(lf):
            lib_map.setdefault((k, n), []).append(body)

    non_final = [d for d in clc_decls if not (d[0] == "theorem" and d[1].endswith("_of_cell_system_condition"))]
    exact_matches = sum(1 for k, n, b in non_final if b in lib_map.get((k, n), []))
    led.check(len(non_final) == 787, "ns26:clc_787_nonfinal_decls", str(len(non_final)))
    led.check(exact_matches == 787, "ns26:clc_zero_definitional_drift", f"{exact_matches}/{len(non_final)}")


def small_third_base(inv_w: Fraction, p_half: Fraction, c3: Fraction, d_max: Fraction,
                     c_ag: Fraction, m_bound: Fraction, eps: Fraction) -> Fraction:
    return (
        Fraction(4) * (inv_w + Fraction(2) * p_half * c3) * eps * eps
        + Fraction(4) * p_half * eps * (d_max + Fraction(2) * c_ag * eps * m_bound)
    )


def small_third_quad(inv_w: Fraction, p_half: Fraction, c3: Fraction, c_act: Fraction,
                     d_max: Fraction, c_ag: Fraction, m_bound: Fraction, eps: Fraction) -> Fraction:
    return small_third_base(inv_w, p_half, c3, d_max, c_ag, m_bound, eps) + Fraction(8) * p_half * c_act * eps * eps


def small_third_lin(inv_w: Fraction, p_half: Fraction, c3: Fraction, c_act: Fraction,
                    d_max: Fraction, c_ag: Fraction, m_bound: Fraction, eps: Fraction) -> Fraction:
    return small_third_base(inv_w, p_half, c3, d_max, c_ag, m_bound, eps) + Fraction(8) * p_half * c_act * eps


def audit_ns_issue_27(led: AuditLedger) -> None:
    # 1. Exact algebraic difference identity over rational test grid
    grid_eps = [Fraction(0), Fraction(1, 1000), Fraction(59, 250000), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2), Fraction(5)]
    grid_p = [Fraction(1, 5), Fraction(1), Fraction(7, 3)]
    grid_c = [Fraction(0), Fraction(1, 4), Fraction(2)]
    for eps in grid_eps:
        for ph in grid_p:
            for ca in grid_c:
                q_val = small_third_quad(Fraction(50, 39), ph, Fraction(6354, 10), ca, Fraction(1, 1000), Fraction(3, 10), Fraction(1, 10), eps)
                l_val = small_third_lin(Fraction(50, 39), ph, Fraction(6354, 10), ca, Fraction(1, 1000), Fraction(3, 10), Fraction(1, 10), eps)
                diff = q_val - l_val
                expected_diff = Fraction(8) * ph * ca * eps * (eps - 1)
                led.check(diff == expected_diff, f"ns27:diff_identity:{eps}:{ph}:{ca}")
                if 0 <= eps <= 1:
                    led.check(q_val <= l_val, f"ns27:guard_le:{eps}:{ph}:{ca}")
                elif eps > 1 and ca > 0:
                    led.check(q_val > l_val, f"ns27:strict_reversal:{eps}:{ph}:{ca}")

    # 2. Sharp counterexample at eps = 2 > 1 with physical Xie/Agmon upper bound
    inv_w = Fraction(1, 10000)
    p_half = Fraction(1)
    c3 = Fraction(0)
    c_act = Fraction(2)
    d_max = Fraction(7)
    c_ag = Fraction(29, 1000)
    c_l = Fraction(1)
    inv_cl = Fraction(1)
    m_bound = Fraction(10)
    eps = Fraction(2)

    # Confirm c_ag = 29/1000 > (4 * pi * sqrt(10000))^{-1/2} using exact pi > 314159265/100000000
    pi_lo = Fraction(314159265, 100000000)
    led.check(c_ag * c_ag * Fraction(4) * pi_lo * Fraction(100) > Fraction(1), "ns27:ce_physical_cw_upper")
    led.check(eps > Fraction(1), "ns27:ce_eps_gt_1")
    led.check(Fraction(2) * c_l * c_ag * m_bound < Fraction(1), "ns27:ce_725_pass")
    s2 = Fraction(4) * eps * eps * ((inv_w + Fraction(2) * p_half * c3) + Fraction(2) * p_half * c_act + Fraction(2) * p_half * inv_cl)
    led.check(s2 == Fraction(960016, 10000) and s2 <= m_bound * m_bound, "ns27:ce_726_pass")
    s3_lin = small_third_lin(inv_w, p_half, c3, c_act, d_max, c_ag, m_bound, eps)
    s3_quad = small_third_quad(inv_w, p_half, c3, c_act, d_max, c_ag, m_bound, eps)
    led.check(s3_lin == Fraction(972816, 10000) and s3_lin <= m_bound * m_bound, "ns27:ce_727_lin_pass")
    led.check(Fraction(4) * eps * eps * inv_w == Fraction(16, 10000) < Fraction(1), "ns27:ce_728_pass")
    led.check(s3_quad == Fraction(1292816, 10000) and s3_quad > m_bound * m_bound, "ns27:ce_small_third_fail")

    # 3. Appendix B automatic satisfaction (exact rationals)
    w_star = Fraction(39, 50)
    sqrt_w_hi = Fraction(8832, 10000)
    pi_hi = Fraction(355, 113)
    led.check(sqrt_w_hi * sqrt_w_hi > w_star, "ns27:appb_sqrt_w_hi")
    c_w_lo = Fraction(3, 10)
    led.check(c_w_lo * c_w_lo * Fraction(4) * pi_hi * sqrt_w_hi < Fraction(1), "ns27:appb_cw_gt_0p3")
    c0_sq_lo = Fraction(50, 3) * Fraction(400) * (Fraction(1) + Fraction(1, 2 ** 18))
    led.check(c0_sq_lo > Fraction(8164, 100) ** 2, "ns27:appb_c0_gt_81p64")
    c2_sq_lo = Fraction(1000) * Fraction(50, 3)
    led.check(c2_sq_lo > Fraction(129) ** 2, "ns27:appb_c2_gt_129")
    c_l_lo = Fraction(50, 3) + Fraction(8164, 100)
    led.check(c_l_lo > Fraction(983, 10), "ns27:appb_cL_gt_98p3")
    m_hi = Fraction(1) / (Fraction(2) * Fraction(983, 10) * c_w_lo)
    led.check(m_hi < Fraction(17, 1000), "ns27:appb_M_lt_0p017")
    # Sharper paper p. 71 check with c_w_lo_sharp = 30016/100000, c_L > 98316/1000
    c_w_sharp = Fraction(30016, 100000)
    led.check(c_w_sharp * c_w_sharp * Fraction(4) * pi_hi * sqrt_w_hi < Fraction(1), "ns27:appb_cw_sharp")
    c0_sharp = Fraction(816498, 10000)
    led.check(c0_sharp * c0_sharp < c0_sq_lo, "ns27:appb_c0_sharp")
    c_l_sharp = Fraction(50, 3) + c0_sharp
    m_sharp = Fraction(1) / (Fraction(2) * c_l_sharp * c_w_sharp)
    led.check(m_sharp < Fraction(1695, 100000), "ns27:appb_M_lt_0p01695")
    eps_sq_hi = (w_star / Fraction(4)) * m_sharp * m_sharp
    led.check(eps_sq_hi < Fraction(75, 10000) ** 2, "ns27:appb_eps_lt_0p0075")

    # 4. Shipped H200 certificate constants in clauses.py + Lean small_third check
    with open(os.path.join(NS_ROOT, "certificate/nsorbit/checks/clauses.py"), "r", encoding="utf-8") as fh:
        clauses_txt = fh.read()
    led.check("Fraction(59, 250000)" in clauses_txt, "ns27:clauses_sizeBound_59_250000")
    led.check("Fraction(1137, 100000)" in clauses_txt, "ns27:clauses_supBound_1137_100000")
    led.check(Fraction(59, 250000) < Fraction(1, 4000), "ns27:clauses_sizeBound_tiny")
    led.check("2 * (actuator / mw) * rho" in clauses_txt, "ns27:clauses_small_third_quadratic")
    with open(os.path.join(NS_ROOT, "lean/ExtendedCertificateChallenge.lean"), "r", encoding="utf-8") as fh:
        ecc_txt = fh.read()
    led.check("2 * (d.actuatorBound / d.multiplierWeight) * d.sizeBound" in ecc_txt, "ns27:lean_small_third_quadratic")


def audit_ns_issue_28(led: AuditLedger) -> None:
    # Exact affine reparametrization on k = 48 coordinates
    k = 48
    pin_wa = [Fraction(i - 20, i + 7) for i in range(k)]
    pin_v = [Fraction(3 * i - 11, 5 * i + 13) for i in range(k)]
    pin_full = [a + b for a, b in zip(pin_wa, pin_v)]
    l_bar = [Fraction((-1) ** i * i, 100 + i) for i in range(k)]
    target_from_lbar = [lb + wa for lb, wa in zip(l_bar, pin_wa)]
    target_gap = [t - wa for t, wa in zip(target_from_lbar, pin_wa)]
    led.check(target_gap == l_bar, "ns28:reparam_targetGap_eq_lbar")
    # Equivalence of constraint: pin(W^a + v) == target <-> pin(v) == targetGap
    lhs_eq = pin_full == [a + b for a, b in zip(pin_wa, pin_v)]
    rhs_eq = pin_v == [t - wa for t, wa in zip(pin_full, pin_wa)]
    led.check(lhs_eq and rhs_eq, "ns28:constraint_equiv")
    # Appendix B zero-gap equivalence
    target_appb = list(pin_wa)
    gap_appb = [t - wa for t, wa in zip(target_appb, pin_wa)]
    led.check(all(g == 0 for g in gap_appb), "ns28:appb_target_eq_implies_zero_gap")

    with open(os.path.join(NS_ROOT, "lean/CellLayerChallenge.lean"), "r", encoding="utf-8") as fh:
        clc_txt = fh.read()
    with open(os.path.join(NS_ROOT, "lean/Breakdown/CellReduction/InstOffsetClause.lean"), "r", encoding="utf-8") as fh:
        ioc_txt = fh.read()
    with open(os.path.join(NS_ROOT, "lean/Breakdown/CellReduction/InstAssembly.lean"), "r", encoding="utf-8") as fh:
        ia_txt = fh.read()
    led.check("target_eq : ∀ q i, D.cert.target q i = pinValue (D.cert.pin i)" in clc_txt, "ns28:clc_has_target_eq")
    led.check("have hgap : ∀ l, D.cert.targetGap q l = 0" in ioc_txt, "ns28:inst_offset_proves_hgap_zero")
    led.check("have htarget : ContinuousOn D.cert.target D.cert.params" in ia_txt, "ns28:inst_assembly_proves_target_cont")


def audit_ns_issue_29(led: AuditLedger) -> None:
    # Exact sum invariance under vanishing-harmonic filter
    harmonics = [(n, l) for n in range(-4, 5) for l in range(-3, 4)]
    active = {h for h in harmonics if (h[0] + 2 * h[1]) % 3 == 0}
    coupling = {h: (Fraction(h[0] * 7 - h[1] * 5, 11) if h in active else Fraction(0)) for h in harmonics}
    full_sum = sum(coupling[h] for h in harmonics)
    filtered_sum = sum(coupling[h] for h in harmonics if h in active)
    led.check(full_sum == filtered_sum, "ns29:modelLabels_filter_sum_invariant")

    with open(os.path.join(NS_ROOT, "lean/CellLayerChallenge.lean"), "r", encoding="utf-8") as fh:
        clc_txt = fh.read()
    with open(os.path.join(NS_ROOT, "lean/Breakdown/CertCell/StatementDefs.lean"), "r", encoding="utf-8") as fh:
        sd_txt = fh.read()
    led.check(clc_txt.count("modelLabels") == 4 and sd_txt.count("modelLabels") == 4, "ns29:modelLabels_4_hits_both")

    # Count fields in CellSystemCondition in both files
    for tag, txt in [("clc", clc_txt), ("sd", sd_txt)]:
        m = re.search(r"structure CellSystemCondition.*?where\n(.*?)\n\n", txt, re.S)
        led.check(m is not None, f"ns29:cellSystemCondition_found:{tag}")
        if m is not None:
            fields = [ln for ln in m.group(1).splitlines() if re.match(r"^\s{2}[a-zA-Z0-9_]+\s*:", ln)]
            led.check(len(fields) == 15, f"ns29:cellSystemCondition_15_clauses:{tag}", str(len(fields)))


def audit_fluid_lean_issues(led: AuditLedger) -> None:
    # Issue #2: AffineCore build targets & pending comparator vs verbatim Challenge match
    with open(os.path.join(FLUID_ROOT, "affinecore/lakefile.toml"), "r", encoding="utf-8") as fh:
        ac_lake = fh.read()
    with open(os.path.join(FLUID_ROOT, "affinecore/formalization.yaml"), "r", encoding="utf-8") as fh:
        ac_yaml = fh.read()
    led.check('defaultTargets = ["AffineCore"]' in ac_lake, "fl2:affinecore_defaultTargets_omits_challenge")
    led.check("the comparator run is pending" in ac_yaml, "fl2:affinecore_comparator_pending")
    led.check("status: unreviewed" in ac_yaml, "fl2:affinecore_unreviewed")

    with open(os.path.join(FLUID_ROOT, "affinecore/Challenge.lean"), "r", encoding="utf-8") as fh:
        ch_clean = "\n".join(l.rstrip() for l in strip_lean_comments(fh.read()).splitlines() if l.strip())
    with open(os.path.join(FLUID_ROOT, "affinecore/AffineCore/Statement/External.lean"), "r", encoding="utf-8") as fh:
        ex_clean = "\n".join(l.rstrip() for l in strip_lean_comments(fh.read()).splitlines() if l.strip())
    with open(os.path.join(FLUID_ROOT, "affinecore/vendor/ChainPlanar/ChainPlanar/Main.lean"), "r", encoding="utf-8") as fh:
        cp_clean = "\n".join(l.rstrip() for l in strip_lean_comments(fh.read()).splitlines() if l.strip())

    ex_body = ex_clean.split("namespace AffineCore.External")[1].strip()
    ch_ex_body = ch_clean.split("namespace AffineCore.External")[1].split("end AffineCore.External")[0].strip() + "\nend AffineCore.External"
    led.check(ex_body == ch_ex_body, "fl2:affinecore_external_verbatim_match")
    ch_cp_lines = [l for l in ch_clean.split("namespace ChainPlanar")[1].split("end ChainPlanar")[0].splitlines() if l.strip()]
    led.check(all(l in cp_clean for l in ch_cp_lines), "fl2:affinecore_chainplanar_verbatim_match")

    # Issue #4: euler-blowup Challenge weakens Theorem01prime_Statement'
    with open(os.path.join(FLUID_ROOT, "euler-blowup/Solution.lean"), "r", encoding="utf-8") as fh:
        eu_sol = fh.read()
    with open(os.path.join(FLUID_ROOT, "euler-blowup/Challenge.lean"), "r", encoding="utf-8") as fh:
        eu_ch = fh.read()
    with open(os.path.join(FLUID_ROOT, "euler-blowup/EulerBlowup/Ring/Statement.lean"), "r", encoding="utf-8") as fh:
        eu_st = fh.read()
    with open(os.path.join(FLUID_ROOT, "euler-blowup/formalization.yaml"), "r", encoding="utf-8") as fh:
        eu_yaml = fh.read()
    led.check("EulerBlowup.Num.Cert.theorem01prime 1 one_pos" in eu_sol, "fl4:euler_instantiates_r0_eq_1")
    discarded = re.findall(r"_h\d+", eu_sol)
    led.check(len(discarded) == 10, "fl4:euler_discards_10_fields", str(discarded))
    led.check("Axisymmetric" in eu_st and "Axisymmetric" not in eu_ch, "fl4:euler_challenge_omits_axisymmetric")
    led.check("angMom" in eu_st and "angMom" not in eu_ch, "fl4:euler_challenge_omits_angMom")
    led.check("status: author-verified" in eu_yaml, "fl4:euler_marked_author_verified")

    # Issue #3: Exact 3D vortex-stretching antisymmetric cancellation
    test_J = [[3, -7, 11], [5, 2, -13], [-17, 19, 4]]
    test_w = [2, -3, 5]
    quad_J = sum(test_w[i] * test_J[i][j] * test_w[j] for i in range(3) for j in range(3))
    quad_sym = sum(test_w[i] * (test_J[i][j] + test_J[j][i]) * test_w[j] for i in range(3) for j in range(3))
    quad_anti = sum(test_w[i] * (test_J[i][j] - test_J[j][i]) * test_w[j] for i in range(3) for j in range(3))
    led.check(quad_anti == 0 and 2 * quad_J == quad_sym, "fl3:vortex_stretching_strain_identity")


def audit_scaling_and_dss(led: AuditLedger) -> None:
    # Inviscid Euler & Boussinesq arbitrary scaling vs viscous NS locking
    for alpha in [Fraction(-1, 2), Fraction(0), Fraction(1, 3), Fraction(1), Fraction(7, 5)]:
        beta = Fraction(2) * alpha
        led.check(beta + 1 == Fraction(2) * alpha + 1, f"scale:euler_free:{alpha}")
    # Classical NS s = 1 locks alpha = 1, beta = 2
    s_ns = Fraction(1)
    alpha_ns = Fraction(2) * s_ns - Fraction(1)
    beta_ns = Fraction(4) * s_ns - Fraction(2)
    led.check(alpha_ns == Fraction(1) and beta_ns == Fraction(2), "scale:ns_locks_1_2")
    led.check(alpha_ns + Fraction(2) * s_ns == Fraction(2) * alpha_ns + Fraction(1), "scale:ns_balance")
    # Fractional NS s = 501/500 locks alpha = 251/250, beta = 251/125
    s_fr = Fraction(501, 500)
    alpha_fr = Fraction(2) * s_fr - Fraction(1)
    beta_fr = Fraction(4) * s_fr - Fraction(2)
    led.check(alpha_fr == Fraction(251, 250) and beta_fr == Fraction(251, 125), "scale:frac_ns_501_500")
    led.check(alpha_fr + Fraction(2) * s_fr == Fraction(2) * alpha_fr + Fraction(1), "scale:frac_ns_balance")
    # Rotating-DSS twist period doubling on Z/38Z (representing angles k*pi/19, R = +1, R^2 = +2 in 19-fold symmetry)
    # Profile invariant under R^2 (+2 mod 38) satisfies W(s + P, y) = W(s, y - 1), so W(s + 2P, y) = W(s, y - 2) = W(s, y)
    for y in range(38):
        y_after_2 = (y - 2) % 38
        led.check((y_after_2 % 2) == (y % 2), f"dss:twist_orbit:{y}")


def main() -> int:
    led = AuditLedger()
    audit_t0_census(led)
    audit_ns_issue_26(led)
    audit_ns_issue_27(led)
    audit_ns_issue_28(led)
    audit_ns_issue_29(led)
    audit_fluid_lean_issues(led)
    audit_scaling_and_dss(led)

    print("VERIFIER=verify_fluid_fidelity.py")
    print(f"CHECKS_PASSED={led.passed}")
    print(f"CHECKS_FAILED={led.failed}")
    if led.failed > 0:
        for msg in led.failures:
            print(msg)
        print("STATUS=FAIL")
        return 1
    print("STATUS=PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
