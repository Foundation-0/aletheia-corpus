"""Independent zero-shared-code SymPy + vault + adversarial check for AUDIT-095
(Wave 3b Lane C: bayt-al-hikma-veins-and-branches).

Pure read-only verification. Zero bare assert statements. Zero floats in JSON output.
Runs bit-identically under -B, -O -B, and -B -W error.
"""

import copy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile

import sympy as sp
from sympy.ntheory.continued_fraction import continued_fraction_convergents, continued_fraction_periodic

WORK_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/wave3/bayt-al-hikma-veins-and-branches")
SYMBIOSIS_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis")

EXPECTED_FILES = (
    "bayt_al_hikma_veins_certifier.py",
    "test_bayt_al_hikma_veins_r5.py",
    "bayt_al_hikma_veins_certificate.json",
    "BAYT_AL_HIKMA_VEINS_AND_BRANCHES_REPORT.md",
)

EXPECTED_VAULT = {
    "wave3/bayt-al-hikma-polymaths/bayt_al_hikma_polymath_certificate.json": (
        8591,
        "c052a62a77182fe0ec11accf9e8836e7df935a2aa62fd5f338442f2680a8d4d3",
    ),
    "wave3/bayt-al-hikma-arabic/arabic_continuum_certificate.json": (
        12999,
        "aa8608057664961c25c18dd52af0b98c25a2d990268e64d5e30547beb8ab16ec",
    ),
    "round10/portals/continuum/pr_1_files/continuum.md": (
        10121,
        "516f6080563f223a4d8da437d37aaff479988f08f9079bfa48116cbb4fdc3150",
    ),
}

MD_LINK_RE = re.compile(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]*)?\)")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def find_floats(obj, path="$"):
    hits = []
    if isinstance(obj, (float, complex)):
        hits.append(path)
    elif isinstance(obj, dict):
        for k, v in obj.items():
            hits.extend(find_floats(k, f"{path}.<k>"))
            hits.extend(find_floats(v, f"{path}.{k}"))
    elif isinstance(obj, (list, tuple)):
        for i, item in enumerate(obj):
            hits.extend(find_floats(item, f"{path}[{i}]"))
    return hits


def fundamental_pell_sympy(D: int) -> tuple[int, int]:
    """Compute minimal positive fundamental solution (x, y) to x^2 - D*y^2 = 1 via SymPy CF."""
    cf = continued_fraction_periodic(0, 1, D)
    a0, period = cf[0], cf[1]
    L = len(period)
    seq = [a0] + (period[:-1] if L % 2 == 0 else period + period[:-1])
    convs = list(continued_fraction_convergents(seq))
    p = convs[-1]
    return int(p.p), int(p.q)


def verify_pillars_sympy(cert: dict) -> dict:
    # Pillar 1: Brahmagupta cyclic quad, Bhavana, Pell D=92 & D=61, Heron, Archimedes, Apollonius
    p1 = cert["pillar1_tributary_veins"]
    V = [(15, 0), (0, 36), (-48, 0), (0, -20)]
    dists = [
        sp.sqrt((V[(i + 1) % 4][0] - V[i][0]) ** 2 + (V[(i + 1) % 4][1] - V[i][1]) ** 2)
        for i in range(4)
    ]
    a, b, c, d = dists
    s = (a + b + c + d) / 2
    K = sp.sqrt((s - a) * (s - b) * (s - c) * (s - d))
    e_diag = sp.Integer(15 + 48)
    f_diag = sp.Integer(36 + 20)
    e_form = sp.sqrt(((a * c + b * d) * (a * d + b * c)) / (a * b + c * d))
    f_form = sp.sqrt(((a * c + b * d) * (a * b + c * d)) / (a * d + b * c))
    R = sp.sqrt(a**2 + c**2) / 2
    # Perpendicular-bisector check: vector AD = (15, 20), midpoint BC = (-24, 18)
    perp_dot = sp.Integer(15) * (-24) + sp.Integer(20) * 18

    # Symbolic Bhavana norm multiplicativity
    x1, y1, x2, y2, Dsym = sp.symbols("x1 y1 x2 y2 D")
    bhavana_id = sp.expand(
        (x1**2 - Dsym * y1**2) * (x2**2 - Dsym * y2**2)
        - ((x1 * x2 + Dsym * y1 * y2) ** 2 - Dsym * (x1 * y2 + x2 * y1) ** 2)
    )
    pell92 = fundamental_pell_sympy(92)
    pell61 = fundamental_pell_sympy(61)

    # Heron d=0 + sqrt(720)
    hs = sp.Rational(13 + 14 + 15, 2)
    heron_k = sp.sqrt((hs - 13) * (hs - 14) * (hs - 15) * hs)
    hx = sp.Rational(27, 1)
    for _ in range(3):
        hx = (hx + sp.Rational(720, 1) / hx) / 2
    hlo = sp.Rational(720, 1) / hx
    heron_ok = (heron_k == 84 and hlo**2 < 720 < hx**2)

    # Archimedes 96-gon exact trig vs [223/71, 22/7]
    arch_in = sp.N(96 * sp.sin(sp.pi / 96), 30)
    arch_out = sp.N(96 * sp.tan(sp.pi / 96), 30)
    arch_ok = (sp.Rational(223, 71) < arch_in < sp.pi < arch_out < sp.Rational(22, 7))

    # Apollonius ellipse (x/5)^2 + (y/4)^2 = 1 at P=(3, 16/5)
    px, py = sp.Rational(3, 1), sp.Rational(16, 5)
    f1, f2 = (sp.Integer(3), sp.Integer(0)), (sp.Integer(-3), sp.Integer(0))
    d1 = sp.sqrt((px - f1[0]) ** 2 + (py - f1[1]) ** 2)
    d2 = sp.sqrt((px - f2[0]) ** 2 + (py - f2[1]) ** 2)
    # Inward normal proportional to (-px/25, -py/16) = (-3/25, -1/5)
    nvec = sp.Matrix([-px / 25, -py / 16])
    u1 = sp.Matrix([f1[0] - px, f1[1] - py]) / d1
    u2 = sp.Matrix([f2[0] - px, f2[1] - py]) / d2
    apoll_ok = (
        (px / 5) ** 2 + (py / 4) ** 2 == 1
        and d1 == sp.Rational(16, 5)
        and d2 == sp.Rational(34, 5)
        and d1 + d2 == 10
        and nvec.dot(u1) == nvec.dot(u2)
        and nvec.dot(u1) > 0
    )

    p1_ok = (
        dists == [39, 60, 52, 25]
        and s == 88
        and K == 1764
        and e_form == e_diag == 63
        and f_form == f_diag == 56
        and e_diag * f_diag == a * c + b * d == 3528
        and R == sp.Rational(65, 2)
        and perp_dot == 0
        and bhavana_id == 0
        and pell92 == (1151, 120)
        and pell61 == (1766319049, 226153980)
        and p1["brahmagupta_bhavana_and_chakravala"]["pell_D92_fundamental"] == list(pell92)
        and p1["brahmagupta_bhavana_and_chakravala"]["pell_D61_fundamental"] == list(pell61)
        and p1["brahmagupta_bhavana_and_chakravala"]["chakravala_D61_steps"] == 14
        and heron_ok
        and arch_ok
        and apoll_ok
    )

    # Pillar 2: Symbolic Ibn al-Shatir <-> Copernicus equivalence & al-Ghazali <-> Ibn Rushd
    p2 = cert["pillar2_shatir_copernicus_and_ghazali_rushd"]
    ptol_r = sp.Rational(65 * 60 + 15, 34 * 60 + 7)
    sh_r = sp.Rational(60 + 8, 60 - 8)
    cop_r = sp.Rational(10000 + 1097 + 237, 10000 - 1097 - 237)
    l1_diff = abs(sp.Rational(79, 720) - sp.Rational(1097, 10000)) + abs(
        sp.Rational(17, 720) - sp.Rational(237, 10000)
    )

    # Symbolic proof over all real angles (a_sym, e_sym) and radii (r1_sym, r2_sym)
    a_sym, e_sym, r1_s, r2_s, amp_s = sp.symbols("a e r1 r2 A", real=True)
    zs_x = 1 + r1_s * sp.cos(a_sym) - r2_s * sp.cos(a_sym - 2 * e_sym)
    zs_y = -r1_s * sp.sin(a_sym) + r2_s * sp.sin(a_sym - 2 * e_sym)
    zc_x = 1 + (r1_s - r2_s * sp.cos(2 * e_sym)) * sp.cos(a_sym) - r2_s * sp.sin(2 * e_sym) * sp.sin(a_sym)
    zc_y = -(r1_s - r2_s * sp.cos(2 * e_sym)) * sp.sin(a_sym) - r2_s * sp.sin(2 * e_sym) * sp.cos(a_sym)
    lunar_sym_zero = (sp.simplify(sp.expand_trig(zs_x - zc_x)) == 0 and sp.simplify(sp.expand_trig(zs_y - zc_y)) == 0)
    tusi_x = (amp_s / 2) * sp.cos(2 * e_sym) + (amp_s / 2) * sp.cos(-2 * e_sym)
    tusi_y = (amp_s / 2) * sp.sin(2 * e_sym) + (amp_s / 2) * sp.sin(-2 * e_sym)
    tusi_sym_zero = (sp.simplify(tusi_x - amp_s * sp.cos(2 * e_sym)) == 0 and sp.simplify(tusi_y) == 0)

    # Causal witness exact SymPy check
    pu1 = sp.Rational(1, 2)
    pu0 = 1 - pu1
    pf1, pf0, pc1, pc0 = sp.Rational(4, 5), sp.Rational(1, 5), sp.Rational(4, 5), sp.Rational(1, 5)
    p11 = pu1 * pf1 * pc1 + pu0 * pf0 * pc0
    p10 = pu1 * pf1 * (1 - pc1) + pu0 * pf0 * (1 - pc0)
    p01 = pu1 * (1 - pf1) * pc1 + pu0 * (1 - pf0) * pc0
    p00 = pu1 * (1 - pf1) * (1 - pc1) + pu0 * (1 - pf0) * (1 - pc0)
    ate_rushd = p11 / (p11 + p10) - p01 / (p01 + p00)
    # Confounded do(F): P(C=1|do(F=f)) = pu1*pc1 + pu0*pc0 independent of f -> ATE == 0
    ate_ghaz = (pu1 * pc1 + pu0 * pc0) - (pu1 * pc1 + pu0 * pc0)

    p2_ok = (
        ptol_r == sp.Rational(3915, 2047)
        and sh_r == sp.Rational(17, 13)
        and cop_r == sp.Rational(5667, 4333)
        and l1_diff == sp.Rational(1, 9000)
        and p2["shatir_copernicus_lunar_and_mercury"]["ptolemy_distance_ratio"] == "3915/2047"
        and p2["shatir_copernicus_lunar_and_mercury"]["shatir_distance_ratio"] == "17/13"
        and p2["shatir_copernicus_lunar_and_mercury"]["copernicus_distance_ratio"] == "5667/4333"
        and p2["shatir_copernicus_lunar_and_mercury"]["published_param_l1_diff"] == "1/9000"
        and lunar_sym_zero
        and tusi_sym_zero
        and (p11, p10, p01, p00) == (sp.Rational(17, 50), sp.Rational(4, 25), sp.Rational(4, 25), sp.Rational(17, 50))
        and ate_rushd == sp.Rational(9, 25)
        and ate_ghaz == 0
    )

    # Pillar 3: Al-Kashi Banach sin(1 deg) & 3*2^28-gon pi
    p3 = cert["pillar3_kashi_banach_and_pi"]
    sin3_rad = ((sp.sqrt(6) + sp.sqrt(2)) * (sp.sqrt(5) - 1) - (sp.sqrt(6) - sp.sqrt(2)) * sp.sqrt(10 + 2 * sp.sqrt(5))) / 16
    sin3_exact_id = (sp.simplify(sp.sin(sp.pi / 60) - sin3_rad) == 0)
    x_s, s3_s = sp.symbols("x s3", real=True)
    T_expr = (s3_s + 4 * x_s**3) / 3
    T_prime = sp.diff(T_expr, x_s)
    lip_at_hi = T_prime.subs(x_s, sp.Rational(1, 50))
    # Independent 50-digit SymPy sexagesimal digits of sin(1 deg) and 2*pi
    sin1_val = sp.N(sp.sin(sp.pi / 180), 50)
    cur = sin1_val
    sin1_sex = []
    for _ in range(10):
        cur *= 60
        dig = int(sp.floor(cur))
        sin1_sex.append(dig)
        cur -= dig
    kashi_1427 = sum(sp.Rational(d_i, 60 ** (idx + 1)) for idx, d_i in enumerate([1, 2, 49, 43, 11, 14, 44, 16, 26, 17]))
    sin1_kashi_diff_ok = bool(abs(sin1_val - kashi_1427) < sp.Rational(1, 10**17))

    # 3*2^28-gon exact SymPy trig verification
    N_kashi = 3 * (1 << 28)
    kashi_1424_2pi = 6 + sum(
        sp.Rational(d_i, 60 ** (idx + 1)) for idx, d_i in enumerate([16, 59, 28, 1, 34, 51, 46, 14, 50])
    )
    twopi_lo_cert = 6 + sum(
        sp.Rational(d_i, 60 ** (idx + 1))
        for idx, d_i in enumerate(p3["kashi_3_times_2_28_gon_pi"]["twopi_lo_sexagesimal"][1:])
    )
    twopi_hi_cert = 6 + sum(
        sp.Rational(d_i, 60 ** (idx + 1))
        for idx, d_i in enumerate(p3["kashi_3_times_2_28_gon_pi"]["twopi_hi_sexagesimal"][1:])
    )
    # Note: truncating twopi_hi_sexagesimal to 10 places drops a tiny positive tail (< 60^-10)
    twopi_hi_upper = twopi_hi_cert + sp.Rational(1, 60**10)
    twopi_true = sp.N(2 * sp.pi, 50)
    pi_str_16 = str(sp.N(sp.pi, 30))[:18]

    p3_ok = (
        sin3_exact_id
        and lip_at_hi == sp.Rational(1, 625)
        and sin1_sex == [1, 2, 49, 43, 11, 14, 44, 16, 26, 18]
        and p3["kashi_banach_sin1_cubic"]["sin1_sexagesimal_10places_exact"] == sin1_sex
        and sin1_kashi_diff_ok
        and N_kashi == 805306368 == p3["kashi_3_times_2_28_gon_pi"]["polygon_sides"]
        and bool(twopi_lo_cert < twopi_true < twopi_hi_upper)
        and bool(twopi_lo_cert < kashi_1424_2pi < twopi_hi_upper)
        and pi_str_16 == "3.1415926535897932"
        and p3["kashi_3_times_2_28_gon_pi"]["pi_lo_dec16"] == pi_str_16
        and p3["kashi_3_times_2_28_gon_pi"]["pi_hi_dec16"] == pi_str_16
    )

    # Pillar 4: Al-Farabi 11-limit acoustic continuum vs 12-TET
    p4 = cert["pillar4_farabi_acoustic_continuum"]
    ratios = {
        "neutral_three_quarter_12_11": sp.Rational(12, 11),
        "zalzal_neutral_third_27_22": sp.Rational(27, 22),
        "whole_tone_9_8": sp.Rational(9, 8),
        "fourth_4_3": sp.Rational(4, 3),
        "fifth_3_2": sp.Rational(3, 2),
        "complement_88_81": sp.Rational(88, 81),
    }
    cents_ok = True
    for k, q in ratios.items():
        c_exact = sp.N(1200 * sp.log(q, 2), 30)
        c_fl = int(sp.floor(c_exact))
        row = p4["intervals"][k]
        nearest_100 = int(((c_fl + 50) // 100) * 100)
        true_defect = abs(c_exact - nearest_100)
        if not (
            row["cents_interval"] == [c_fl, c_fl + 1]
            and row["nearest_12tet_cents"] == nearest_100
            and row["exact_in_12tet"] is False
            and bool(true_defect >= row["min_12tet_rounding_defect_cents"])
        ):
            cents_ok = False
    p4_ok = (
        sp.Rational(9, 8) * sp.Rational(12, 11) == sp.Rational(27, 22)
        and sp.Rational(9, 8) * sp.Rational(12, 11) * sp.Rational(88, 81) == sp.Rational(4, 3)
        and sp.Rational(12, 11) * sp.Rational(11, 10) * sp.Rational(10, 9) == sp.Rational(4, 3)
        and (sp.Rational(3, 2) ** 12) / (2**7) == sp.Rational(531441, 524288)
        and p4["pythagorean_comma"] == "531441/524288"
        and cents_ok
    )

    return {
        "pillar1_sympy_ok": bool(p1_ok),
        "pillar2_sympy_ok": bool(p2_ok),
        "pillar3_sympy_ok": bool(p3_ok),
        "pillar4_sympy_ok": bool(p4_ok),
    }


def run_adversarial_probes() -> dict:
    sys.path.insert(0, str(WORK_DIR))
    import bayt_al_hikma_veins_certifier as V

    # Standalone vs Live body parity
    live = V.build_certificate(symbiosis_root=SYMBIOSIS_ROOT)
    st = V.build_certificate(symbiosis_root=None)
    body_parity = (
        {k: v for k, v in live.items() if k not in ("vault_cross_links", "certificate_sha256")}
        == {k: v for k, v in st.items() if k not in ("vault_cross_links", "certificate_sha256")}
    )

    probes = {}
    bypasses = {}

    # Informational non-blocking helper edge observations
    info_notes = {}
    try:
        V.run_chakravala_exact(-5)
        bypasses["chakravala_neg_D_accepted"] = True
    except V.VeinsAuditError:
        info_notes["chakravala_neg_D_exception"] = "VeinsAuditError"
    except ValueError:
        info_notes["chakravala_neg_D_exception"] = "ValueError_before_require"
    info_notes["frac_dec_neg_tiny"] = V.frac_dec(Fraction(-1, 10**9), 6)

    # P3: archimedean_polygon_pi_bracket conservative underflow safety
    arch_small = V.archimedean_polygon_pi_bracket(doublings=27, scale_exp=12)
    probes["arch_small_scale_still_brackets_pi"] = (
        arch_small["pi_lo"] <= Fraction(314159265, 10**8) <= arch_small["pi_hi"]
    )

    # P4..P15: Exhaustive adversarial probes on certify_extended_polymath_dag
    nodes_ok = [
        {"node_id": "t1", "name": "T1", "birth_year": 500, "death_year": 560, "tier": "tributary", "city": "A", "primary_work": "W"},
        {"node_id": "c1", "name": "C1", "birth_year": 800, "death_year": 860, "tier": "core", "city": "B", "primary_work": "W"},
        {"node_id": "c2", "name": "C2", "birth_year": 810, "death_year": 870, "tier": "core", "city": "B", "primary_work": "W"},
        {"node_id": "b1", "name": "B1", "birth_year": 1250, "death_year": 1310, "tier": "branch", "city": "C", "primary_work": "W"},
    ]
    edges_ok = [
        {"source": "t1", "target": "c1", "relation": "extended"},
        {"source": "c1", "target": "c2", "relation": "teacher_of"},
        {"source": "c2", "target": "b1", "relation": "extended"},
    ]
    probes["dag_valid_minimal_certified"] = V.certify_extended_polymath_dag(nodes_ok, edges_ok)["certified"] is True
    # Direct tributary -> branch skipping core fails
    probes["dag_skip_core_rejected"] = (
        V.certify_extended_polymath_dag(
            [nodes_ok[0], nodes_ok[1], nodes_ok[3]],
            [{"source": "t1", "target": "c1", "relation": "extended"}, {"source": "t1", "target": "b1", "relation": "extended"}],
        )["certified"] is False
    )
    # Undirected correspondence cannot bridge tributary->core->branch
    probes["dag_correspondence_not_directed_bridge"] = (
        V.certify_extended_polymath_dag(
            nodes_ok,
            [
                {"source": "t1", "target": "c1", "relation": "extended"},
                {"source": "c1", "target": "c2", "relation": "corresponded_with"},
                {"source": "c2", "target": "b1", "relation": "extended"},
            ],
        )["certified"] is False
    )
    # Backward tier flow rejected
    probes["dag_backward_tier_rejected"] = (
        V.certify_extended_polymath_dag(
            nodes_ok,
            edges_ok + [{"source": "b1", "target": "c2", "relation": "critiqued"}],
        )["certified"] is False
    )
    # 2-cycle rejected
    probes["dag_2cycle_rejected"] = (
        V.certify_extended_polymath_dag(
            nodes_ok,
            [
                {"source": "t1", "target": "c1", "relation": "extended"},
                {"source": "c1", "target": "c2", "relation": "extended"},
                {"source": "c2", "target": "c1", "relation": "extended"},
                {"source": "c2", "target": "b1", "relation": "extended"},
            ],
        )["certified"] is False
    )
    # Reverse-chronology anachronism rejected
    anach_nodes = copy.deepcopy(nodes_ok)
    anach_nodes[2]["birth_year"], anach_nodes[2]["death_year"] = 850, 910
    probes["dag_anachronism_rejected"] = (
        V.certify_extended_polymath_dag(
            anach_nodes,
            [
                {"source": "t1", "target": "c2", "relation": "extended"},
                {"source": "c2", "target": "c1", "relation": "extended"},
                {"source": "c1", "target": "b1", "relation": "extended"},
            ],
        )["certified"] is False
    )
    # Duplicate case-insensitive node_id raises VeinsAuditError
    try:
        dup_nodes = copy.deepcopy(nodes_ok)
        dup_nodes[2]["node_id"] = "C1"
        V.certify_extended_polymath_dag(dup_nodes, edges_ok)
        probes["dag_case_dup_node_rejected"] = False
    except V.VeinsAuditError:
        probes["dag_case_dup_node_rejected"] = True

    # Reverse duplicate correspondence raises VeinsAuditError
    try:
        V.certify_extended_polymath_dag(
            nodes_ok,
            edges_ok + [
                {"source": "c1", "target": "c2", "relation": "corresponded_with"},
                {"source": "c2", "target": "c1", "relation": "corresponded_with"},
            ],
        )
        probes["dag_reverse_dup_corr_rejected"] = False
    except V.VeinsAuditError:
        probes["dag_reverse_dup_corr_rejected"] = True

    # Epoch violations (tributary > 750, core < 750, core > 1150, branch < 1200)
    for idx, yr_k, yr_v, name in (
        (0, "death_year", 751, "epoch_trib_751"),
        (1, "birth_year", 749, "epoch_core_749"),
        (2, "birth_year", 1151, "epoch_core_1151"),
        (3, "birth_year", 1199, "epoch_branch_1199"),
    ):
        en = copy.deepcopy(nodes_ok)
        en[idx][yr_k] = yr_v
        if en[idx]["birth_year"] >= en[idx]["death_year"]:
            en[idx]["death_year"] = en[idx]["birth_year"] + 50
        probes[f"dag_{name}_rejected"] = V.certify_extended_polymath_dag(en, edges_ok)["certified"] is False

    # P16..P22: Adversarial probes on certify_contraction_and_causal_identifiability
    shared_j = {"p11": Fraction(17, 50), "p10": Fraction(4, 25), "p01": Fraction(4, 25), "p00": Fraction(17, 50)}
    base_spec = {
        "domain_lo": Fraction(0, 1), "domain_hi": Fraction(1, 50), "x0": Fraction(1, 100),
        "lipschitz_L": Fraction(1, 625), "step0_gap": Fraction(1, 125),
        "iterations": 7, "target_tol": Fraction(1, 10**18),
        "obs_joint_direct": shared_j, "obs_joint_confounded": shared_j,
        "confounder_p_u1": Fraction(1, 2),
        "confounder_p_f_given_u1": Fraction(4, 5), "confounder_p_f_given_u0": Fraction(1, 5),
        "confounder_p_c_given_u1": Fraction(4, 5), "confounder_p_c_given_u0": Fraction(1, 5),
        "min_ate_separation": Fraction(9, 25),
    }
    probes["unified_valid_certified"] = V.certify_contraction_and_causal_identifiability(base_spec)["certified"] is True
    # Escape domain (x0 = 0 -> x0 - ball < 0)
    s_esc = dict(base_spec, x0=Fraction(0, 1))
    probes["unified_escape_domain_rejected"] = (
        "KASHI_ITERATES_ESCAPE_DOMAIN" in V.certify_contraction_and_causal_identifiability(s_esc)["violations"]
    )
    # Insufficient iterations for target_tol
    s_tol = dict(base_spec, iterations=5)
    probes["unified_tol_unmet_rejected"] = (
        "KASHI_TOLERANCE_NOT_CERTIFIED" in V.certify_contraction_and_causal_identifiability(s_tol)["violations"]
    )
    # Spoofed confounded joint mismatch
    s_spoof = dict(base_spec, confounder_p_c_given_u1=Fraction(3, 5))
    probes["unified_spoofed_conf_joint_rejected"] = (
        "GHAZALI_CONFOUNDED_JOINT_MISMATCH" in V.certify_contraction_and_causal_identifiability(s_spoof)["violations"]
    )
    # Float / bool / degenerate marginal rejected with VeinsAuditError
    for label, mod in (
        ("float_L", {"lipschitz_L": 0.001}),
        ("bool_iters", {"iterations": True}),
        ("degen_marginal", {"obs_joint_direct": {"p11": Fraction(1, 2), "p10": Fraction(1, 2), "p01": Fraction(0, 1), "p00": Fraction(0, 1)}}),
        ("pu1_boundary", {"confounder_p_u1": Fraction(1, 1)}),
    ):
        try:
            V.certify_contraction_and_causal_identifiability(dict(base_spec, **mod))
            probes[f"unified_{label}_rejected"] = False
        except V.VeinsAuditError:
            probes[f"unified_{label}_rejected"] = True

    # P23: Vault tamper test in temp directory
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        for rel in EXPECTED_VAULT:
            dest = tp / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes((SYMBIOSIS_ROOT / rel).read_bytes())
        # Corrupt one byte
        first_rel = next(iter(EXPECTED_VAULT))
        p_corrupt = tp / first_rel
        raw = bytearray(p_corrupt.read_bytes())
        raw[0] ^= 0x01
        p_corrupt.write_bytes(bytes(raw))
        try:
            V.audit_live_vault_anchors(tp)
            probes["vault_1byte_tamper_rejected"] = False
        except V.VeinsAuditError:
            probes["vault_1byte_tamper_rejected"] = True

    return {
        "live_vs_standalone_body_parity": body_parity,
        "probes": probes,
        "probes_passed": sum(1 for v in probes.values() if v),
        "probes_total": len(probes),
        "informational_notes": info_notes,
        "bypasses": bypasses,
        "bypasses_found": sum(1 for v in bypasses.values() if v),
    }


def check_vault_and_report(cert: dict) -> dict:
    vault_ok = {}
    for rel, (exp_len, exp_sha) in EXPECTED_VAULT.items():
        data = (SYMBIOSIS_ROOT / rel).read_bytes()
        anc = cert["vault_cross_links"]["anchors"].get(rel, {})
        vault_ok[rel] = (
            len(data) == exp_len
            and sha256_bytes(data) == exp_sha
            and anc.get("bytes") == exp_len
            and anc.get("sha256") == exp_sha
            and anc.get("verified") is True
        )

    rep_text = (WORK_DIR / "BAYT_AL_HIKMA_VEINS_AND_BRANCHES_REPORT.md").read_text(encoding="utf-8")
    links = MD_LINK_RE.findall(rep_text)
    broken_links = [lk for lk in links if not lk.startswith("http") and not (WORK_DIR / lk).exists()]
    req_tokens = (
        cert["certificate_sha256"],
        "0d1bdb3b13edddbf0b1842931fe2fb93db0ebc03ff5b2f6bbe88f8cedd46d910",
        "1764", "3528", "65/2", "1151", "1,766,319,049", "226,153,980",
        "3915/2047", "17/13", "5667/4333", "1/9000", "9/25",
        "1/625", "805,306,368", "3.1415926535897932", "531441/524288",
        "23", "28", "110/110",
    )
    missing = [t for t in req_tokens if t not in rep_text]
    return {
        "vault_anchors_all_ok": all(vault_ok.values()),
        "vault_anchor_count": len(vault_ok),
        "md_links_checked": len(links),
        "md_broken_links": broken_links,
        "report_missing_tokens": missing,
    }


def main() -> int:
    file_sha256s = {fn: sha256_bytes((WORK_DIR / fn).read_bytes()) for fn in EXPECTED_FILES}
    cert = json.loads((WORK_DIR / "bayt_al_hikma_veins_certificate.json").read_text(encoding="utf-8"))
    float_hits = find_floats(cert)
    sympy_res = verify_pillars_sympy(cert)
    vault_rep = check_vault_and_report(cert)
    adv_res = run_adversarial_probes()

    out = {
        "check_id": "check_086_audit095_bayt_al_hikma_veins",
        "audit_id": "AUDIT-095",
        "deliverable_sha256s": file_sha256s,
        "cert_float_count": len(float_hits),
        "sympy_pillars": sympy_res,
        "vault_and_report": vault_rep,
        "adversarial_red_team": adv_res,
        "overall_clean": (
            len(float_hits) == 0
            and all(sympy_res.values())
            and vault_rep["vault_anchors_all_ok"]
            and len(vault_rep["md_broken_links"]) == 0
            and len(vault_rep["report_missing_tokens"]) == 0
            and adv_res["live_vs_standalone_body_parity"]
            and adv_res["bypasses_found"] == 0
        ),
    }
    if find_floats(out):
        raise RuntimeError("FLOAT_IN_CHECK_OUTPUT")
    sys.stdout.write(json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
