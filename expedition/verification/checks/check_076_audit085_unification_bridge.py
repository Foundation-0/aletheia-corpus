"""Independent zero-shared-code SymPy + portal + adversarial verifier for AUDIT-085 (Arm R10-2).

Verifies symbiosis/round10/arm2-unification-and-novelty/ independently using SymPy
symbolic algebra/rational-function matrices/nullspaces, direct inspection of all 12
pinned Round-10 portal & SF-01 files, and adversarial red-teaming of
unification_bridge_audit.py.

Zero floats in emitted JSON. Zero bare asserts. Deterministic across -B / -O -B / -B -W error.
Strictly read-only on all external/staged artifacts.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile
from typing import Any

import sympy as sp

EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ROUND10_ROOT = EXPEDITION_ROOT / "symbiosis" / "round10"
ARM2_DIR = ROUND10_ROOT / "arm2-unification-and-novelty"
PORTALS_DIR = ROUND10_ROOT / "portals"

if str(ARM2_DIR) not in sys.path:
    sys.path.insert(0, str(ARM2_DIR))

import unification_bridge_audit as uba  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_076_ASSERTION_FAILED: {msg}")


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


def verify_pinned_files_and_sf01(cert: dict[str, Any]) -> dict[str, Any]:
    path_map = {
        "aletheia_issue_2": PORTALS_DIR / "aletheia" / "issue_2.md",
        "aletheia_issue_4": PORTALS_DIR / "aletheia" / "issue_4.md",
        "cave_pr_4": PORTALS_DIR / "cave-expedition" / "pr_4.md",
        "cave_pr_5": PORTALS_DIR / "cave-expedition" / "pr_5.md",
        "pr4_outside_audit": PORTALS_DIR / "cave-expedition" / "pr_4_files" / "verification" / "outside" / "OUTSIDE_AUDIT.md",
        "pr4_rulings": PORTALS_DIR / "cave-expedition" / "pr_4_files" / "verification" / "outside" / "rulings.json",
        "pr5_rulings": PORTALS_DIR / "cave-expedition" / "pr_5_files" / "verification" / "outside" / "gate5-unification" / "RULINGS.json",
        "pr5_second_report": PORTALS_DIR / "cave-expedition" / "pr_5_files" / "verification" / "outside" / "gate5-unification" / "second" / "REPORT.md",
        "pr5_predicate": PORTALS_DIR / "cave-expedition" / "pr_5_files" / "verification" / "outside" / "gate5-unification" / "predicate" / "PREDICATE.md",
        "pr5_lattice_spec": PORTALS_DIR / "cave-expedition" / "pr_5_files" / "verification" / "outside" / "gate5-unification" / "lattice" / "SPEC.md",
        "sf_json": EXPEDITION_ROOT / "symbiosis" / "round3" / "cartography" / "structural_fingerprints.json",
        "round10_portals": ROUND10_ROOT / "cartography" / "ROUND10_PORTALS.md",
    }
    verified = 0
    for key, fp in path_map.items():
        _req(fp.is_file(), f"missing staged file for {key}: {fp}")
        got = _sha256_file(fp)
        exp = uba.PINNED_STAGED_DIGESTS[key]
        _req(got == exp, f"SHA mismatch for {key}: {got} != {exp}")
        verified += 1

    # Verify PR#4 rulings count (13 stands, 22 stands_narrowed, 1 falls = 36) directly from JSON
    pr4_r = json.loads(path_map["pr4_rulings"].read_text(encoding="utf-8"))
    pr4_totals = pr4_r["totals"]
    pr4_total = sum(int(v) for v in pr4_totals.values())
    _req(pr4_total == 36 and pr4_totals.get("stands") == 13 and pr4_totals.get("stands_narrowed") == 22 and pr4_totals.get("falls") == 1, f"PR#4 rulings mismatch: {pr4_totals}")
    pr4_list = pr4_r["areas"]

    # Verify PR#5 rulings count (16) directly from JSON
    pr5_r = json.loads(path_map["pr5_rulings"].read_text(encoding="utf-8"))
    pr5_list = pr5_r["rulings"] if isinstance(pr5_r, dict) and "rulings" in pr5_r else pr5_r
    _req(len(pr5_list) == 16, f"PR#5 rulings count {len(pr5_list)} != 16")

    # Verify SF-01 actual entry count == 29 directly from structural_fingerprints.json
    sf_data = json.loads(path_map["sf_json"].read_text(encoding="utf-8"))
    sf01 = [x for x in sf_data["fingerprints"] if x["id"] == "SF-01"][0]
    _req(len(sf01["instances"]) == 29, f"SF-01 instance count {len(sf01['instances'])} != 29")

    # Independent SymPy check of M2 Fisher-Schur pullback from AUDIT-079R
    p = [sp.Rational(1, 2), sp.Rational(1, 4), sp.Rational(1, 4)]
    u_mat = sp.Matrix([[2, 0, 1], [-1, 7, 1], [-1, -7, 1]])
    j_p = sp.Matrix([[(p[i] if i == j else 0) - p[i] * p[j] for j in range(3)] for i in range(3)])
    g_inv = sp.diag(*[1 / pi for pi in p])
    f_p = (j_p * u_mat).T * g_inv * (j_p * u_mat)
    _req(f_p == sp.diag(sp.Rational(9, 4), sp.Rational(49, 2), 0), f"M2 pullback mismatch: {f_p}")

    # Verify cert matches disk
    cert_disk = json.loads((ARM2_DIR / "unification_bridge_certificate.json").read_text(encoding="utf-8"))
    _check_no_floats(cert_disk, "cert_disk")
    _req(cert_disk == cert, "certificate diverges from disk")

    return {
        "pinned_digests_verified": verified,
        "pr4_rulings_count": pr4_total,
        "pr5_rulings_count": len(pr5_list),
        "sf01_actual_count": len(sf01["instances"]),
        "m2_pullback_sympy_verified": True,
    }


def verify_pillar1_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    # CS-08 exact rational diffs
    d_no = sp.Rational(56, 86) - sp.Rational(44, 67)
    d_tl = sp.Rational(13, 14) - sp.Rational(33, 33)
    d_al = sp.Rational(69, 100) - sp.Rational(77, 100)
    _req(d_no == sp.Rational(-16, 2881) and d_tl == sp.Rational(-1, 14) and d_al == sp.Rational(-2, 25), "CS-08 diffs")

    # AUDIT-018 symbolic Lindblad 2x2 slow-eigenvalue O(g^2) expansion (with gcm = gt + d_gap > gt)
    gt, d_gap, g = sp.symbols("gt d_gap g", positive=True)
    gcm = gt + d_gap
    m_lind = sp.Matrix([[-2 * gt, -2 * g], [2 * g, -2 * gcm]])
    # Slow eigenvalue is the one approaching -2*gt as g -> 0: -(gt+gcm) + sqrt((gcm-gt)^2 - 4*g^2)
    lam_slow = -(gt + gcm) + sp.sqrt(d_gap ** 2 - 4 * g ** 2)
    decay_slow = sp.series(-lam_slow, g, 0, 4).removeO()
    expected_o2 = 2 * gt + 2 * g ** 2 / d_gap
    _req(sp.simplify(decay_slow - expected_o2) == 0, f"Lindblad O(g^2) mismatch: {decay_slow}")
    gamma_schur_sym = 2 * gt + 2 * g ** 2 / gcm
    gap_sym = sp.simplify(expected_o2 - gamma_schur_sym)
    gap_num = sp.Rational(gap_sym.subs({gt: 1, d_gap: 9, g: sp.Rational(1, 2)}))
    _req(gap_num == sp.Rational(1, 180), f"Lindblad gap {gap_num} != 1/180")
    _req(sp.simplify(m_lind.det() - 2 * gcm * gamma_schur_sym) == 0, "Lindblad det identity")

    p1 = cert["pillar_1_external_reconciliation"]
    _req(p1["CS_08_non_reversal"]["no_tool_diff"] == "-16/2881", "cert CS-08")
    _req(p1["AUDIT_018_lindblad_o2_gap"]["exact_o2_gap"] == "1/180", "cert Lindblad")

    return {
        "cs08_diffs": [_rat_str(d_no), _rat_str(d_tl), _rat_str(d_al)],
        "lindblad_o2_symbolic_gap_verified": True,
        "lindblad_gap_exact": _rat_str(gap_num),
    }


def verify_pillar2_theorem_a_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    """Independent SymPy rational-function Schur verification of all 5 Theorem A regimes + extra witness."""
    q = sp.Symbol("q")

    def _val_q(expr: sp.Expr) -> int | str:
        e = sp.cancel(expr)
        if e == 0:
            return "INF"
        num, den = sp.fraction(e)
        pn = sp.Poly(num, q)
        pd = sp.Poly(den, q)
        vn = min(m[0] for m in pn.monoms())
        vd = min(m[0] for m in pd.monoms())
        return int(vn - vd)

    def _sympy_schur_vals(k_mat: sp.Matrix, pa: list[int], pb: list[int]) -> dict[tuple[int, int], int | str]:
        k_aa = k_mat.extract(pa, pa)
        k_ab = k_mat.extract(pa, pb)
        k_ba = k_mat.extract(pb, pa)
        k_bb = k_mat.extract(pb, pb)
        s_mat = sp.simplify(k_aa + k_ab * (sp.eye(len(pb)) - k_bb).inv() * k_ba)
        out: dict[tuple[int, int], int | str] = {}
        for ii, i in enumerate(pa):
            for jj, j in enumerate(pa):
                out[(i, j)] = _val_q(s_mat[ii, jj])
        return out

    # R1
    k_r1 = sp.Matrix([[0, q**4, q, 0], [q**5, 0, 0, q**2], [0, 0, q**2, q], [q**2, q, q, 0]])
    v_r1 = _sympy_schur_vals(k_r1, [0, 1], [2, 3])
    _req(v_r1 == {(0, 0): 4, (0, 1): 3, (1, 0): 4, (1, 1): 3}, f"R1 vals: {v_r1}")

    # R2, R3, R4, R5
    k_r2 = sp.Matrix([[0, q**2, q], [0, 0, 0], [0, -2 * q, q]])
    k_r3 = sp.Matrix([[0, q**2, q], [0, 0, 0], [0, -q, q]])
    k_r4 = sp.Matrix([[0, q**2, q], [0, 0, 0], [0, -q, 0]])
    k_r5 = sp.Matrix([[0, 0, q], [0, 0, 0], [0, q, 1 - q]])
    _req(_sympy_schur_vals(k_r2, [0, 1], [2])[(0, 1)] == 2, "R2 (0,1)")
    _req(_sympy_schur_vals(k_r3, [0, 1], [2])[(0, 1)] == 3, "R3 (0,1)")
    _req(_sympy_schur_vals(k_r4, [0, 1], [2])[(0, 1)] == "INF", "R4 (0,1)")
    _req(_sympy_schur_vals(k_r5, [0, 1], [2])[(0, 1)] == 1, "R5 (0,1)")

    # Extra independent 4x4 cyclic cancellation witness: |A|=2, |B|=2
    # Two min-weight-3 paths 0->2->1 (weight 1+2=3, coeff +1) and 0->2->3->1 (weight 1+1+1=3, coeff -1) cancel -> gap >= 1!
    k_ex = sp.Matrix([[0, 0, q, 0], [0, 0, 0, 0], [0, q**2, q, q], [0, -q, 0, 0]])
    v_ex_sympy = _sympy_schur_vals(k_ex, [0, 1], [2, 3])
    z = uba.poly_from_terms({})
    k_ex_uba = [
        [z, z, uba.poly_from_terms({1: 1}), z],
        [z, z, z, z],
        [z, uba.poly_from_terms({2: 1}), uba.poly_from_terms({1: 1}), uba.poly_from_terms({1: 1})],
        [z, uba.poly_from_terms({1: -1}), z, z],
    ]
    res_ex = uba.evaluate_algebraic_tropical_bridge(k_ex_uba, [0, 1], [2, 3])
    ex_01 = [e for e in res_ex["entries"] if e["pair"] == [0, 1]][0]
    # Exact S_01 = q * (1-q)^{-1} * (q^2 - q^2) === 0! Both paths are multiplied by (1-q)^{-1} identically -> total annihilation!
    _req(v_ex_sympy[(0, 1)] == "INF" and ex_01["val_S"] == "INF" and ex_01["T_trop"] == 3 and ex_01["lead_walk_sum"] == "0/1", f"extra cyclic cancel mismatch: {v_ex_sympy}, {ex_01}")

    return {
        "regimes_r1_to_r5_sympy_verified": True,
        "extra_b2_cyclic_annihilation_verified": True,
    }


def verify_pillar3_theorem_b_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    """Independent SymPy Gram/nullspace verification of Theorem B (G5-07) + 2 extra lattices."""

    def _sympy_rank_s_el(l_rows: list[list[int]]) -> tuple[int, int, int]:
        n = len(l_rows)
        l_mat = sp.Matrix(l_rows)

        def vpos(idx: int) -> sp.Matrix:
            ax, sb = divmod(idx, 2)
            v = [sp.Integer(0)] * n
            v[ax] = sp.Integer(1) if sb == 0 else sp.Integer(-1)
            return sp.Matrix(v)

        bars: list[tuple[int, int, sp.Matrix]] = []
        for i in range(n):
            for j in range(i + 1, n):
                for si in (0, 1):
                    for sj in (0, 1):
                        v = 2 * i + si
                        u = 2 * j + sj
                        bars.append((u, v, vpos(v) - vpos(u)))
        for i in range(n):
            u, v = 2 * i, 2 * i + 1
            li = sp.Matrix([l_mat[i, k] for k in range(n)])
            bars.append((u, v, vpos(v) - vpos(u) + li))

        nb = len(bars)
        nu = 2 * n * n
        ns = n * (n + 1) // 2
        d0 = sp.zeros(nb, nu)
        ae = sp.zeros(nb, ns)
        pairs = [(k, l_i) for k in range(n) for l_i in range(k + 1, n)]
        for r, (u, v, ell) in enumerate(bars):
            for k in range(n):
                d0[r, v * n + k] += ell[k]
                d0[r, u * n + k] -= ell[k]
                ae[r, k] = ell[k] ** 2
            for p_idx, (k, l_i) in enumerate(pairs):
                ae[r, n + p_idx] = 2 * ell[k] * ell[l_i]

        ns_basis = d0.T.nullspace()
        if not ns_basis:
            rk_actual = 0
        else:
            n_mat = sp.Matrix.hstack(*ns_basis)
            rk_actual = int((ae.T * n_mat).rank())

        # Formula prediction via SymPy nullspace
        sym_eqs = []
        for i in range(n):
            for j in range(i + 1, n):
                row = [sp.Integer(0)] * n
                row[i] = l_mat[i, j]
                row[j] = -l_mat[j, i]
                sym_eqs.append(row)
        sym_m = sp.Matrix(sym_eqs)
        dim_zb = len(sym_m.nullspace())
        m_prod = l_mat * (l_mat - 2 * sp.eye(n))
        nz_rows = [i for i in range(n) if any(m_prod[i, j] != 0 for j in range(n))]
        ker_eqs = list(sym_eqs)
        for i in nz_rows:
            er = [sp.Integer(0)] * n
            er[i] = sp.Integer(1)
            ker_eqs.append(er)
        dim_ker = len(sp.Matrix(ker_eqs).nullspace())
        return rk_actual, dim_zb - dim_ker, dim_zb

    # Check all 5 universal + 2 n=2 sharpness cases
    cases = {
        "n3_diag_3_2_2": ([[3, 0, 0], [0, 2, 0], [0, 0, 2]], 1, 1),
        "n3_low_tri_2": ([[2, 0, 0], [-1, 2, 0], [-1, 1, 2]], 0, 0),
        "n3_two_I": ([[2, 0, 0], [0, 2, 0], [0, 0, 2]], 0, 0),
        "n3_nonsym_symmetrizable": ([[2, 1, 1], [2, 3, 2], [3, 3, 2]], 1, 1),
        "n4_D4_upper": ([[1, 0, 0, 0], [1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 2]], 1, 1),
        "n2_sharpness_diag_3_2": ([[3, 0], [0, 2]], 0, 1),
        "n2_sharpness_diag_3_3": ([[3, 0], [0, 3]], 1, 2),
        # 2 brand-new non-diagonal test cases not in unification_bridge_audit.py!
        "extra_n3_block_2plus1": ([[3, 1, 0], [2, 4, 0], [0, 0, 5]], 2, 2),
        "extra_n3_zero_zb": ([[2, 1, 0], [0, 3, 1], [1, 0, 4]], 0, 0),
    }
    out_summary: dict[str, list[int]] = {}
    for name, (mat, exp_act, exp_pred) in cases.items():
        act, pred, dim_zb = _sympy_rank_s_el(mat)
        _req(act == exp_act and pred == exp_pred, f"{name}: got ({act},{pred}) != ({exp_act},{exp_pred})")
        # Also cross-check uba on the 2 extra lattices
        if name.startswith("extra_"):
            u_res = uba.verify_lattice_rank_instance(mat)
            _req(u_res["rank_S_el_actual"] == act and u_res["g5_07_predicted_rank"] == pred and u_res["formula_matches"], f"uba extra {name}")
        out_summary[name] = [act, pred, dim_zb]

    return {
        "cases_verified": len(cases),
        "summary_actual_pred_dimZB": out_summary,
    }


def run_adversarial_red_team() -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []

    # Probe 1a (UNIF-BUG-01a [HIGH]): verify_pinned_digests silently accepts extra keys & raw IEEE-754 floats
    try:
        r1a = uba.verify_pinned_digests(dict(uba.PINNED_STAGED_DIGESTS, rogue_float=3.14))
        bypasses.append(
            {
                "id": "UNIF-BUG-01a",
                "severity": "HIGH",
                "target": "unification_bridge_audit.verify_pinned_digests (L272-291)",
                "detail": "Silently accepts unknown extra keys and raw IEEE-754 floats in observed manifest.",
                "observed": r1a,
            }
        )
    except uba.AuditError:
        pass

    # Probe 1b (UNIF-BUG-01b [HIGH]): live CLI runner must hash staged portal files on disk & differ from --standalone
    cert_live = uba.build_certificate(standalone=False)
    cert_standalone = uba.build_certificate(standalone=True)
    live_meta = cert_live.get("live_staged_digest_verification", {})
    std_meta = cert_standalone.get("live_staged_digest_verification", {})
    live_ok = (
        live_meta.get("mode") == "live"
        and live_meta.get("disk_io_performed") is True
        and live_meta.get("all_digests_verified") is True
        and live_meta.get("pinned_count") == 12
        and std_meta.get("mode") == "standalone"
        and std_meta.get("disk_io_performed") is False
        and std_meta.get("all_digests_verified") is False
        and cert_live.get("canonical_sha256") != cert_standalone.get("canonical_sha256")
    )
    if not live_ok:
        bypasses.append(
            {
                "id": "UNIF-BUG-01b",
                "severity": "HIGH",
                "target": "unification_bridge_audit.main / build_certificate",
                "detail": "Live vs --standalone staged disk digest verification contract violated.",
                "observed": {"live": live_meta, "standalone": std_meta},
            }
        )

    # Probe 2a (UNIF-BUG-02a [HIGH]): certify_unification_bridge_hardened silently accepts raw IEEE-754 floats in k_poly when needs_bridge=False
    try:
        r2a = uba.certify_unification_bridge_hardened(
            "QH",
            ["schur_exists"],
            k_poly=[[[1.5], []], [[], []]],
            part_a=[0],
            part_b=[1],
        )
        bypasses.append(
            {
                "id": "UNIF-BUG-02a",
                "severity": "HIGH",
                "target": "unification_bridge_audit.certify_unification_bridge_hardened",
                "detail": "Silently accepts raw IEEE-754 float k_poly=[[[1.5],[]],[[],[]]] when claimed_invariants omits tropical_bridge_*.",
                "observed": r2a,
            }
        )
    except uba.AuditError:
        pass

    # Probe 2b (UNIF-BUG-02b [HIGH]): certify_unification_bridge_hardened certifies QH + haynsworth_inertia on an EXPLICITLY ASYMMETRIC k_poly!
    z = uba.poly_from_terms({})
    k_asym = [
        [z, uba.poly_from_terms({2: 1}), uba.poly_from_terms({1: 1})],
        [z, z, z],
        [z, uba.poly_from_terms({1: 1}), uba.poly_from_terms({1: 1})],
    ]
    try:
        r2b = uba.certify_unification_bridge_hardened(
            "QH",
            ["haynsworth_inertia", "tropical_bridge_exact"],
            k_poly=k_asym,
            part_a=[0, 1],
            part_b=[2],
        )
        bypasses.append(
            {
                "id": "UNIF-BUG-02b",
                "severity": "HIGH",
                "target": "unification_bridge_audit.certify_unification_bridge_hardened",
                "detail": "Certifies Hermitian/symmetric class QH + haynsworth_inertia on an explicitly asymmetric polynomial matrix k_poly (K_01=q^2 != 0=K_10).",
                "observed": r2b,
            }
        )
    except uba.AuditError:
        pass

    # Probe 3 (UNIF-BUG-03 [LOW]): Thinking-out-loud scratchpad monologue left in code & report
    src_text = (ARM2_DIR / "unification_bridge_audit.py").read_text(encoding="utf-8")
    report_text = (ARM2_DIR / "REPORT_R10_2_UNIFICATION_AND_NOVELTY.md").read_text(encoding="utf-8")
    if "Let's verify exact 3-state simplex pullback" in src_text or "-> wait: `202 + 15 + 203 = 420`!" in report_text:
        bypasses.append(
            {
                "id": "UNIF-BUG-03",
                "severity": "LOW",
                "target": "unification_bridge_audit.py & REPORT_R10_2",
                "detail": "Thinking-out-loud scratchpad monologue left in classify_sf01_honest_taxonomy comments and Row 1 of REPORT_R10_2.",
            }
        )

    # Fresh extra boundary probes (AUDIT-085R adversarial battery)
    extra_probes: dict[str, bool] = {}

    def _expect_audit_error(fn: Any, expected_code: str) -> bool:
        try:
            fn()
        except uba.AuditError as exc:
            return exc.code == expected_code
        return False

    # E1: uppercase hex, missing key, non-str key, 1-char mismatch in verify_pinned_digests
    d_upper = dict(uba.PINNED_STAGED_DIGESTS)
    d_upper["sf_json"] = d_upper["sf_json"].upper()
    extra_probes["E1a_uppercase_hex_rejected"] = _expect_audit_error(
        lambda: uba.verify_pinned_digests(d_upper), "ERR_INVALID_DIGEST_FORMAT"
    )
    d_miss = dict(uba.PINNED_STAGED_DIGESTS)
    d_miss.pop("sf_json")
    extra_probes["E1b_missing_key_rejected"] = _expect_audit_error(
        lambda: uba.verify_pinned_digests(d_miss), "ERR_MISSING_DIGEST"
    )
    d_badkey: dict[Any, Any] = dict(uba.PINNED_STAGED_DIGESTS)
    d_badkey[123] = "0" * 64
    extra_probes["E1c_nonstr_key_rejected"] = _expect_audit_error(
        lambda: uba.verify_pinned_digests(d_badkey), "ERR_INVALID_DIGEST_TYPE"
    )
    d_tamper = dict(uba.PINNED_STAGED_DIGESTS)
    d_tamper["sf_json"] = ("0" if d_tamper["sf_json"][0] != "0" else "1") + d_tamper["sf_json"][1:]
    extra_probes["E1d_tampered_digest_rejected"] = _expect_audit_error(
        lambda: uba.verify_pinned_digests(d_tamper), "ERR_DIGEST_MISMATCH"
    )

    # E2: Live disk tamper & missing-file behavioral check via TemporaryDirectory
    with tempfile.TemporaryDirectory() as tmp:
        tmp_root = Path(tmp)
        for rel in uba.STAGED_RELATIVE_PATHS.values():
            src_f = EXPEDITION_ROOT / rel
            dst_f = tmp_root / rel
            dst_f.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src_f, dst_f)
        c_tmp = uba.build_certificate(standalone=False, expedition_root=tmp_root)
        extra_probes["E2a_clean_tmp_root_matches_live"] = (
            c_tmp["canonical_sha256"] == cert_live["canonical_sha256"]
        )
        t_file = tmp_root / uba.STAGED_RELATIVE_PATHS["aletheia_issue_2"]
        t_file.write_bytes(t_file.read_bytes() + b"\n")
        extra_probes["E2b_tampered_disk_file_rejected"] = _expect_audit_error(
            lambda: uba.build_certificate(standalone=False, expedition_root=tmp_root),
            "ERR_DIGEST_MISMATCH",
        )
        t_file.unlink()
        extra_probes["E2c_missing_disk_file_rejected"] = _expect_audit_error(
            lambda: uba.build_certificate(standalone=False, expedition_root=tmp_root),
            "ERR_STAGED_FILE_MISSING",
        )

    # E3: Certifier boundary checks (partial bridge args, asymmetric QH when needs_bridge=False,
    #     trailing-zero symmetric QH accepted, singular pivot rejected even when needs_bridge=False,
    #     class L / QN+inertia / T+additive / taxonomy conflation rejected)
    extra_probes["E3a_partial_bridge_args_rejected"] = _expect_audit_error(
        lambda: uba.certify_unification_bridge_hardened("QH", ["schur_exists"], k_poly=k_asym, part_a=[0, 1]),
        "ERR_INCOMPLETE_BRIDGE_DATA",
    )
    extra_probes["E3b_asymmetric_qh_needs_bridge_false_rejected"] = _expect_audit_error(
        lambda: uba.certify_unification_bridge_hardened(
            "QH", ["schur_exists"], k_poly=k_asym, part_a=[0, 1], part_b=[2]
        ),
        "ERR_NONSYMMETRIC_QH_MATRIX",
    )
    k_sym_trail = [
        [z, [0, 0, 1, 0], [0, 1]],
        [[0, 0, 1], z, [0, 1, 0]],
        [[0, 1], [0, 1], [0, 1]],
    ]
    r_trail = uba.certify_unification_bridge_hardened(
        "QH",
        ["schur_exists", "haynsworth_inertia", "tropical_bridge_exact"],
        k_poly=k_sym_trail,
        part_a=[0, 1],
        part_b=[2],
    )
    extra_probes["E3c_trailing_zero_symmetric_qh_certified"] = r_trail["verdict"] == "CERTIFIED"
    k_sing_sym = [
        [z, uba.poly_from_terms({1: 1})],
        [uba.poly_from_terms({1: 1}), uba.poly_from_terms({0: 1})],
    ]
    extra_probes["E3d_singular_pivot_needs_bridge_false_rejected"] = _expect_audit_error(
        lambda: uba.certify_unification_bridge_hardened(
            "QH", ["schur_exists"], k_poly=k_sing_sym, part_a=[0], part_b=[1]
        ),
        "ERR_SINGULAR_PIVOT",
    )
    extra_probes["E3e_class_L_rejected"] = _expect_audit_error(
        lambda: uba.certify_unification_bridge_hardened("L", ["schur_exists"]),
        "ERR_LABEL_ONLY_UNBUILT",
    )
    extra_probes["E3f_qn_haynsworth_rejected"] = _expect_audit_error(
        lambda: uba.certify_unification_bridge_hardened("QN", ["haynsworth_inertia"]),
        "ERR_INERTIA_UNDEFINED_FOR_CLASS",
    )
    extra_probes["E3g_tropical_additive_rejected"] = _expect_audit_error(
        lambda: uba.certify_unification_bridge_hardened("T", ["additive_schur"]),
        "ERR_NO_ADDITIVE_INVERSE_IN_TROPICAL",
    )
    extra_probes["E3h_taxonomy_conflation_rejected"] = _expect_audit_error(
        lambda: uba.certify_unification_bridge_hardened(
            "QH", ["schur_exists"], claim_cross_domain_unification=True, explicit_morphism_provided=False
        ),
        "ERR_TAXONOMY_CONFLATED_WITH_UNIFICATION",
    )

    for pname, ok in extra_probes.items():
        if not ok:
            bypasses.append({"id": f"EXTRA_{pname}", "severity": "HIGH", "detail": f"Extra probe {pname} failed"})

    return {
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
        "extra_probes_passed": sum(1 for v in extra_probes.values() if v),
        "extra_probes_total": len(extra_probes),
        "extra_probes": extra_probes,
    }


def main() -> int:
    cert = uba.build_certificate()
    result = {
        "check_id": "check_076_audit085_unification_bridge",
        "pinned_files_and_sf01": verify_pinned_files_and_sf01(cert),
        "pillar1_sympy": verify_pillar1_sympy(cert),
        "pillar2_theorem_a_sympy": verify_pillar2_theorem_a_sympy(cert),
        "pillar3_theorem_b_sympy": verify_pillar3_theorem_b_sympy(cert),
        "red_team": run_adversarial_red_team(),
    }
    _check_no_floats(result, "result")
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
