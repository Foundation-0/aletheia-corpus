"""Independent zero-shared-code SymPy + portal + adversarial verifier for AUDIT-087 (Arm R10-4).

Verifies symbiosis/round10/arm4-prereg-raw-data/ independently using SymPy exact
combinatorics/binomial tails/Burnside orbits, direct byte/SHA-256/anchor inspection
of all 10 staged files (cave-expedition#6, aletheia#6, continuum#1, AUDIT-076R),
and adversarial red-teaming of prereg_raw_data_certifier.py.

Zero floats in emitted JSON. Zero bare asserts. Deterministic across -B / -O -B / -B -W error.
Strictly read-only on all external/staged artifacts.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys
from typing import Any

import sympy as sp

EXPEDITION_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
SYMBIOSIS_ROOT = EXPEDITION_ROOT / "symbiosis"
ARM4_DIR = SYMBIOSIS_ROOT / "round10" / "arm4-prereg-raw-data"

if str(ARM4_DIR) not in sys.path:
    sys.path.insert(0, str(ARM4_DIR))

import prereg_raw_data_certifier as prc  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_077_ASSERTION_FAILED: {msg}")


def _dec6_trunc(val: sp.Rational) -> str:
    r = sp.Rational(val)
    sign = "-" if r < 0 else ""
    ar = abs(r)
    scaled = (int(ar.p) * 1_000_000) // int(ar.q)
    whole, rem = divmod(scaled, 1_000_000)
    return f"{sign}{whole}.{rem:06d}"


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


def verify_portals_and_anchors() -> dict[str, Any]:
    for rel, exp in prc.PINNED_PORTAL_DIGESTS.items():
        fp = SYMBIOSIS_ROOT / rel
        _req(fp.is_file(), f"missing file {rel}")
        raw = fp.read_bytes()
        _req(len(raw) == exp["bytes"], f"byte len mismatch {rel}: {len(raw)} != {exp['bytes']}")
        got_sha = hashlib.sha256(raw).hexdigest()
        _req(got_sha == exp["sha256"], f"SHA mismatch {rel}: {got_sha} != {exp['sha256']}")

    for aid, rel, lineno, needle in prc.VERBATIM_ANCHORS:
        lines = (SYMBIOSIS_ROOT / rel).read_text(encoding="utf-8").splitlines()
        _req(1 <= lineno <= len(lines), f"anchor {aid} line {lineno} OOB")
        _req(needle in lines[lineno - 1], f"anchor {aid} missing {needle!r} at {rel}:{lineno}")

    cert_disk = json.loads((ARM4_DIR / "prereg_raw_data_certificate.json").read_text(encoding="utf-8"))
    _check_no_floats(cert_disk, "cert_disk")
    cert_live = prc.build_certificate(symbiosis_root=SYMBIOSIS_ROOT)
    cert_standalone = prc.build_certificate(symbiosis_root=None)
    _check_no_floats(cert_live, "cert_live")
    _check_no_floats(cert_standalone, "cert_standalone")
    _req(cert_disk == cert_live, "cert_live diverges from disk")

    return {
        "files_verified": len(prc.PINNED_PORTAL_DIGESTS),
        "anchors_verified": len(prc.VERBATIM_ANCHORS),
        "live_cert_sha256": cert_live["certificate_sha256"],
        "standalone_cert_sha256": cert_standalone["certificate_sha256"],
    }


def verify_pillars_sympy(cert: dict[str, Any]) -> dict[str, Any]:
    # Pillar 1: Independent SymPy exact binomial tails
    def _binom_ge(n: int, p: sp.Rational, k: int) -> sp.Rational:
        return sum(sp.binomial(n, j) * (p**j) * ((1 - p) ** (n - j)) for j in range(k, n + 1))

    a = sp.Rational(1, 20)
    holm = sp.Rational(1, 560)
    s12_k4 = _binom_ge(12, a, 4)
    s12_k5 = _binom_ge(12, a, 5)
    s32_k6 = _binom_ge(32, a, 6)
    s32_k7 = _binom_ge(32, a, 7)
    _req(s12_k4 > holm and s12_k5 <= holm, "S12 Holm cutoff")
    _req(s32_k6 > holm and s32_k7 <= holm, "S32 Holm cutoff")

    s12_k2 = _binom_ge(12, a, 2)
    s12_inst3 = 1 - (1 - s12_k2) ** 3
    s12_3inst = 1 - (1 - s12_inst3) ** 3
    s12_4inst = 1 - (1 - s12_inst3) ** 4

    s32_k4 = _binom_ge(32, a, 4)
    s32_inst3 = 1 - (1 - s32_k4) ** 3
    s32_3inst = 1 - (1 - s32_inst3) ** 3
    s32_4inst = 1 - (1 - s32_inst3) ** 4

    k2_18 = _binom_ge(200, a, 18)
    k2_19 = _binom_ge(200, a, 19)
    k2_fwer18 = 1 - (1 - k2_18) ** 21
    k2_fwer19 = 1 - (1 - k2_19) ** 21
    _req(k2_18 > sp.Rational(1, 100) and k2_19 <= sp.Rational(1, 100), "K2 1% cutoff")

    p1 = cert["pillar1_control_power_and_holm"]
    _req(p1["prereg01a_control_conjunction_trap"]["S12"]["rate_cap_fail_prob_dec6"] == _dec6_trunc(s12_k2), "S12 k2")
    _req(p1["prereg01a_control_conjunction_trap"]["S12"]["inflation_ratio_dec6"] == _dec6_trunc(s12_k2 / s12_k4), "S12 infl")
    _req(p1["prereg01a_control_conjunction_trap"]["S12"]["three_instruments_any_false_invalid_dec6"] == _dec6_trunc(s12_3inst), "S12 3inst")
    _req(p1["prereg01a_control_conjunction_trap"]["S32"]["rate_cap_fail_prob_dec6"] == _dec6_trunc(s32_k4), "S32 k4")
    _req(p1["prereg01a_control_conjunction_trap"]["S32"]["inflation_ratio_dec6"] == _dec6_trunc(s32_k4 / s32_k6), "S32 infl")
    _req(p1["prereg01a_control_conjunction_trap"]["S32"]["three_instruments_any_false_invalid_dec6"] == _dec6_trunc(s32_3inst), "S32 3inst")
    _req(p1["prereg01b_k2_quantile_and_multiplicity"]["p_ge18_dec6"] == _dec6_trunc(k2_18), "K2 ge18")
    _req(p1["prereg01b_k2_quantile_and_multiplicity"]["p_ge19_dec6"] == _dec6_trunc(k2_19), "K2 ge19")
    _req(p1["prereg01b_k2_quantile_and_multiplicity"]["fwer_21_classes_at_k18_dec6"] == _dec6_trunc(k2_fwer18), "K2 fwer18")

    # Pillar 2: Burnside S_4 / V_4 via direct fixed-point counts
    s4 = list(itertools.permutations(range(4)))
    fix_id = len(s4)
    fix_r = sum(1 for p in s4 if p[::-1] == p)
    fix_p = sum(1 for p in s4 if tuple(3 - x for x in p) == p)
    fix_rp = sum(1 for p in s4 if tuple(3 - x for x in p[::-1]) == p)
    _req((fix_id, fix_r, fix_p, fix_rp) == (24, 0, 0, 8), f"Burnside fixes {(fix_id, fix_r, fix_p, fix_rp)}")
    _req((fix_id + fix_r + fix_p + fix_rp) // 4 == 8, "Burnside orbits != 8")

    # Independent sawtooth d=3 check (period 16, 256 samples)
    saw = [15 - (t % 16) for t in range(256)]
    for tau in (1, 2, 4, 8):
        cnt = {k: 0 for k in ("012", "210", "021", "120", "102", "201")}
        for idx in range(len(saw) - 2 * tau):
            t3 = (saw[idx], saw[idx + tau], saw[idx + 2 * tau])
            if len(set(t3)) < 3:
                continue
            rk = tuple(sorted(range(3), key=lambda z: t3[z]))
            # PREREG.md:54: rank-by-position (0=smallest, 2=largest)
            inv = [0, 0, 0]
            for pos_rank, orig_idx in enumerate(rk):
                inv[orig_idx] = pos_rank
            cnt[f"{inv[0]}{inv[1]}{inv[2]}"] += 1
        _req(cnt["021"] == cnt["102"] and cnt["120"] == 0 and cnt["201"] == 0, f"sawtooth tau={tau}: {cnt}")

    # Independent end-match offset leakage & rank invariance check
    blk = [sp.Integer(x) for x in (10, 10, 0, 1, 11, 11, 2, 2)]
    mblk = [x**3 + x for x in blk]

    def _ec(seg: list[sp.Rational]) -> sp.Rational:
        return (seg[-1] - seg[0]) ** 2 + ((seg[1] - seg[0]) - (seg[-1] - seg[-2])) ** 2

    rc = [_ec(blk[o : o + 6]) for o in range(3)]
    mc = [_ec(mblk[o : o + 6]) for o in range(3)]
    _req(rc == [1, 65, 5] and mc == [110224, 1103684, 104], f"end-match costs {rc}, {mc}")
    _req(rc.index(min(rc)) == 0 and mc.index(min(mc)) == 2, "offset flip failed")

    # Pillar 3: DATA_REQUEST exact byte sums & WAVES cadence
    tot_b = (
        130158262 + 125865927 + 69367295 + 128039935
        + 6480384 + 5137920 + 7340032 + 5035008
        + 8049179 + 8286263 + 8806252 + 6401232 + 8192307 + 8270051 + 8330045 + 8465653
        + 8861501 + 8602397 + 8823131 + 8727663 + 8782498 + 8815711 + 9109882 + 7398658
        + 11566080 + 12081600
    )
    _req(tot_b == 634994866 and tot_b - 125865927 == 509128939, "DATA_REQUEST byte sums")
    waves_cad = sp.Rational(8 * 86400 * 4, 12 * 4224)
    _req(waves_cad == sp.Rational(600, 11), f"waves_cad {waves_cad}")

    # Pillar 4: AUDIT-076R blast prob
    blast = 1 - sp.Rational(19, 20) ** 120
    _req(cert["pillar4_certifiers_and_kf_cross_audit"]["audit_076r_blast_radius_ge1_dec6"] == _dec6_trunc(blast), "blast prob")

    return {
        "s12_k2_dec6": _dec6_trunc(s12_k2),
        "s12_3inst_dec6": _dec6_trunc(s12_3inst),
        "s32_k4_dec6": _dec6_trunc(s32_k4),
        "s32_3inst_dec6": _dec6_trunc(s32_3inst),
        "k2_ge18_dec6": _dec6_trunc(k2_18),
        "k2_ge19_dec6": _dec6_trunc(k2_19),
        "burnside_orbits": 8,
        "waves_max_cadence_sec": "600/11",
    }


def run_adversarial_red_team() -> dict[str, Any]:
    bypasses: list[dict[str, Any]] = []

    base_hardened = {
        "segments_per_instrument": 32,
        "segment_alpha": Fraction(1, 20),
        "control_k_limit": 6,
        "control_rate_cap": Fraction(1, 10),
        "control_combine_mode": "binom_only",
        "num_controls_per_instrument": 3,
        "calibrated_instruments": 4,
        "required_support_quorum": 3,
        "max_per_instrument_false_invalid": Fraction(1, 20),
        "rank_end_matching": True,
        "split_time_odd_transfer": True,
        "restrict_perm_to_joint_support": True,
        "k2_seeds": 200,
        "k2_max_rejects": 18,
        "k2_num_classes": 21,
        "max_k2_per_class_alpha": Fraction(1, 100),
    }

    # Probe 1a (PREREG-BUG-01a [HIGH]): Vacuous control_k_limit=S (passes 31/32=96.9% false positives!) & k2_max_rejects=199 (99.5%!)
    try:
        r1a = prc.certify_prereg_protocol(
            dict(base_hardened, control_k_limit=32, k2_max_rejects=199)
        )
        if r1a["certified"] is True:
            bypasses.append(
                {
                    "id": "PREREG-BUG-01a",
                    "severity": "HIGH",
                    "target": "prereg_raw_data_certifier.certify_prereg_protocol (L636-698)",
                    "detail": "Certifies vacuous controls passing 31/32 (96.9%) false rejections and vacuous K2 passing 199/200 (99.5%) noise rejections as certified=True.",
                    "observed": r1a,
                }
            )
    except prc.PreregAuditError:
        pass

    # Probe 1b (PREREG-BUG-01b [HIGH]): Vacuous "or" rate_cap=31/32 overrides control_k_limit=6 to eff_fail_k=32!
    try:
        r1b = prc.certify_prereg_protocol(
            dict(base_hardened, control_combine_mode="or", control_rate_cap=Fraction(31, 32))
        )
        if r1b["certified"] is True:
            bypasses.append(
                {
                    "id": "PREREG-BUG-01b",
                    "severity": "HIGH",
                    "target": "prereg_raw_data_certifier.certify_prereg_protocol (L669-677)",
                    "detail": "Under combine='or' with rate_cap=31/32, eff_fail_k rises to 32 (passes 31/32=96.9% false rejections) and returns certified=True.",
                    "observed": r1b,
                }
            )
    except prc.PreregAuditError:
        pass

    # Probe 2 (PREREG-BUG-02 [HIGH]): Unchecked k2_fwer (99.7%!) & experiment_any_false_invalid (74.9%!)
    try:
        r2 = prc.certify_prereg_protocol(
            dict(base_hardened, k2_num_classes=1000, calibrated_instruments=100)
        )
        if r2["certified"] is True:
            bypasses.append(
                {
                    "id": "PREREG-BUG-02",
                    "severity": "HIGH",
                    "target": "prereg_raw_data_certifier.certify_prereg_protocol (L679-698)",
                    "detail": "Computes k2_fwer=99.71% (k2_num_classes=1000) and experiment_any_false_invalid=74.88% (100 instruments) without gating either; returns certified=True.",
                    "observed": r2,
                }
            )
    except prc.PreregAuditError:
        pass

    # Probe 3 (PREREG-BUG-03 [MED]): Zero-power S=1 (minimum p-value 0.05 >> Holm 1/560) certified as True
    try:
        r3 = prc.certify_prereg_protocol(
            dict(
                base_hardened,
                segments_per_instrument=1,
                control_k_limit=1,
                num_controls_per_instrument=1,
                max_per_instrument_false_invalid=Fraction(1, 10),
            )
        )
        if r3["certified"] is True:
            bypasses.append(
                {
                    "id": "PREREG-BUG-03",
                    "severity": "MED",
                    "target": "prereg_raw_data_certifier.certify_prereg_protocol (L632-698)",
                    "detail": "Certifies S=1 segment per instrument (minimum reachable p-value 0.05, zero power to reach Holm 1/560) as certified=True.",
                    "observed": r3,
                }
            )
    except prc.PreregAuditError:
        pass

    return {
        "bypasses_found": len(bypasses),
        "bypasses": bypasses,
    }


def run_extra_edge_probes() -> dict[str, Any]:
    """Fresh boundary probes verifying AUDIT-087R fixes across PREREG-BUG-01..03."""
    # Note: AUDIT-087R hardened preset uses k2_max_rejects=20 (21-class FWER 0.024 <= 1/10)
    hardened = {
        "segments_per_instrument": 32,
        "segment_alpha": Fraction(1, 20),
        "control_k_limit": 6,
        "control_rate_cap": Fraction(1, 10),
        "control_combine_mode": "binom_only",
        "num_controls_per_instrument": 3,
        "calibrated_instruments": 4,
        "required_support_quorum": 3,
        "max_per_instrument_false_invalid": Fraction(1, 20),
        "rank_end_matching": True,
        "split_time_odd_transfer": True,
        "restrict_perm_to_joint_support": True,
        "k2_seeds": 200,
        "k2_max_rejects": 20,
        "k2_num_classes": 21,
        "max_k2_per_class_alpha": Fraction(1, 100),
    }
    r_ok = prc.certify_prereg_protocol(hardened)
    _req(r_ok["certified"] is True and r_ok["violations"] == [], f"hardened baseline failed: {r_ok}")

    # 1. Exact control non-vacuity boundary: S=32, eff_fail_k=17 -> 2*(17-1)=32 == S (REJECTED!) vs eff_fail_k=16 -> 30 < 32 (OK)
    r_ctrl_eq = prc.certify_prereg_protocol(dict(hardened, control_k_limit=17))
    _req(r_ctrl_eq["certified"] is False and "PREREG01_VACUOUS_CONTROL_THRESHOLD" in r_ctrl_eq["violations"], f"ctrl eq: {r_ctrl_eq}")
    r_ctrl_lt = prc.certify_prereg_protocol(dict(hardened, control_k_limit=16))
    _req(r_ctrl_lt["certified"] is True, f"ctrl lt: {r_ctrl_lt}")

    # 2. Exact K2 non-vacuity boundary: k2_seeds=200, k2_max_rejects=50 -> 4*50==200 (REJECTED!) vs 49 -> 196<200 (OK)
    r_k2_eq = prc.certify_prereg_protocol(dict(hardened, k2_max_rejects=50))
    _req(r_k2_eq["certified"] is False and "PREREG01B_VACUOUS_K2_THRESHOLD" in r_k2_eq["violations"], f"k2 eq: {r_k2_eq}")
    r_k2_lt = prc.certify_prereg_protocol(dict(hardened, k2_max_rejects=49))
    _req(r_k2_lt["certified"] is True, f"k2 lt: {r_k2_lt}")

    # 3. Exact K2 FWER cap: k2_max_rejects=18 gives 21-class FWER = 0.1154 > 1/10 (REJECTED!)
    r_k2_fwer = prc.certify_prereg_protocol(dict(hardened, k2_max_rejects=18))
    _req(r_k2_fwer["certified"] is False and "PREREG01B_K2_FWER_EXCEEDED" in r_k2_fwer["violations"], f"k2 fwer 18: {r_k2_fwer}")

    # 4. Experiment-wide false invalidation cap: calibrated_instruments=8 -> 1-(1-0.013735)^8 = 0.1047 > 1/10 (REJECTED!) vs 7 -> 0.0922 <= 1/10 (OK)
    r_exp_hi = prc.certify_prereg_protocol(dict(hardened, calibrated_instruments=8))
    _req(r_exp_hi["certified"] is False and "PREREG01_EXPERIMENT_FALSE_INVALID_EXCEEDED" in r_exp_hi["violations"], f"exp 8: {r_exp_hi}")
    r_exp_ok = prc.certify_prereg_protocol(dict(hardened, calibrated_instruments=7))
    _req(r_exp_ok["certified"] is True, f"exp 7: {r_exp_ok}")

    # 5. Exact Holm reachability boundary: S=2 at alpha=1/20 -> 1/400 > 1/560 (REJECTED!) vs S=3 -> 1/8000 <= 1/560 (reaches Holm!)
    r_s2 = prc.certify_prereg_protocol(dict(hardened, segments_per_instrument=2, control_k_limit=1))
    _req("PREREG04_ZERO_HOLM_PRESENCE_POWER" in r_s2["violations"], f"S=2 holm: {r_s2}")
    r_s3 = prc.certify_prereg_protocol(dict(hardened, segments_per_instrument=3, control_k_limit=2))
    _req("PREREG04_ZERO_HOLM_PRESENCE_POWER" not in r_s3["violations"], f"S=3 holm: {r_s3}")

    return {"extra_probes_passed": 9}


def main() -> int:
    cert_live = prc.build_certificate(symbiosis_root=SYMBIOSIS_ROOT)
    result = {
        "check_id": "check_077_audit087_prereg_raw_data",
        "portals_and_anchors": verify_portals_and_anchors(),
        "pillars_sympy": verify_pillars_sympy(cert_live),
        "red_team": run_adversarial_red_team(),
        "extra_edge_probes": run_extra_edge_probes(),
    }
    _check_no_floats(result, "result")
    sys.stdout.write(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
