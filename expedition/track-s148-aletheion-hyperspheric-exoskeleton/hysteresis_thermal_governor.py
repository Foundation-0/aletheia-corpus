#!/usr/bin/env python3
"""Track S148 Stage 1 (EXP-Q36c / PREREG-W19 / W19-P2-A4): `hysteresis_thermal_governor.py`
Pure-Z/Q Al-Jazari Float-Valve + Petra Stepped-Impedance + Dougong Coulomb Friction-Hysteresis
Thermal & Display Governor for `Foundation-0/aletheion`.

Strictly measures temperature stability (deg C), state-switch chatter count, and throttle-stall
avoidance ONLY — ZERO uncontrolled laptop energy/power (W or mJ/tok) claims!
Zero IEEE-754 float literals in AST, zero bare asserts, fail-closed ThermalGovError.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import hmac
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCHEMA_S148_GOV = "aletheia.s148.hysteresis_thermal_governor.v1"
PREREG_W19_SHA256 = "45b69817f62c9f40c81b4360a7dea7a34478005933e226b9c2982a76b867a010"
MAX_JSON_DEPTH = 32
MAX_INT_ABS = 10**18

# UX582HS sustained thermal gear ladder (integer degrees C, zero floats):
#   Gear 0 (NOMINAL)      -> escalates to 1 at >= 70 C; returns from 1 at <= 65 C (deadband = 5 C)
#   Gear 1 (WARM_STEP)    -> escalates to 2 at >= 78 C (GPU knee); returns from 2 at <= 73 C (deadband = 5 C)
#   Gear 2 (HIGH_GUARD)   -> escalates to 3 at >= 85 C (CPU knee); returns from 3 at <= 80 C (deadband = 5 C)
#   Gear 3 (CLAMP_GUARD)  -> ceiling clamp / display-dim protection
DEFAULT_UP_KNEES = (Fraction(70, 1), Fraction(78, 1), Fraction(85, 1))
DEFAULT_DN_KNEES = (Fraction(65, 1), Fraction(73, 1), Fraction(80, 1))


class ThermalGovError(ValueError):
    """Fail-closed error for Track S148 hysteresis thermal governor."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


def require_ok(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise ThermalGovError(code, detail)


def check_frac(val: Any, name: str) -> Fraction:
    if type(val) is Fraction:
        require_ok(abs(val.numerator) <= MAX_INT_ABS and val.denominator <= MAX_INT_ABS, "FRAC_RANGE", name)
        return val
    if type(val) is int:
        require_ok(abs(val) <= MAX_INT_ABS, "INT_RANGE", name)
        return Fraction(val, 1)
    raise ThermalGovError("BAD_FRAC", f"{name} must be Fraction or int")


def check_pos_int(val: Any, name: str) -> int:
    require_ok(type(val) is int and 0 < val <= MAX_INT_ABS, "BAD_POS_INT", f"{name} must be positive int")
    return val


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")


def validate_json_tree_no_floats(root: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    stack: List[Tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        require_ok(depth <= max_depth, "JSON_DEPTH", "JSON nesting exceeds cap")
        t = type(node)
        if t is float:
            raise ThermalGovError("FLOAT_FORBIDDEN", "Float forbidden in pure-Q governor certificate")
        if t is dict:
            for k, v in node.items():
                require_ok(type(k) is str, "BAD_KEY", "Dict key must be str")
                stack.append((v, depth + 1))
        elif t is list:
            for item in node:
                stack.append((item, depth + 1))
        elif t in (int, str, bool) or node is None:
            continue
        else:
            raise ThermalGovError("BAD_JSON_TYPE", f"Unsupported type {t.__name__}")


# ---------------------------------------------------------------------------
# Operator 1: Petra Stepped-Impedance 2-Chamber Pure-Q Thermal Spike Filter
# ---------------------------------------------------------------------------


def petra_stepped_filter_q(
    trace_c: Sequence[Any],
    k1: int = 2,
    k2: int = 2,
) -> List[Fraction]:
    """2-stage pure-Q chamber-impedance filter: y_{t+1} = y_t + (T_t - y_t)/k1, z_{t+1} = z_t + (y_{t+1} - z_t)/k2."""
    require_ok(type(trace_c) in (list, tuple) and len(trace_c) >= 1, "EMPTY_TRACE", "Trace must be non-empty list/tuple")
    c1 = check_pos_int(k1, "k1")
    c2 = check_pos_int(k2, "k2")
    require_ok(c1 >= 2 and c2 >= 2, "BAD_CHAMBER_K", "Stepped chamber impedances k1, k2 must be >= 2")
    vals = [check_frac(x, f"trace[{i}]") for i, x in enumerate(trace_c)]
    y = vals[0]
    z = vals[0]
    out: List[Fraction] = [z]
    inv1 = Fraction(1, c1)
    inv2 = Fraction(1, c2)
    for t_val in vals[1:]:
        y = y + inv1 * (t_val - y)
        z = z + inv2 * (y - z)
        out.append(z)
    return out


# ---------------------------------------------------------------------------
# Operator 2: Al-Jazari Float-Valve + Dougong Hysteresis Deadband Governor
# ---------------------------------------------------------------------------


def validate_knee_ladder(up_knees: Sequence[Fraction], dn_knees: Sequence[Fraction]) -> Tuple[Tuple[Fraction, ...], Tuple[Fraction, ...]]:
    require_ok(len(up_knees) >= 1 and len(up_knees) == len(dn_knees), "BAD_KNEES_LEN", "up/dn knees must match len >= 1")
    ups = tuple(check_frac(x, "up_knee") for x in up_knees)
    dns = tuple(check_frac(x, "dn_knee") for x in dn_knees)
    for i in range(len(ups)):
        require_ok(dns[i] < ups[i], "NONPOS_DEADBAND", "Each deadband must satisfy dn_knee < up_knee")
        if i > 0:
            require_ok(ups[i - 1] < ups[i] and dns[i - 1] < dns[i], "NON_MONO_KNEES", "Knees must be strictly increasing")
    return ups, dns


def step_hysteresis_gear(
    current_gear: int,
    temp_c: Fraction,
    up_knees: Sequence[Fraction],
    dn_knees: Sequence[Fraction],
) -> int:
    """Single-step Al-Jazari float-valve deadband transition (zero floats, exact Fraction comparison)."""
    ups, dns = validate_knee_ladder(up_knees, dn_knees)
    n_gears = len(ups)
    require_ok(type(current_gear) is int and 0 <= current_gear <= n_gears, "BAD_GEAR", "Gear out of range")
    tv = check_frac(temp_c, "temp_c")
    gear = current_gear
    while gear < n_gears and tv >= ups[gear]:
        gear += 1
    while gear > 0 and tv <= dns[gear - 1]:
        gear -= 1
    return gear


def simulate_hysteresis_vs_bangbang(
    trace_c: Sequence[Any],
    *,
    up_knees: Sequence[Fraction] = DEFAULT_UP_KNEES,
    dn_knees: Sequence[Fraction] = DEFAULT_DN_KNEES,
    k1: int = 2,
    k2: int = 2,
) -> Dict[str, Any]:
    """Compare filtered Al-Jazari/Petra/Dougong hysteresis governor vs zero-hysteresis bang-bang comparator."""
    ups, dns = validate_knee_ladder(up_knees, dn_knees)
    raw = [check_frac(x, f"trace[{i}]") for i, x in enumerate(trace_c)]
    filtered = petra_stepped_filter_q(raw, k1=k1, k2=k2)

    # Zero-hysteresis bang-bang baseline on raw temps (switches immediately across up_knees)
    bb_gears: List[int] = []
    bb_switches = 0
    for tv in raw:
        g = sum(1 for u in ups if tv >= u)
        if bb_gears and g != bb_gears[-1]:
            bb_switches += 1
        bb_gears.append(g)

    # Filtered Al-Jazari + Petra + Dougong hysteresis governor
    hyst_gears: List[int] = []
    hyst_switches = 0
    g_cur = sum(1 for u in ups if filtered[0] >= u)
    hyst_gears.append(g_cur)
    for fv in filtered[1:]:
        g_nxt = step_hysteresis_gear(g_cur, fv, ups, dns)
        if g_nxt != g_cur:
            hyst_switches += 1
        g_cur = g_nxt
        hyst_gears.append(g_cur)

    return {
        "n_ticks": len(raw),
        "bangbang_switches": bb_switches,
        "hysteresis_switches": hyst_switches,
        "bangbang_final_gear": bb_gears[-1],
        "hysteresis_final_gear": hyst_gears[-1],
        "hysteresis_max_gear": max(hyst_gears),
        "hysteresis_min_gear": min(hyst_gears),
        "filtered_peak_c": frac_str(max(filtered)),
    }


# ---------------------------------------------------------------------------
# Operator 3: Track S144 E4 Dougong Bilinear Coulomb Hysteresis Area Identity
# ---------------------------------------------------------------------------


def dougong_deadband_loop_q(
    stiffness_k: Any,
    slip_half_band_uy: Any,
    peak_excursion_um: Any,
    hardening_alpha: Any = Fraction(0, 1),
) -> Dict[str, Any]:
    """Exact pure-Q Dougong Coulomb friction-hysteresis loop area (Track S144 E4 link)."""
    kf = check_frac(stiffness_k, "stiffness_k")
    uy = check_frac(slip_half_band_uy, "slip_half_band_uy")
    um = check_frac(peak_excursion_um, "peak_excursion_um")
    af = check_frac(hardening_alpha, "hardening_alpha")
    require_ok(kf > 0 and uy > 0, "NONPOS_PARAM", "stiffness_k and slip_half_band_uy must be > 0")
    require_ok(um > uy, "NO_SLIP", "peak_excursion_um must exceed slip_half_band_uy")
    require_ok(Fraction(0, 1) <= af <= Fraction(1, 1), "BAD_ALPHA", "hardening_alpha must lie in [0, 1]")

    f_y = kf * uy
    f_m = f_y + af * kf * (um - uy)
    verts = (
        (um, f_m),
        (um - Fraction(2, 1) * uy, f_m - Fraction(2, 1) * f_y),
        (-um, -f_m),
        (-um + Fraction(2, 1) * uy, -f_m + Fraction(2, 1) * f_y),
    )
    twice_area = Fraction(0, 1)
    for i in range(4):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % 4]
        twice_area += x1 * y2 - x2 * y1
    e_shoelace = abs(twice_area) / Fraction(2, 1)
    e_formula = Fraction(4, 1) * f_y * (um - uy) * (Fraction(1, 1) - af)
    return {
        "e_diss_shoelace": frac_str(e_shoelace),
        "e_diss_formula": frac_str(e_formula),
        "area_residual": frac_str(e_shoelace - e_formula),
        "exact_match": e_shoelace == e_formula,
    }


# ---------------------------------------------------------------------------
# Fail-Closed Certificate Builder & Verifier
# ---------------------------------------------------------------------------


def certify_thermal_governor() -> Dict[str, Any]:
    """Certify G1 (0 limit-cycle chatter), G2 (stepped ramp + glitch immunity), and G3 (Dougong E4 identity)."""
    # G1: 40-tick noisy boundary oscillation around 78 C GPU sustained knee (78 +/- 2 C -> inside 5 C deadband [73, 78])
    chatter_trace = [78 if i == 0 else (76 if i % 2 == 1 else 79) for i in range(40)]
    g1 = simulate_hysteresis_vs_bangbang(chatter_trace)
    g1_pass = all((g1["bangbang_switches"] == 39, g1["hysteresis_switches"] == 0, g1["hysteresis_final_gear"] == 2))

    # G2: UX582HS thermal ramp (55 -> 88 -> 60 C) + 1-tick +6 C sensor glitch at nominal 66 C (66 -> 72 -> 66 C)
    glitch_trace = [66, 66, 72, 66, 66, 66]  # 72 C spike damped by Petra 2-chamber (k1=2, k2=2) to 66 + 6/4 = 67.5 C < 70 C!
    g2_glitch = simulate_hysteresis_vs_bangbang(glitch_trace)
    ramp_trace = [55, 62, 72, 75, 76, 80, 82, 84, 88, 90, 90, 84, 78, 74, 70, 68, 64, 62, 60, 58]
    g2_ramp = simulate_hysteresis_vs_bangbang(ramp_trace)
    g2_pass = all(
        (
            g2_glitch["bangbang_switches"] == 2,
            g2_glitch["hysteresis_switches"] == 0,
            g2_glitch["filtered_peak_c"] == "135/2",
            g2_ramp["hysteresis_max_gear"] == 3,
            g2_ramp["hysteresis_final_gear"] == 0,
        )
    )

    # G3: Exact Dougong Coulomb friction-hysteresis loop identity (Track S144 E4 deadband uy = 5/2 C, um = 5 C)
    g3_coulomb = dougong_deadband_loop_q(Fraction(4, 1), Fraction(5, 2), Fraction(5, 1), Fraction(0, 1))
    g3_elastic = dougong_deadband_loop_q(Fraction(4, 1), Fraction(5, 2), Fraction(5, 1), Fraction(1, 1))
    g3_pass = all(
        (
            g3_coulomb["exact_match"],
            g3_coulomb["area_residual"] == "0/1",
            g3_coulomb["e_diss_shoelace"] == "100/1",
            g3_elastic["exact_match"],
            g3_elastic["e_diss_shoelace"] == "0/1",
        )
    )

    all_passed = all((g1_pass, g2_pass, g3_pass))
    payload: Dict[str, Any] = {
        "schema": SCHEMA_S148_GOV,
        "prereg_w19_sha256": PREREG_W19_SHA256,
        "zero_floats": True,
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "g1_zero_chatter": {"metrics": g1, "passed": g1_pass},
        "g2_glitch_and_ramp": {"glitch": g2_glitch, "ramp": g2_ramp, "passed": g2_pass},
        "g3_dougong_e4_loop": {"coulomb": g3_coulomb, "elastic": g3_elastic, "passed": g3_pass},
        "all_passed": all_passed,
    }
    p_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    cert = dict(payload)
    cert["payload_sha256"] = p_sha
    cert["certificate_sha256"] = hashlib.sha256(_canonical_json_bytes(cert)).hexdigest()
    validate_governor_certificate(cert)
    return cert


def validate_governor_certificate(cert: Any) -> None:
    """Fail-closed semantic & cryptographic validation enforced in BOTH build and check."""
    validate_json_tree_no_floats(cert)
    require_ok(type(cert) is dict, "BAD_CERT_ROOT", "Certificate root must be dict")
    req = (
        "schema",
        "prereg_w19_sha256",
        "zero_floats",
        "energy_power_status",
        "g1_zero_chatter",
        "g2_glitch_and_ramp",
        "g3_dougong_e4_loop",
        "all_passed",
        "payload_sha256",
        "certificate_sha256",
    )
    for k in req:
        require_ok(k in cert, "MISSING_KEY", f"Missing required key {k}")
    require_ok(cert["schema"] == SCHEMA_S148_GOV, "BAD_SCHEMA", "Schema mismatch")
    require_ok(cert["prereg_w19_sha256"] == PREREG_W19_SHA256, "BAD_PREREG", "PREREG-W19 SHA mismatch")
    require_ok(cert["zero_floats"] is True, "BAD_ZERO_FLOATS", "zero_floats must be True")
    require_ok(cert["energy_power_status"] == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "BAD_ENERGY_STATUS", "Invalid energy status")

    for sec_key in ("g1_zero_chatter", "g2_glitch_and_ramp", "g3_dougong_e4_loop"):
        sec = cert[sec_key]
        require_ok(type(sec) is dict, "BAD_SECTION", f"{sec_key} must be dict")
        pf = sec.get("passed")
        require_ok(type(pf) is bool, "BAD_PASS_FLAG", f"{sec_key}.passed must be bool")
        require_ok(pf, "GATE_FAILED", f"{sec_key} failed")
    require_ok(cert["all_passed"] is True, "ALL_PASSED_FALSE", "all_passed must be True")

    payload = {k: cert[k] for k in cert if k not in ("payload_sha256", "certificate_sha256")}
    exp_p = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    got_p = cert["payload_sha256"]
    require_ok(type(got_p) is str and hmac.compare_digest(got_p, exp_p), "PAYLOAD_SHA_MISMATCH", "payload_sha256 mismatch")
    body = dict(payload)
    body["payload_sha256"] = exp_p
    exp_c = hashlib.sha256(_canonical_json_bytes(body)).hexdigest()
    got_c = cert["certificate_sha256"]
    require_ok(type(got_c) is str and hmac.compare_digest(got_c, exp_c), "CERT_SHA_MISMATCH", "certificate_sha256 mismatch")


def check_certificate_file(path: Path) -> Dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as exc:
        raise ThermalGovError("READ_OR_JSON_ERR", f"Failed to read/parse governor cert: {exc}") from exc
    validate_governor_certificate(data)
    expected = certify_thermal_governor()
    require_ok(
        hmac.compare_digest(data["certificate_sha256"], expected["certificate_sha256"]),
        "LIVE_RECOMPUTE_MISMATCH",
        "Governor cert does not match live pure-Q recomputation",
    )
    return data


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S148 Pure-Q Al-Jazari/Petra/Dougong Thermal Governor")
    group = parser.add_mutually_exclusive_group(required=False)
    group.add_argument("--standalone", action="store_true", help="Print canonical JSON certificate (default)")
    group.add_argument("--write", type=Path, help="Write canonical JSON certificate to path")
    group.add_argument("--check", type=Path, help="Fail-closed verify certificate against live recomputation")
    args = parser.parse_args(argv)
    try:
        if args.check is not None:
            cert = check_certificate_file(args.check)
            print(json.dumps({"status": "PASS", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        cert = certify_thermal_governor()
        out_text = json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
        if args.write is not None:
            args.write.write_text(out_text, encoding="utf-8")
            print(json.dumps({"status": "WRITTEN", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        sys.stdout.write(out_text)
        return 0
    except ThermalGovError as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
