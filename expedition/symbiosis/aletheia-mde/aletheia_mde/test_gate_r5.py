#!/usr/bin/env python3
"""
Focused R5 mutation-test harness for `aletheia_mde/zone_canon.py` and
`aletheia_mde/bareiss_gram_gate.py` (invoked by `aletheia mutate`).

Tests EVERY refusal guard and boundary condition cleanly with zero bare `assert`s.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

PKG_ROOT = Path(__file__).resolve().parent.parent
if str(PKG_ROOT) not in sys.path:
    sys.path.insert(0, str(PKG_ROOT))

from aletheia_mde.bareiss_gram_gate import (
    GramGateError,
    bareiss_symmetric_inertia,
    verify_integer_psd_certificate,
    verify_integer_rejection_witness,
)
from aletheia_mde.zone_canon import (
    ContestedPreferenceError,
    ZONE_CANON_LIMIT,
    ZoneCanonError,
    build_aletheia_mde_manifest,
    canonicalize_zone_json_text,
    compute_zone_canon_id,
    encode_zone_canon_bytes,
    parse_zone_canon_text,
    route_mde_slot,
    verify_aletheia_mde_manifest,
)


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"R5 TEST FAILED: {msg}")


def _must_raise(fn, exc_cls, label: str, *, code: str | None = None) -> None:
    try:
        fn()
    except exc_cls as exc:
        if code is not None and getattr(exc, "code", None) != code:
            raise RuntimeError(f"R5 CODE MISMATCH ({label}): expected {code!r}, got {getattr(exc, 'code', None)!r}")
        return
    raise RuntimeError(f"R5 MUST-FAIL CONTROL DID NOT RAISE ({label})")


def test_zone_canon_guards() -> None:
    # Positive boundaries: exact +/- (2^53 - 1), control chars, astral UTF-8, bool, null
    raw, dig = canonicalize_zone_json_text('{"b":[true,false,null],"a":9007199254740991,"c":-9007199254740991}')
    _req(raw == b'{"a":9007199254740991,"b":[true,false,null],"c":-9007199254740991}', "canon mismatch")
    _req(len(dig) == 64, "bad sha256")
    raw_esc, _ = canonicalize_zone_json_text('{"k":"\\"\\\\\\b\\f\\n\\r\\t\\u0001\\u001f\\u0020"}')
    _req(b'\\u0001\\u001f ' in raw_esc, f"bad escape: {raw_esc!r}")
    _req(encode_zone_canon_bytes({"x": ZONE_CANON_LIMIT}) == b'{"x":9007199254740991}', "limit encode failed")

    # Negative controls covering every guard & exact error code in zone_canon.py
    _must_raise(lambda: canonicalize_zone_json_text(""), ZoneCanonError, "empty", code="EMPTY_JSON")
    _must_raise(lambda: canonicalize_zone_json_text("   "), ZoneCanonError, "spaces", code="EMPTY_JSON")
    _must_raise(lambda: parse_zone_canon_text('{"s":-0}'), ZoneCanonError, "neg_zero", code="NEGATIVE_ZERO")
    _must_raise(lambda: parse_zone_canon_text('{"n":' + "9" * 40 + "}"), ZoneCanonError, "int_len_40", code="INT_OUT_OF_RANGE")
    _must_raise(lambda: parse_zone_canon_text('{"n":' + "9" * 41 + "}"), ZoneCanonError, "int_len_41", code="INT_TOKEN_TOO_LONG")
    _must_raise(lambda: parse_zone_canon_text('{"n":9007199254740992}'), ZoneCanonError, "int_2_53", code="INT_OUT_OF_RANGE")
    _must_raise(lambda: parse_zone_canon_text('{"s":0.0}'), ZoneCanonError, "float", code="FLOAT_FORBIDDEN")
    _must_raise(lambda: parse_zone_canon_text('{"s":NaN}'), ZoneCanonError, "nan", code="NON_JSON_CONSTANT")
    _must_raise(lambda: parse_zone_canon_text('{"a":1,"a":2}'), ZoneCanonError, "dup_key", code="DUPLICATE_KEY")
    _must_raise(lambda: parse_zone_canon_text("{bad"), ZoneCanonError, "bad_json", code="INVALID_JSON")
    _must_raise(lambda: encode_zone_canon_bytes(ZONE_CANON_LIMIT + 1), ZoneCanonError, "encode_over_limit", code="INT_OUT_OF_RANGE")
    _must_raise(lambda: encode_zone_canon_bytes(1.5), ZoneCanonError, "encode_float", code="FLOAT_FORBIDDEN")
    _must_raise(lambda: encode_zone_canon_bytes("\ud800"), ZoneCanonError, "lone_surrogate_lo", code="LONE_SURROGATE")
    _must_raise(lambda: encode_zone_canon_bytes("\udfff"), ZoneCanonError, "lone_surrogate_hi", code="LONE_SURROGATE")
    _must_raise(lambda: encode_zone_canon_bytes({1: "a"}), ZoneCanonError, "non_str_key", code="NON_STRING_KEY")
    _must_raise(lambda: encode_zone_canon_bytes(object()), ZoneCanonError, "unsupported_type", code="UNSUPPORTED_TYPE")
    _must_raise(lambda: compute_zone_canon_id([]), ZoneCanonError, "non_mapping_manifest", code="INVALID_MANIFEST")  # type: ignore[arg-type]

    # Manifest & routing guards
    mf = build_aletheia_mde_manifest(scale_den_log2=4)
    verify_aletheia_mde_manifest(mf)
    mf24 = build_aletheia_mde_manifest(scale_den_log2=24)
    verify_aletheia_mde_manifest(mf24)
    _must_raise(lambda: build_aletheia_mde_manifest(scale_den_log2=3), ZoneCanonError, "log2_3")
    _must_raise(lambda: build_aletheia_mde_manifest(scale_den_log2=25), ZoneCanonError, "log2_25")
    _must_raise(lambda: build_aletheia_mde_manifest(domain_mdes=("BAD!",)), ZoneCanonError, "bad_slug")

    mf_base = build_aletheia_mde_manifest()
    for field, val in (
        ("schema", "bad"),
        ("canon_rule", "bad"),
        ("plane1_authoritative", False),
        ("plane2_oracle_compilation_forbidden", False),
        ("domains", ["physics-mde"]),
        ("zones", []),
    ):
        t = json.loads(json.dumps(mf_base))
        t[field] = val
        t["manifest_id"] = compute_zone_canon_id(t)
        _must_raise(lambda m=t: verify_aletheia_mde_manifest(m), ZoneCanonError, f"bad_{field}")

    t_drift = json.loads(json.dumps(mf_base))
    t_drift["version"] = "9.9.9"
    _must_raise(lambda: verify_aletheia_mde_manifest(t_drift), ZoneCanonError, "drift")

    # Zone entry checks
    for mutate_zone in (
        lambda z: z.__setitem__("zone", "unknown_zone"),
        lambda z: z.__setitem__("l1_bank_tag", -1),
        lambda z: z.__setitem__("scale_den_log2", 0),
        lambda z: z["scales_num"].__setitem__("aletheia", 1025),
        lambda z: z["scales_num"].__setitem__("rogue", 1),
        lambda z: z["protection_flags"].__setitem__("allow_weight_oracle_compilation", True),
        lambda z: z["protection_flags"].__setitem__("protect_axioms", 1),
    ):
        tz = json.loads(json.dumps(mf_base))
        mutate_zone(tz["zones"][0])
        tz["manifest_id"] = compute_zone_canon_id(tz)
        _must_raise(lambda m=tz: verify_aletheia_mde_manifest(m), ZoneCanonError, "zone_entry_bad")

    # Duplicate zone check
    tdup = json.loads(json.dumps(mf_base))
    tdup["zones"].append(dict(tdup["zones"][0]))
    tdup["manifest_id"] = compute_zone_canon_id(tdup)
    _must_raise(lambda: verify_aletheia_mde_manifest(tdup), ZoneCanonError, "dup_zone")

    # Routing checks
    _must_raise(lambda: route_mde_slot(mf_base, zone="missing", active_domains=["aletheia"]), ZoneCanonError, "bad_zone")
    _must_raise(lambda: route_mde_slot(mf_base, zone="prose", active_domains=["ghost"]), ZoneCanonError, "bad_dom")
    _must_raise(lambda: route_mde_slot(mf_base, zone="probe_code", active_domains=["aletheia", "weft-eido"]),
                ContestedPreferenceError, "hv2_probe")
    _must_raise(lambda: route_mde_slot(mf_base, zone="condensed_packet", active_domains=["aletheia"],
                                       contains_exact_claims=True, data_eido_skip_marked=False),
                ContestedPreferenceError, "hv2_condense")
    ok_r = route_mde_slot(mf_base, zone="probe_code", active_domains=["aletheia", "weft-eido"],
                          plane1_precedence_override="aletheia")
    _req(ok_r.active_scales_num["aletheia"] == 1024 and ok_r.active_scales_num["weft-eido"] == 0, "override")


def test_bareiss_cert_guards() -> None:
    # Positive boundary: zero matrix, PSD rank-1, indefinite 2x2 zero-diagonal
    r0 = bareiss_symmetric_inertia([[0, 0], [0, 0]])
    _req(r0["inertia"] == (0, 0, 2) and r0["is_psd"], "zero matrix")
    r_psd = bareiss_symmetric_inertia([[2, 1], [1, 2]])
    _req(r_psd["inertia"] == (2, 0, 0) and verify_integer_psd_certificate([[2, 1], [1, 2]], r_psd["psd_certificate"]), "psd")
    r_ind = bareiss_symmetric_inertia([[0, 2], [2, 0]])
    _req(r_ind["inertia"] == (1, 1, 0) and verify_integer_rejection_witness([[0, 2], [2, 0]], r_ind["rejection_witness"]) < 0, "indef")

    # Negative controls on bareiss & cert verifiers
    _must_raise(lambda: bareiss_symmetric_inertia([]), GramGateError, "empty")
    _must_raise(lambda: bareiss_symmetric_inertia([[1, 2], [1]]), GramGateError, "ragged")
    _must_raise(lambda: bareiss_symmetric_inertia([[1.0]]), GramGateError, "float")  # type: ignore[list-item]
    _must_raise(lambda: bareiss_symmetric_inertia([[True]]), GramGateError, "bool")
    _must_raise(lambda: bareiss_symmetric_inertia([[1, 2]]), GramGateError, "nonsquare")
    _must_raise(lambda: bareiss_symmetric_inertia([[1, 2], [3, 1]]), GramGateError, "asymmetric")

    # Forged PSD certificate controls
    c = dict(r_psd["psd_certificate"])
    _must_raise(lambda: verify_integer_psd_certificate([[2, 1], [1, 2]], {**c, "perm": [0, 0]}), GramGateError, "bad_perm")
    _must_raise(lambda: verify_integer_psd_certificate([[2, 1], [1, 2]], {**c, "cert_scale_C": 0}), GramGateError, "zero_C")
    _must_raise(lambda: verify_integer_psd_certificate([[2, 1], [1, 2]], {**c, "weights": [0, 1]}), GramGateError, "zero_w")
    _must_raise(lambda: verify_integer_psd_certificate([[2, 1], [1, 2]], {**c, "weights": [999, 1]}), GramGateError, "bad_id")
    # Invalid rejection witness (x^T M x >= 0)
    _must_raise(lambda: verify_integer_rejection_witness([[2, 1], [1, 2]], [1, 0]), GramGateError, "pos_witness")
    _must_raise(lambda: verify_integer_rejection_witness([[0, 2], [2, 0]], [1, 0]), GramGateError, "zero_witness")


def main() -> int:
    test_zone_canon_guards()
    test_bareiss_cert_guards()
    print("R5_GUARDS_ALL_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
