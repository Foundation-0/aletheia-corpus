#!/usr/bin/env python3
"""100% Mutation-Hardened R5 Test Suite for core/continuum_core_gate.py.

Zero bare asserts, zero floats (fractions.Fraction & int ONLY).
Tests every single guard and exact boundary condition in continuum_core_gate.py.
"""
from __future__ import annotations

from fractions import Fraction
import sys
from typing import Any, Callable, Dict

import continuum_core_gate as gate


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TEST_FAIL: {msg}")


def expect_err(fn: Callable[[], Any], expected_code: str, label: str) -> None:
    try:
        fn()
    except gate.VerificationError as exc:
        if exc.code != expected_code:
            raise RuntimeError(f"{label}: expected {expected_code}, got {exc.code} ({exc.detail})") from exc
        return
    raise RuntimeError(f"{label}: expected {expected_code}, but succeeded")


def valid_tier1_manifest() -> Dict[str, Any]:
    return {
        "schema": "aletheia.lean_tier_manifest.v1",
        "tier": "Tier1_Classical",
        "toolchain": "leanprover/lean4:v4.36.0",
        "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "forbidden_axioms": ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"],
        "tier0_local_deps": ["../core"],
        "one_way_import_policy": {
            "tier1_imports_tier0": True,
            "tier0_imports_tier1": False,
            "tier0_packages_must_be_empty": True,
        },
        "clean_room_attestation": {
            "zero_vendored_atlas_lean": True,
            "zero_vendored_aquariuslab": True,
            "zero_vendored_noncommercial": True,
            "license": "Apache-2.0",
        },
        "flagship_bridges": [f"AnalyticBridge.B{i}" for i in range(8)],
    }


def main() -> int:
    # 1. IntervalQ & interval_inv (exact equality boundary + negative/zero/inverted)
    pt = gate.IntervalQ(Fraction(2, 1), Fraction(2, 1))
    check(pt.width == 0 and pt.contains(Fraction(2, 1)), "point interval boundary")
    inv_pt = gate.interval_inv(pt)
    check(inv_pt.lo == Fraction(1, 2) and inv_pt.hi == Fraction(1, 2), "inv point")
    expect_err(lambda: gate.IntervalQ(Fraction(3, 2), Fraction(1, 2)), "ERR_INVALID_INTERVAL_ORDER", "inverted iv")
    expect_err(lambda: gate.interval_inv(gate.IntervalQ(Fraction(0, 1), Fraction(1, 1))), "ERR_NONPOSITIVE_RECIPROCAL_INTERVAL", "lo==0")
    expect_err(lambda: gate.interval_inv(gate.IntervalQ(Fraction(-1, 2), Fraction(1, 2))), "ERR_NONPOSITIVE_RECIPROCAL_INTERVAL", "lo<0")

    # 2. check_steklov_sandwich (exact s_lo and s_hi boundaries + all 5 error paths)
    t_ok = Fraction(1, 2)
    s_lo = t_ok * (Fraction(1, 1) - t_ok / 3)
    s_hi = t_ok * (Fraction(1, 1) - t_ok / 3 + Fraction(2, 45) * t_ok * t_ok)
    lo1, r1, hi1 = gate.check_steklov_sandwich(t_ok, s_lo)
    check(lo1 <= r1 <= hi1, "s_lo boundary")
    lo2, r2, hi2 = gate.check_steklov_sandwich(t_ok, s_hi)
    check(lo2 <= r2 <= hi2, "s_hi boundary")
    expect_err(lambda: gate.check_steklov_sandwich(Fraction(0, 1), Fraction(1, 1)), "ERR_STEKLOV_T_NONPOS", "t==0")
    expect_err(lambda: gate.check_steklov_sandwich(Fraction(3, 1), Fraction(1, 1)), "ERR_STEKLOV_T_GE_3", "t==3")
    expect_err(lambda: gate.check_steklov_sandwich(Fraction(1, 2), Fraction(0, 1)), "ERR_STEKLOV_S_NONPOS", "s==0")
    expect_err(lambda: gate.check_steklov_sandwich(t_ok, s_lo - Fraction(1, 1000)), "ERR_STEKLOV_S_BELOW_BRACKET", "s<s_lo")
    expect_err(lambda: gate.check_steklov_sandwich(t_ok, s_hi + Fraction(1, 1000)), "ERR_STEKLOV_S_ABOVE_BRACKET", "s>s_hi")

    # 3. bruhat_tits_modulus (exact p==2, rho==0 boundaries + all 4 error paths)
    check(gate.bruhat_tits_modulus(2, Fraction(0, 1), Fraction(1, 10)) == 1, "p=2,rho=0")
    check(gate.bruhat_tits_modulus(2, Fraction(1, 1), Fraction(1, 10)) == 20, "p=2,rho=1")
    expect_err(lambda: gate.bruhat_tits_modulus(1, Fraction(0, 1), Fraction(1, 10)), "ERR_BRUHAT_P_LT_2", "p==1")
    expect_err(lambda: gate.bruhat_tits_modulus(2, Fraction(-1, 10), Fraction(1, 10)), "ERR_BRUHAT_RHO_NEG", "rho<0")
    expect_err(lambda: gate.bruhat_tits_modulus(2, Fraction(2, 1), Fraction(1, 10)), "ERR_BRUHAT_CRITICAL_PINCH", "rho==p")
    expect_err(lambda: gate.bruhat_tits_modulus(2, Fraction(1, 1), Fraction(0, 1)), "ERR_BRUHAT_EPS_NONPOS", "eps==0")

    # 4. check_lumpable_row_sums (pass + all 4 row failures)
    ok_args = (
        Fraction(1, 2), Fraction(1, 4), Fraction(1, 5), Fraction(11, 20), Fraction(1, 4),
        Fraction(1, 3), Fraction(1, 3), Fraction(1, 6), Fraction(1, 2), Fraction(1, 3),
    )
    gate.check_lumpable_row_sums(*ok_args)
    expect_err(lambda: gate.check_lumpable_row_sums(Fraction(1, 3), *ok_args[1:]), "ERR_LUMP_ROW_A1", "A1")
    expect_err(lambda: gate.check_lumpable_row_sums(ok_args[0], ok_args[1], Fraction(1, 3), *ok_args[3:]), "ERR_LUMP_ROW_A2", "A2")
    expect_err(lambda: gate.check_lumpable_row_sums(*ok_args[:5], Fraction(1, 2), *ok_args[6:]), "ERR_LUMP_ROW_B1", "B1")
    expect_err(lambda: gate.check_lumpable_row_sums(*ok_args[:7], Fraction(1, 2), *ok_args[8:]), "ERR_LUMP_ROW_B2", "B2")

    # 5. enforce_axiom_tier & classify_axiom_profile
    check(gate.enforce_axiom_tier(["propext", "Quot.sound"], "Tier0_PureConstructive") == "Tier0_PureConstructive", "t0")
    check(gate.enforce_axiom_tier(["propext", "Classical.choice", "Quot.sound"], "Tier1_Classical") == "Tier1_Classical", "t1")
    expect_err(lambda: gate.enforce_axiom_tier(["propext", "sorryAx"], "Tier0_PureConstructive"), "ERR_UNSOUND_AXIOM", "unsound")
    expect_err(lambda: gate.enforce_axiom_tier(["propext", "Classical.choice"], "Tier0_PureConstructive"), "ERR_TIER_CONFLATION", "conflation")
    expect_err(lambda: gate.enforce_axiom_tier(["propext"], "Tier9_Bogus"), "ERR_UNKNOWN_CLAIMED_TIER", "unknown tier")

    # 6. audit_tier0_lake_manifest
    gate.audit_tier0_lake_manifest({"version": "1.3.0", "packages": []})
    expect_err(lambda: gate.audit_tier0_lake_manifest([]), "ERR_TIER0_MANIFEST_NOT_DICT", "not dict")
    expect_err(lambda: gate.audit_tier0_lake_manifest({}), "ERR_TIER0_MANIFEST_NO_PACKAGES", "no packages")
    expect_err(lambda: gate.audit_tier0_lake_manifest({"packages": "bad"}), "ERR_TIER0_MANIFEST_BAD_PACKAGES", "bad packages")
    expect_err(lambda: gate.audit_tier0_lake_manifest({"packages": [{"name": "mathlib"}]}), "ERR_TIER0_NONEMPTY_PACKAGES", "nonempty")

    # 7. audit_tier0_lean_source
    gate.audit_tier0_lean_source("Ok.lean", "-- comment mentioning sorry\n/- block admit -/\ntheorem t : True := trivial\n")
    expect_err(lambda: gate.audit_tier0_lean_source("L.lean", "import Mathlib\n"), "ERR_TIER0_IMPORTS_TIER1_LEAK", "import mathlib")
    expect_err(lambda: gate.audit_tier0_lean_source("L.lean", "import AnalyticBridge\n"), "ERR_TIER0_IMPORTS_TIER1_LEAK", "import bridge")
    expect_err(lambda: gate.audit_tier0_lean_source("E.lean", "theorem t : False := sorry\n"), "ERR_TIER0_LEAN_ESCAPE", "sorry")
    home_probe = "-- " + "/ho" + "me/alice/x\n"
    users_probe = "-- " + "/Us" + "ers/bob/x\n"
    expect_err(lambda: gate.audit_tier0_lean_source("H1.lean", home_probe), "ERR_RAW_HOME_PATH", "home leak")
    expect_err(lambda: gate.audit_tier0_lean_source("H2.lean", users_probe), "ERR_RAW_HOME_PATH", "users leak")

    # 8. audit_tier1_manifest (every single field tested!)
    tc = "leanprover/lean4:v4.36.0"
    gate.audit_tier1_manifest(valid_tier1_manifest(), tc)
    expect_err(lambda: gate.audit_tier1_manifest([], tc), "ERR_TIER1_NOT_DICT", "not dict")
    for field, bad_val, code in [
        ("schema", "bad", "ERR_TIER1_SCHEMA"),
        ("tier", "Tier0_PureConstructive", "ERR_TIER1_TIER"),
        ("toolchain", "leanprover/lean4:v4.11.0", "ERR_TIER1_TOOLCHAIN"),
        ("allowed_axioms", ["propext"], "ERR_TIER1_ALLOWED_AXIOMS"),
        ("forbidden_axioms", ["sorryAx"], "ERR_TIER1_FORBIDDEN_AXIOMS"),
        ("tier0_local_deps", ["../wrong"], "ERR_TIER1_LOCAL_DEPS"),
        ("flagship_bridges", "not_a_list", "ERR_TIER1_BRIDGES_TYPE"),
        ("flagship_bridges", ["only_one"], "ERR_TIER1_BRIDGES_COUNT"),
    ]:
        m = valid_tier1_manifest()
        m[field] = bad_val
        expect_err(lambda m=m: gate.audit_tier1_manifest(m, tc), code, f"t1_{field}")
    for subk, badv, code in [
        ("tier1_imports_tier0", False, "ERR_TIER1_POLICY_T1_T0"),
        ("tier0_imports_tier1", True, "ERR_TIER1_POLICY_T0_T1"),
        ("tier0_packages_must_be_empty", False, "ERR_TIER1_POLICY_EMPTY_PKGS"),
    ]:
        m = valid_tier1_manifest()
        m["one_way_import_policy"][subk] = badv
        expect_err(lambda m=m: gate.audit_tier1_manifest(m, tc), code, f"policy_{subk}")
    for subk, badv, code in [
        ("zero_vendored_atlas_lean", False, "ERR_TIER1_CLEAN_ROOM_ATLAS"),
        ("zero_vendored_aquariuslab", False, "ERR_TIER1_CLEAN_ROOM_AQUA"),
        ("zero_vendored_noncommercial", False, "ERR_TIER1_CLEAN_ROOM_NC"),
        ("license", "GPL-3.0", "ERR_TIER1_LICENSE"),
    ]:
        m = valid_tier1_manifest()
        m["clean_room_attestation"][subk] = badv
        expect_err(lambda m=m: gate.audit_tier1_manifest(m, tc), code, f"clean_{subk}")

    # 9. audit_lake_build_result & audit_verify_axioms_stdout (exact min_decls boundary!)
    gate.audit_lake_build_result(0, "Build completed successfully (10 jobs).", "")
    expect_err(lambda: gate.audit_lake_build_result(1, "", "error"), "ERR_LAKE_BUILD_FAILED", "rc=1")
    expect_err(lambda: gate.audit_lake_build_result(0, "warning: unused var", ""), "ERR_LAKE_BUILD_WARNINGS", "warning")

    sample_out = (
        "'T1' does not depend on any axioms\n"
        "'T2' depends on axioms: [propext, Quot.sound]\n"
    )
    cnt, axs = gate.audit_verify_axioms_stdout(sample_out, min_decls=2, claimed_tier="Tier0_PureConstructive")
    check(cnt == 2 and axs == ("Quot.sound", "propext"), "verify axioms exact boundary")
    expect_err(
        lambda: gate.audit_verify_axioms_stdout("'T' depends on axioms: malformed\n", 1, "Tier0_PureConstructive"),
        "ERR_AXIOM_LINE_PARSE",
        "malformed axiom line",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_stdout("UNEXPECTED GARBAGE\n", 0, "Tier0_PureConstructive"),
        "ERR_VERIFY_AXIOMS_UNEXPECTED_LINE",
        "unexpected line",
    )
    expect_err(
        lambda: gate.audit_verify_axioms_stdout(sample_out, min_decls=3, claimed_tier="Tier0_PureConstructive"),
        "ERR_VERIFY_AXIOMS_TOO_FEW",
        "too few decls",
    )

    print("PASS | continuum_core_gate R5 suite | all guards & boundaries verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())
