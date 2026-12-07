#!/usr/bin/env python3
"""
R5 adversarial, tamper-resistance, AST-purity, and 100% mutation-killing test suite
for Track S21h (`compile_point_charges_lean_cert.py`).

Pure Python 3 stdlib only. Zero bare `assert`s. Zero IEEE-754 floats. Zero skips.
"""
from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
import copy
from fractions import Fraction
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import compile_point_charges_lean_cert as mod  # noqa: E402


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _expect_s21h_error(code: str, fn, *args, **kwargs) -> mod.S21hError:
    try:
        fn(*args, **kwargs)
    except mod.S21hError as exc:
        _req(exc.code == code, f"expected S21hError({code!r}), got {exc.code!r}: {exc.detail}")
        return exc
    raise AssertionError(f"expected S21hError({code!r}) but call succeeded")


def _load_real_pack() -> dict:
    raw = mod.read_regular_bytes(TRACK_DIR / mod.WITNESS_PACK_FILENAME, mod.WITNESS_PACK_FILENAME)
    return mod.parse_strict_json_bytes(raw, mod.WITNESS_PACK_FILENAME)


def _clean_axiom_stdout() -> str:
    lines: list[str] = []
    for idx, nm in enumerate(mod.EXPECTED_THEOREM_NAMES):
        if idx < 11:
            lines.append(f"'{nm}' depends on axioms: [propext, Quot.sound]")
        elif idx < 14:
            # Exercise Lean 4.36.0 wrapped pretty-printer output
            lines.append(f"'{nm}' depends on axioms: [propext,")
            lines.append(" Quot.sound]")
        elif idx == 20:
            lines.append(f"'{nm}' depends on axioms: [propext]")
        else:
            lines.append(f"'{nm}' does not depend on any axioms")
    return "\n".join(lines) + "\n"


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with redirect_stdout(out_buf), redirect_stderr(err_buf):
        rc = mod.main(argv)
    return rc, out_buf.getvalue(), err_buf.getvalue()


class TestTrackS21hPointChargesLeanCompilerR5(unittest.TestCase):
    def test_01_ast_purity_zero_floats_zero_asserts_zero_forbidden_literals(self) -> None:
        """Verify compiler & test sources contain zero bare asserts, zero floats, zero forbidden literals."""
        for fname in ("compile_point_charges_lean_cert.py", "test_s21h_point_charges_lean_r5.py"):
            src = (TRACK_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                _req(not isinstance(node, ast.Assert), f"bare assert found in {fname}:{getattr(node, 'lineno', 0)}")
                if isinstance(node, ast.Constant):
                    _req(not isinstance(node.value, float), f"float literal found in {fname}:{node.lineno}")
                if isinstance(node, ast.Call):
                    if isinstance(node.func, ast.Name):
                        _req(node.func.id != "float", f"float() call in {fname}:{node.lineno}")
                    elif isinstance(node.func, ast.Attribute):
                        _req(
                            node.func.attr not in ("from_float", "from_decimal", "sqrt", "log", "exp"),
                            f"forbidden float/transcendental call {node.func.attr} in {fname}:{node.lineno}",
                        )
                if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
                    if isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
                        raise AssertionError(f"negative exponent Pow found in {fname}:{node.lineno}")
            if fname == "compile_point_charges_lean_cert.py":
                _req("/dev/" + "null" not in src, "forbidden null-device literal in compiler")
                _req("4-" + "mode" not in src, "forbidden mode literal in compiler")
                _req("/" + "home/" not in src, "forbidden home path leak in compiler")

    def test_02_exact_primitives_parse_q_int_hex_strict_json_and_io(self) -> None:
        """Exhaustive positive & refusal coverage for exact parsers and strict file IO."""
        _req(mod.parse_q("0", "q") == Fraction(0), "zero")
        _req(mod.parse_q("-42", "q") == Fraction(-42), "neg int")
        _req(mod.parse_q("3/7", "q") == Fraction(3, 7), "reduced frac")
        _req(mod.parse_q("-5/12", "q") == Fraction(-5, 12), "neg frac")
        _req(mod.fmt_q(Fraction(7, 1)) == "7" and mod.fmt_q(Fraction(-3, 5)) == "-3/5", "fmt_q")
        # Exact MAX_INT_DIGITS boundary (120 accepted, 121 rejected)
        big_ok = "9" * mod.MAX_INT_DIGITS
        big_bad = "9" * (mod.MAX_INT_DIGITS + 1)
        _req(mod.parse_q(big_ok, "b") == Fraction(int(big_ok), 1), "max digits int ok")
        _req(mod.parse_q(f"-{big_ok}", "b") == Fraction(-int(big_ok), 1), "max digits neg int ok")
        _req(mod.parse_q(f"{big_ok}/2", "b") == Fraction(int(big_ok), 2), "max digits num ok")
        _expect_s21h_error("INT_TOO_LARGE", mod.parse_q, big_bad, "b")
        _expect_s21h_error("INT_TOO_LARGE", mod.parse_q, f"{big_bad}/2", "b")
        _expect_s21h_error("INT_TOO_LARGE", mod.parse_q, f"1/{big_bad}", "b")

        for bad_val in (1, True, None, ["1"]):
            _expect_s21h_error("INVALID_Q_TYPE", mod.parse_q, bad_val, "q")
        for bad_fmt in ("", " 1", "01", "-0", "+1", "1.5", "1/0", "1/-2", "1/02", "abc"):
            _expect_s21h_error("INVALID_Q_FORMAT", mod.parse_q, bad_fmt, "q")
        _expect_s21h_error("NON_CANONICAL_Q", mod.parse_q, "3/1", "q")
        _expect_s21h_error("NON_REDUCED_Q", mod.parse_q, "2/4", "q")
        _expect_s21h_error("NON_REDUCED_Q", mod.parse_q, "0/5", "q")

        # require_exact_int & require_hex64
        _req(mod.require_exact_int(5, "x", min_val=5, max_val=5) == 5, "exact boundary int")
        _expect_s21h_error("INVALID_INT", mod.require_exact_int, True, "x")
        _expect_s21h_error("INVALID_INT", mod.require_exact_int, "5", "x")
        _expect_s21h_error("INT_OUT_OF_RANGE", mod.require_exact_int, 4, "x", min_val=5)
        _expect_s21h_error("INT_OUT_OF_RANGE", mod.require_exact_int, 6, "x", max_val=5)
        h64 = "0123456789abcdef" * 4
        _req(mod.require_hex64(h64, "h") == h64, "valid hex64")
        for bad_h in (123, h64[:-1], h64 + "0", h64.upper(), "g" * 64):
            _expect_s21h_error("INVALID_HEX64", mod.require_hex64, bad_h, "h")

        # parse_strict_json_bytes
        _req(mod.parse_strict_json_bytes(b'{"a":1}\n', "j") == {"a": 1}, "valid json")
        # Exact MAX_FILE_BYTES boundary must pass
        exact_json = b'{"a":"' + (b"x" * (mod.MAX_FILE_BYTES - 8)) + b'"}'
        _req(len(exact_json) == mod.MAX_FILE_BYTES and len(mod.parse_strict_json_bytes(exact_json, "j")["a"]) == mod.MAX_FILE_BYTES - 8, "exact max json ok")
        _expect_s21h_error("BAD_FILE_SIZE", mod.parse_strict_json_bytes, b"", "j")
        _expect_s21h_error("BAD_FILE_SIZE", mod.parse_strict_json_bytes, b" " * (mod.MAX_FILE_BYTES + 1), "j")
        _expect_s21h_error("BAD_BYTES", mod.parse_strict_json_bytes, b'{"a":1}\x00', "j")
        _expect_s21h_error("BAD_BYTES", mod.parse_strict_json_bytes, b'{"a":1}\r\n', "j")
        _expect_s21h_error("NON_ASCII_JSON", mod.parse_strict_json_bytes, '{"a":"\u00e9"}'.encode("utf-8"), "j")
        _expect_s21h_error("FLOAT_FORBIDDEN", mod.parse_strict_json_bytes, b'{"a":1.5}\n', "j")
        _expect_s21h_error("JSON_CONSTANT_FORBIDDEN", mod.parse_strict_json_bytes, b'{"a":NaN}\n', "j")
        _expect_s21h_error("DUPLICATE_JSON_KEY", mod.parse_strict_json_bytes, b'{"a":1,"a":2}\n', "j")
        _expect_s21h_error("INVALID_JSON", mod.parse_strict_json_bytes, b"{bad", "j")
        _expect_s21h_error("JSON_NOT_OBJECT", mod.parse_strict_json_bytes, b"[1,2]\n", "j")

        # read_regular_bytes & write_regular_atomic_0600
        with tempfile.TemporaryDirectory(prefix="s21h_io_") as td:
            root = Path(td)
            f_ok = root / "sample.bin"
            mod.write_regular_atomic_0600(f_ok, b"hello")
            _req(mod.read_regular_bytes(f_ok, "s") == b"hello", "roundtrip")
            _req((os.lstat(f_ok).st_mode & 0o777) == 0o600, "0600 mode")

            exact_f = root / "exact.bin"
            exact_f.write_bytes(b"y" * mod.MAX_FILE_BYTES)
            _req(len(mod.read_regular_bytes(exact_f, "ex")) == mod.MAX_FILE_BYTES, "exact max file ok")

            _expect_s21h_error("PARENT_NOT_DIR", mod.write_regular_atomic_0600, root / "no_dir" / "x", b"a")
            _expect_s21h_error("IO_ERROR", mod.read_regular_bytes, root / "missing.bin", "m")
            d_bad = root / "subdir"
            d_bad.mkdir()
            _expect_s21h_error("NON_REGULAR_FILE", mod.read_regular_bytes, d_bad, "d")
            s_bad = root / "link.bin"
            os.symlink(f_ok, s_bad)
            _expect_s21h_error("NON_REGULAR_FILE", mod.read_regular_bytes, s_bad, "sym")
            if hasattr(os, "mkfifo"):
                p_bad = root / "pipe.bin"
                os.mkfifo(p_bad)
                _expect_s21h_error("NON_REGULAR_FILE", mod.read_regular_bytes, p_bad, "fifo")
            big_f = root / "big.bin"
            big_f.write_bytes(b"x" * (mod.MAX_FILE_BYTES + 1))
            _expect_s21h_error("BAD_FILE_SIZE", mod.read_regular_bytes, big_f, "big")
            # Separate lstat-cap, fstat-reg, and streaming-cap TOCTOU guards
            real_st = os.lstat(f_ok)
            fake_big_st = os.stat_result((real_st.st_mode, 0, 0, 1, 0, 0, mod.MAX_FILE_BYTES + 1, 0, 0, 0))
            with mock.patch.object(os, "lstat", return_value=fake_big_st):
                _expect_s21h_error("BAD_FILE_SIZE", mod.read_regular_bytes, f_ok, "lstat_cap")
            fake_fifo_st = os.stat_result((stat.S_IFIFO | 0o600, 0, 0, 1, 0, 0, 5, 0, 0, 0))
            with mock.patch.object(os, "fstat", return_value=fake_fifo_st):
                _expect_s21h_error("NON_REGULAR_FILE", mod.read_regular_bytes, f_ok, "fstat_fifo")
            fake_small_st = os.stat_result((real_st.st_mode, 0, 0, 1, 0, 0, 1, 0, 0, 0))
            with mock.patch.object(os, "lstat", return_value=fake_small_st):
                _expect_s21h_error("BAD_FILE_SIZE", mod.read_regular_bytes, big_f, "stream_cap")
            # Write failure cleanup branch
            with mock.patch.object(os, "replace", side_effect=OSError("boom")):
                try:
                    mod.write_regular_atomic_0600(root / "fail.bin", b"abc")
                    raise AssertionError("expected OSError")
                except OSError:
                    pass
            _req(not any(p.name.startswith(".s21h_") for p in root.iterdir()), "temp file cleaned on replace failure")

    def test_03_equilibrium_and_off_plane_witness_validation_and_refusals(self) -> None:
        """Positive + every refusal branch on equilibrium & off-plane confinement validators."""
        pack = _load_real_pack()
        eq0 = copy.deepcopy(pack["equilibrium_witnesses"][0])
        res0 = mod.validate_equilibrium_witness(eq0)
        _req(res0["hessian_diag_q"] == ["4", "-2", "-2"] and res0["morse_index"] == 2, f"bad n2 eq: {res0}")

        _expect_s21h_error("INVALID_WITNESS", mod.validate_equilibrium_witness, "not_dict")
        bad = copy.deepcopy(eq0); bad["name"] = "  "
        _expect_s21h_error("INVALID_WITNESS", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["charges"] = ["1"]
        _expect_s21h_error("INVALID_WITNESS", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["sites"] = [["1", "0", "0"]]; bad["charges"] = ["1"]; bad["radii"] = ["1"]
        _expect_s21h_error("INVALID_WITNESS", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["sites"][0] = ["1", "0"]
        _expect_s21h_error("INVALID_VEC3", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["sites"][1] = list(bad["sites"][0])
        _expect_s21h_error("DUPLICATE_SITE", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["charges"][0] = "0"
        _expect_s21h_error("NONPOSITIVE_CHARGE", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["radii"][0] = "-1"
        _expect_s21h_error("NONPOSITIVE_RADIUS", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["expected_morse_index"] = 3
        _expect_s21h_error("INT_OUT_OF_RANGE", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["radii"][0] = "2"
        _expect_s21h_error("RADIUS_SQ_MISMATCH", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["charges"][0] = "2"
        _expect_s21h_error("NONZERO_GRADIENT", mod.validate_equilibrium_witness, bad)
        bad = copy.deepcopy(eq0); bad["expected_morse_index"] = 1
        _expect_s21h_error("MORSE_MISMATCH", mod.validate_equilibrium_witness, bad)
        # Degenerate 6-charge octahedral equilibrium at origin: grad=0 and H=0 -> det(H)==0
        oct_deg = {
            "name": "oct_degenerate",
            "sites": [["1", "0", "0"], ["-1", "0", "0"], ["0", "1", "0"], ["0", "-1", "0"], ["0", "0", "1"], ["0", "0", "-1"]],
            "charges": ["1", "1", "1", "1", "1", "1"],
            "point": ["0", "0", "0"],
            "radii": ["1", "1", "1", "1", "1", "1"],
            "expected_morse_index": 2,
        }
        _expect_s21h_error("DEGENERATE_HESSIAN", mod.validate_equilibrium_witness, oct_deg)
        # Rotated n=2 equilibrium on (3/5, 4/5, 0) & (-3/5, -4/5, 0) has grad=0, det!=0, but off-diagonal H_xy != 0
        rot = {
            "name": "rot_n2",
            "sites": [["3/5", "4/5", "0"], ["-3/5", "-4/5", "0"]],
            "charges": ["1", "1"],
            "point": ["0", "0", "0"],
            "radii": ["1", "1"],
            "expected_morse_index": 2,
        }
        _expect_s21h_error("NONDIAGONAL_WITNESS", mod.validate_equilibrium_witness, rot)

        # Off-plane confinement witness (+z and -z valid, plus every refusal)
        off0 = copy.deepcopy(pack["off_plane_confinement_witness"])
        ro = mod.validate_off_plane_witness(off0)
        _req(ro["z_q"] == "4" and ro["vz_q"] == "-12/125", f"bad off_plane: {ro}")
        off_neg = copy.deepcopy(off0); off_neg["point"][2] = "-4"
        ro_neg = mod.validate_off_plane_witness(off_neg)
        _req(ro_neg["vz_q"] == "12/125", f"bad neg off_plane: {ro_neg}")

        _expect_s21h_error("INVALID_WITNESS", mod.validate_off_plane_witness, [])
        bad = copy.deepcopy(off0); bad["charges"] = ["1"]
        _expect_s21h_error("INVALID_WITNESS", mod.validate_off_plane_witness, bad)
        bad = copy.deepcopy(off0); bad["sites"][0][2] = "1"
        _expect_s21h_error("SITE_NOT_PLANAR", mod.validate_off_plane_witness, bad)
        bad = copy.deepcopy(off0); bad["charges"][0] = "0"
        _expect_s21h_error("NONPOSITIVE_CHARGE", mod.validate_off_plane_witness, bad)
        bad = copy.deepcopy(off0); bad["point"][2] = "0"
        _expect_s21h_error("POINT_ON_PLANE", mod.validate_off_plane_witness, bad)
        bad = copy.deepcopy(off0); bad["radii"][0] = "0"
        _expect_s21h_error("NONPOSITIVE_RADIUS", mod.validate_off_plane_witness, bad)
        bad = copy.deepcopy(off0); bad["radii"][0] = "6"
        _expect_s21h_error("RADIUS_SQ_MISMATCH", mod.validate_off_plane_witness, bad)

    def test_04_box_collections_thomson_s2q_and_sphere_bridges(self) -> None:
        """Positive + every refusal branch on box collections, Thomson S^2(Q), and S140/S119 bridges."""
        pack = _load_real_pack()
        box0 = copy.deepcopy(pack["box_collection_witnesses"][0])
        rb = mod.validate_box_collection_witness(box0)
        _req(rb["n_boxes"] == 11 and rb["exceeds_maxwell_bound"] and rb["pairwise_disjoint_pairs"] == 55, f"bad box: {rb}")

        _expect_s21h_error("INVALID_WITNESS", mod.validate_box_collection_witness, None)
        bad = copy.deepcopy(box0); bad["name"] = ""
        _expect_s21h_error("INVALID_WITNESS", mod.validate_box_collection_witness, bad)
        bad = copy.deepcopy(box0); bad["n_charges"] = 1
        _expect_s21h_error("INT_OUT_OF_RANGE", mod.validate_box_collection_witness, bad)
        bad = copy.deepcopy(box0); bad["grid_shift_bits"] = 4
        _expect_s21h_error("INT_OUT_OF_RANGE", mod.validate_box_collection_witness, bad)
        bad = copy.deepcopy(box0); bad["boxes"] = []
        _expect_s21h_error("INVALID_WITNESS", mod.validate_box_collection_witness, bad)
        bad = copy.deepcopy(box0); bad["sites"][1] = list(bad["sites"][0])
        _expect_s21h_error("DUPLICATE_SITE", mod.validate_box_collection_witness, bad)
        bad = copy.deepcopy(box0); bad["charges"][0] = "-1"
        _expect_s21h_error("NONPOSITIVE_CHARGE", mod.validate_box_collection_witness, bad)
        bad = copy.deepcopy(box0); bad["boxes"][0] = "not_dict"
        _expect_s21h_error("INVALID_BOX", mod.validate_box_collection_witness, bad)
        bad = copy.deepcopy(box0); bad["boxes"][0]["half_width"] = "0"
        _expect_s21h_error("NONPOSITIVE_HALF_WIDTH", mod.validate_box_collection_witness, bad)
        bad = copy.deepcopy(box0); bad["boxes"][0]["morse_index"] = 3
        _expect_s21h_error("INT_OUT_OF_RANGE", mod.validate_box_collection_witness, bad)
        # Touching boxes (ux == lx on shared boundary) must fail OVERLAPPING_BOXES!
        tiny_box = {
            "name": "touch_test",
            "n_charges": 2,
            "grid_shift_bits": 8,
            "sites": [["10", "0", "0"], ["-10", "0", "0"]],
            "charges": ["1", "1"],
            "boxes": [
                {"center": ["0", "0", "0"], "half_width": "1", "morse_index": 2},
                {"center": ["2", "0", "0"], "half_width": "1", "morse_index": 1},
            ],
        }
        _expect_s21h_error("OVERLAPPING_BOXES", mod.validate_box_collection_witness, tiny_box)
        # Site inside box must fail SITE_IN_BOX!
        site_in = copy.deepcopy(tiny_box)
        site_in["boxes"] = [{"center": ["10", "0", "0"], "half_width": "1", "morse_index": 2}]
        _expect_s21h_error("SITE_IN_BOX", mod.validate_box_collection_witness, site_in)
        # Poincare-Hopf mismatch
        ph_bad = copy.deepcopy(box0)
        ph_bad["boxes"][0]["morse_index"] = 1 if ph_bad["boxes"][0]["morse_index"] == 2 else 2
        _expect_s21h_error("POINCARE_HOPF_MISMATCH", mod.validate_box_collection_witness, ph_bad)

        # Thomson S^2(Q) pair witnesses & sqrt bracket refusals
        _expect_s21h_error("BRACKET_UNDERFLOW", mod._sqrt_bracket_q, Fraction(1, 10000), 4)
        th0 = copy.deepcopy(pack["thomson_pair_witnesses"][0])
        rt = mod.validate_thomson_pair_witness(th0)
        _req(rt["lower"]["e2_q"] == "83825/36864" and rt["higher"]["e2_q"] == "5/2", f"bad thomson: {rt}")

        _expect_s21h_error("INVALID_WITNESS", mod.validate_thomson_pair_witness, 123)
        bad = copy.deepcopy(th0); bad["name"] = ""
        _expect_s21h_error("INVALID_WITNESS", mod.validate_thomson_pair_witness, bad)
        bad = copy.deepcopy(th0); bad["n_charges"] = 1
        _expect_s21h_error("INT_OUT_OF_RANGE", mod.validate_thomson_pair_witness, bad)
        bad = copy.deepcopy(th0); bad["sqrt_bracket_bits"] = 2
        _expect_s21h_error("INT_OUT_OF_RANGE", mod.validate_thomson_pair_witness, bad)
        bad = copy.deepcopy(th0); bad["lower_energy_sites"] = bad["lower_energy_sites"][:-1]
        _expect_s21h_error("INVALID_WITNESS", mod.validate_thomson_pair_witness, bad)
        bad = copy.deepcopy(th0); bad["lower_energy_sites"][1] = list(bad["lower_energy_sites"][0])
        _expect_s21h_error("INVALID_THOMSON_SITES", mod.validate_thomson_pair_witness, bad)
        bad = copy.deepcopy(th0); bad["lower_energy_sites"][0] = ["2", "0", "0"]
        _expect_s21h_error("NOT_ON_UNIT_SPHERE", mod.validate_thomson_pair_witness, bad)
        # Swapping lower & higher or equal E2 fails THOMSON_E2_NOT_STRICT
        bad = copy.deepcopy(th0)
        bad["lower_energy_sites"], bad["higher_energy_sites"] = bad["higher_energy_sites"], bad["lower_energy_sites"]
        _expect_s21h_error("THOMSON_E2_NOT_STRICT", mod.validate_thomson_pair_witness, bad)
        bad = copy.deepcopy(th0)
        bad["higher_energy_sites"] = copy.deepcopy(bad["lower_energy_sites"])
        _expect_s21h_error("THOMSON_E2_NOT_STRICT", mod.validate_thomson_pair_witness, bad)
        # Coarse bracket (bits=4) or equal E1 boundary fails THOMSON_E1_NOT_STRICT
        bad = copy.deepcopy(th0)
        bad["sqrt_bracket_bits"] = 4
        _expect_s21h_error("THOMSON_E1_NOT_STRICT", mod.validate_thomson_pair_witness, bad)
        eq_lo = {"e2": Fraction(1), "e1_hi": Fraction(5), "e1_lo": Fraction(4)}
        eq_hi = {"e2": Fraction(2), "e1_hi": Fraction(6), "e1_lo": Fraction(5)}
        with mock.patch.object(mod, "_eval_thomson_s2_config", side_effect=[eq_lo, eq_hi]):
            _expect_s21h_error("THOMSON_E1_NOT_STRICT", mod.validate_thomson_pair_witness, th0)

        # Sphere bridges S140 + S119
        br0 = copy.deepcopy(pack["sphere_bridge_witnesses"])
        rbr = mod.validate_sphere_bridges(br0)
        _req(len(rbr["biruni_pairs"]) == 2 and len(rbr["holosphere_s3"]) == 2, "sphere bridges ok")
        _req(not rbr["holosphere_s3"][0]["equatorial_matches_biruni"] and rbr["holosphere_s3"][1]["equatorial_matches_biruni"], "eq flag")
        _expect_s21h_error("INVALID_WITNESS", mod.validate_sphere_bridges, "x")
        bad = copy.deepcopy(br0); bad["biruni_s140_stereographic_pairs"] = []
        _expect_s21h_error("INVALID_WITNESS", mod.validate_sphere_bridges, bad)
        bad = copy.deepcopy(br0); bad["holosphere_s119_cayley_s3_points"] = []
        _expect_s21h_error("INVALID_WITNESS", mod.validate_sphere_bridges, bad)
        bad = copy.deepcopy(br0); bad["biruni_s140_stereographic_pairs"][0] = "not_dict"
        _expect_s21h_error("INVALID_WITNESS", mod.validate_sphere_bridges, bad)
        bad = copy.deepcopy(br0); bad["holosphere_s119_cayley_s3_points"][0] = "not_dict"
        _expect_s21h_error("INVALID_WITNESS", mod.validate_sphere_bridges, bad)

        # validate_witness_pack refusals
        _expect_s21h_error("INVALID_PACK", mod.validate_witness_pack, [])
        bad_p = copy.deepcopy(pack); bad_p["schema"] = "wrong"
        _expect_s21h_error("SCHEMA_MISMATCH", mod.validate_witness_pack, bad_p)
        bad_p = copy.deepcopy(pack); bad_p["upstream_issue"] = "wrong"
        _expect_s21h_error("ISSUE_MISMATCH", mod.validate_witness_pack, bad_p)
        bad_p = copy.deepcopy(pack); bad_p["source_provenance"] = None
        _expect_s21h_error("INVALID_PACK", mod.validate_witness_pack, bad_p)
        bad_p = copy.deepcopy(pack); bad_p["equilibrium_witnesses"] = bad_p["equilibrium_witnesses"][:2]
        _expect_s21h_error("INVALID_PACK", mod.validate_witness_pack, bad_p)
        bad_p = copy.deepcopy(pack); bad_p["box_collection_witnesses"] = bad_p["box_collection_witnesses"][:1]
        _expect_s21h_error("INVALID_PACK", mod.validate_witness_pack, bad_p)
        bad_p = copy.deepcopy(pack); bad_p["thomson_pair_witnesses"] = bad_p["thomson_pair_witnesses"][:1]
        _expect_s21h_error("INVALID_PACK", mod.validate_witness_pack, bad_p)
        bad_p = copy.deepcopy(pack); bad_p["equilibrium_witnesses"][0]["name"] = "renamed"
        _expect_s21h_error("WITNESS_SET_MISMATCH", mod.validate_witness_pack, bad_p)
        bad_p = copy.deepcopy(pack); bad_p["box_collection_witnesses"][0]["name"] = "renamed"
        _expect_s21h_error("WITNESS_SET_MISMATCH", mod.validate_witness_pack, bad_p)
        bad_p = copy.deepcopy(pack); bad_p["thomson_pair_witnesses"][0]["name"] = "renamed"
        _expect_s21h_error("WITNESS_SET_MISMATCH", mod.validate_witness_pack, bad_p)

    def test_05_static_lean4_r13b_gate_and_comment_stripping(self) -> None:
        """Verify R13b static Lean 4 trust-escape scanner blocks every escape and ignores clean comments."""
        validated = mod.validate_witness_pack(_load_real_pack())
        clean_src = mod.compile_lean4_source(validated)
        # Nested block comment & line comment mentioning sorry must stay clean
        annotated = "/- outer /- sorry bv_decide -/ still comment -/\n-- native_decide\n" + clean_src
        mod.static_gate_lean4_source(annotated)

        _expect_s21h_error("LEAN4_BAD_CHARS", mod.static_gate_lean4_source, clean_src + "\r")
        _expect_s21h_error("LEAN4_BAD_CHARS", mod.static_gate_lean4_source, clean_src + "\x00")
        _expect_s21h_error("LEAN4_UNTERMINATED_COMMENT", mod.static_gate_lean4_source, "/- unclosed\n" + clean_src)

        escapes = [
            'def s := "hi"\n',
            "def «x» := 1\n",
            "theorem bad : False := by sorry\n",
            "theorem bad : False := by admit\n",
            "axiom bad : False\n",
            "theorem bad : True := by native_decide\n",
            "theorem bad : True := by bv_decide\n",
            "theorem bad : True := by bv_check\n",
            "import Std.Tactic.BVDecide\n",
            "opaque bad : Nat\n",
            "partial def bad : Nat := bad\n",
            "unsafe def bad : Nat := 0\n",
            "def bad := Classical.choice\n",
            "macro \"x\" : term => `(1)\n",
            "set_option debug.skipKernelTC true\n",
            "def bad := dbg_trace 1; 0\n",
            "def bad := panic! 0\n",
            "@[init] def bad := 0\n",
            "@[export foo] def bad := 0\n",
            "#eval 1\n",
            "#print Nat\n",
            "theorem bad : True := by decide +native\n",
            "theorem bad : True := by decide (config := { native := true })\n",
            "def bad := DecideConfig\n",
            "def bad := warn.sorry\n",
        ]
        for payload in escapes:
            _expect_s21h_error("LEAN4_TRUST_ESCAPE", mod.static_gate_lean4_source, clean_src + "\n" + payload)

        # Missing theorem or missing #print axioms fails closed
        no_thm = clean_src.replace("theorem t01_coulomb_single_hessian_trace_zero", "def renamed_t01", 1)
        _expect_s21h_error("LEAN4_MISSING_THEOREM", mod.static_gate_lean4_source, no_thm)
        no_ax = clean_src.replace("#print axioms PointChargesExactCert.t01_coulomb_single_hessian_trace_zero", "")
        _expect_s21h_error("LEAN4_MISSING_AXIOMS", mod.static_gate_lean4_source, no_ax)

    def test_06_live_lean_and_leanchecker_verification_mocked_and_refusals(self) -> None:
        """Cover 100% of resolve_lean_binaries and verify_lean4_live_and_fresh paths (works under env -i)."""
        with tempfile.TemporaryDirectory(prefix="s21h_mock_") as td:
            root = Path(td)
            prefix = root / "lean_prefix"
            bin_dir = prefix / "bin"
            bin_dir.mkdir(parents=True)
            fake_lean = bin_dir / "lean"
            fake_checker = bin_dir / "leanchecker"
            fake_lean.write_text("#!/bin/sh\nexit 0\n", encoding="ascii")
            fake_checker.write_text("#!/bin/sh\nexit 0\n", encoding="ascii")
            os.chmod(fake_lean, 0o755)
            os.chmod(fake_checker, 0o755)

            # 1. resolve_lean_binaries via ALETHEIA_LEAN_BIN, which, HOME/.elan, and error cases
            pr_ok = subprocess.CompletedProcess([], 0, stdout=str(prefix) + "\n", stderr="")
            with mock.patch.dict(os.environ, {"ALETHEIA_LEAN_BIN": str(fake_lean)}, clear=True):
                with mock.patch.object(subprocess, "run", return_value=pr_ok):
                    lb, cb, pf = mod.resolve_lean_binaries()
                    _req(lb == str(fake_lean) and cb == str(fake_checker) and pf == str(prefix), "ALETHEIA_LEAN_BIN ok")
                with mock.patch.object(subprocess, "run", side_effect=OSError("noexec")):
                    _expect_s21h_error("LEAN_EXEC_ERROR", mod.resolve_lean_binaries)
                with mock.patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 1, "", "err")):
                    _expect_s21h_error("LEAN_EXEC_ERROR", mod.resolve_lean_binaries)

            with mock.patch.dict(os.environ, {"ALETHEIA_LEAN_BIN": str(root / "missing")}, clear=True):
                _expect_s21h_error("LEAN_UNAVAILABLE", mod.resolve_lean_binaries)

            with mock.patch.dict(os.environ, {"HOME": str(root)}, clear=True):
                with mock.patch.object(mod.shutil, "which", return_value=None):
                    _expect_s21h_error("LEAN_UNAVAILABLE", mod.resolve_lean_binaries)
                    elan_lean = root / ".elan" / "bin" / "lean"
                    elan_lean.parent.mkdir(parents=True)
                    elan_lean.write_text("#!/bin/sh\n", encoding="ascii")
                    os.chmod(elan_lean, 0o755)
                    with mock.patch.object(subprocess, "run", return_value=pr_ok):
                        lb2, _, _ = mod.resolve_lean_binaries()
                        _req(lb2 == str(fake_lean), "HOME/.elan fallback ok")

            # Missing real_lean or missing leanchecker fails closed
            wrapper_lean = root / "shim_lean"
            wrapper_lean.write_text("#!/bin/sh\nexit 0\n", encoding="ascii")
            os.chmod(wrapper_lean, 0o755)
            os.unlink(fake_lean)
            with mock.patch.dict(os.environ, {"ALETHEIA_LEAN_BIN": str(wrapper_lean)}, clear=True):
                with mock.patch.object(subprocess, "run", return_value=pr_ok):
                    _expect_s21h_error("LEAN_UNAVAILABLE", mod.resolve_lean_binaries)
            fake_lean.write_text("#!/bin/sh\nexit 0\n", encoding="ascii")
            os.chmod(fake_lean, 0o755)
            os.unlink(fake_checker)
            with mock.patch.dict(os.environ, {"ALETHEIA_LEAN_BIN": str(fake_lean)}, clear=True):
                with mock.patch.object(subprocess, "run", return_value=pr_ok):
                    _expect_s21h_error("LEANCHECKER_UNAVAILABLE", mod.resolve_lean_binaries)
            fake_checker.write_text("#!/bin/sh\nexit 0\n", encoding="ascii")
            os.chmod(fake_checker, 0o755)

            # 2. verify_lean4_live_and_fresh success + every failure branch
            validated = mod.validate_witness_pack(_load_real_pack())
            lean_file = root / mod.LEAN_FILENAME
            lean_file.write_bytes(mod.compile_lean4_source(validated).encode("utf-8"))

            bad_utf = root / "bad_utf.lean"
            bad_utf.write_bytes(b"\xff\xfe")
            _expect_s21h_error("INVALID_UTF8", mod.verify_lean4_live_and_fresh, bad_utf)

            ver_ok = subprocess.CompletedProcess([], 0, stdout="Lean (version 4.36.0, x86_64-linux)\n", stderr="")
            comp_ok = subprocess.CompletedProcess([], 0, stdout=_clean_axiom_stdout(), stderr="")
            chk_ok = subprocess.CompletedProcess([], 0, stdout="", stderr="")

            with mock.patch.object(mod, "resolve_lean_binaries", return_value=(str(fake_lean), str(fake_checker), str(prefix))):
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, comp_ok, chk_ok]):
                    vr = mod.verify_lean4_live_and_fresh(lean_file)
                    _req(vr["theorems_verified"] == 22 and vr["leanchecker_fresh_ec"] == 0, f"bad live mock: {vr}")

                with mock.patch.object(subprocess, "run", side_effect=OSError("ver")):
                    _expect_s21h_error("LEAN_EXEC_ERROR", mod.verify_lean4_live_and_fresh, lean_file)
                with mock.patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "Lean 4.18.0", "")):
                    _expect_s21h_error("LEAN_VERSION_MISMATCH", mod.verify_lean4_live_and_fresh, lean_file)
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, OSError("comp")]):
                    _expect_s21h_error("LEAN_EXEC_ERROR", mod.verify_lean4_live_and_fresh, lean_file)
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, subprocess.CompletedProcess([], 1, "", "err")]):
                    _expect_s21h_error("LEAN_COMPILE_FAIL", mod.verify_lean4_live_and_fresh, lean_file)
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, subprocess.CompletedProcess([], 0, _clean_axiom_stdout(), "stderr!")]):
                    _expect_s21h_error("LEAN_STDERR_NONEMPTY", mod.verify_lean4_live_and_fresh, lean_file)
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, subprocess.CompletedProcess([], 0, "warning: unused\n", "")]):
                    _expect_s21h_error("LEAN_WARNING", mod.verify_lean4_live_and_fresh, lean_file)
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, subprocess.CompletedProcess([], 0, "unexpected line\n", "")]):
                    _expect_s21h_error("LEAN_UNEXPECTED_OUT", mod.verify_lean4_live_and_fresh, lean_file)

                # Duplicate theorem & forbidden axiom & missing theorem count
                dup_none = f"'{mod.EXPECTED_THEOREM_NAMES[14]}' does not depend on any axioms\n" * 2
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, subprocess.CompletedProcess([], 0, dup_none, "")]):
                    _expect_s21h_error("LEAN_DUP_THM", mod.verify_lean4_live_and_fresh, lean_file)
                dup_dep = f"'{mod.EXPECTED_THEOREM_NAMES[0]}' depends on axioms: [propext]\n" * 2
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, subprocess.CompletedProcess([], 0, dup_dep, "")]):
                    _expect_s21h_error("LEAN_DUP_THM", mod.verify_lean4_live_and_fresh, lean_file)
                bad_ax = f"'{mod.EXPECTED_THEOREM_NAMES[0]}' depends on axioms: [propext, Classical.choice]\n"
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, subprocess.CompletedProcess([], 0, bad_ax, "")]):
                    _expect_s21h_error("LEAN_FORBIDDEN_AXIOM", mod.verify_lean4_live_and_fresh, lean_file)
                short_out = f"'{mod.EXPECTED_THEOREM_NAMES[0]}' depends on axioms: [propext]\n"
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, subprocess.CompletedProcess([], 0, short_out, "")]):
                    _expect_s21h_error("LEAN_THM_SET_MISMATCH", mod.verify_lean4_live_and_fresh, lean_file)
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, comp_ok, OSError("chk")]):
                    _expect_s21h_error("LEANCHECKER_EXEC_ERROR", mod.verify_lean4_live_and_fresh, lean_file)
                with mock.patch.object(subprocess, "run", side_effect=[ver_ok, comp_ok, subprocess.CompletedProcess([], 1, "", "bad")]):
                    _expect_s21h_error("LEANCHECKER_FAIL", mod.verify_lean4_live_and_fresh, lean_file)

    def test_07_end_to_end_compile_check_tamper_battery_and_cli(self) -> None:
        """End-to-end compile, self-bound check, semantic-forgery tamper battery, and CLI modes."""
        with tempfile.TemporaryDirectory(prefix="s21h_e2e_") as td:
            root = Path(td)
            wp_bytes = (TRACK_DIR / mod.WITNESS_PACK_FILENAME).read_bytes()
            (root / mod.WITNESS_PACK_FILENAME).write_bytes(wp_bytes)

            comp = mod.compile_and_verify_track(root, live_lean=False)
            _req(comp["compiled"] and comp["theorems_compiled"] == 22 and comp["lean_live"] is None, f"bad compile: {comp}")
            cert_path = root / mod.DEFAULT_CERT_FILENAME
            _req((os.lstat(cert_path).st_mode & 0o777) == 0o600, "cert not 0600")

            chk = mod.check_track_certificate(cert_path, live_lean=False)
            _req(chk["valid"] and chk["theorems_verified"] == 22 and not chk["live_lean_checked"], f"bad check: {chk}")

            # 1. Tamper envelope keys, schema, track_id, payload_sha256, certificate_sha256
            orig_cert = json.loads(cert_path.read_text(encoding="ascii"))
            t_extra = copy.deepcopy(orig_cert); t_extra["extra"] = 1
            (root / "t_extra.json").write_bytes(mod.canonical_json_bytes(t_extra))
            _expect_s21h_error("ENVELOPE_KEYS", mod.check_track_certificate, root / "t_extra.json", track_dir=root, live_lean=False)

            t_sch = copy.deepcopy(orig_cert); t_sch["schema_version"] = "bad"
            (root / "t_sch.json").write_bytes(mod.canonical_json_bytes(t_sch))
            _expect_s21h_error("SCHEMA_MISMATCH", mod.check_track_certificate, root / "t_sch.json", track_dir=root, live_lean=False)

            t_trk = copy.deepcopy(orig_cert); t_trk["track_id"] = "bad"
            (root / "t_trk.json").write_bytes(mod.canonical_json_bytes(t_trk))
            _expect_s21h_error("TRACK_MISMATCH", mod.check_track_certificate, root / "t_trk.json", track_dir=root, live_lean=False)

            t_psha = copy.deepcopy(orig_cert); t_psha["payload_sha256"] = "0" * 64
            (root / "t_psha.json").write_bytes(mod.canonical_json_bytes(t_psha))
            _expect_s21h_error("PAYLOAD_SHA_MISMATCH", mod.check_track_certificate, root / "t_psha.json", track_dir=root, live_lean=False)

            t_csha = copy.deepcopy(orig_cert); t_csha["certificate_sha256"] = "0" * 64
            (root / "t_csha.json").write_bytes(mod.canonical_json_bytes(t_csha))
            _expect_s21h_error("CERT_SHA_MISMATCH", mod.check_track_certificate, root / "t_csha.json", track_dir=root, live_lean=False)

            # 2. Re-signed semantic forgery on payload -> caught by FULL_REPLAY_MISMATCH!
            t_forge = copy.deepcopy(orig_cert)
            t_forge["payload"]["novelty_class"] = "FORGED"
            t_forge["payload_sha256"] = mod.sha256_hex(mod.canonical_json_bytes(t_forge["payload"]))
            eb = {k: t_forge[k] for k in ("schema_version", "track_id", "payload_sha256", "payload")}
            t_forge["certificate_sha256"] = mod.sha256_hex(mod.canonical_json_bytes(eb))
            (root / "t_forge.json").write_bytes(mod.canonical_json_bytes(t_forge))
            _expect_s21h_error("FULL_REPLAY_MISMATCH", mod.check_track_certificate, root / "t_forge.json", track_dir=root, live_lean=False)

            # 3. Tamper Lean file, lakefile, toolchain -> caught by LEAN_DRIFT / LAKEFILE_DRIFT / TOOLCHAIN_DRIFT!
            lean_p = root / mod.LEAN_FILENAME
            lean_orig = lean_p.read_bytes()
            lean_p.write_bytes(lean_orig + b"\n-- drift\n")
            _expect_s21h_error("LEAN_DRIFT", mod.check_track_certificate, cert_path, live_lean=False)
            lean_p.write_bytes(lean_orig)

            lake_p = root / mod.LAKEFILE_FILENAME
            lake_orig = lake_p.read_bytes()
            lake_p.write_bytes(lake_orig + b"\n")
            _expect_s21h_error("LAKEFILE_DRIFT", mod.check_track_certificate, cert_path, live_lean=False)
            lake_p.write_bytes(lake_orig)

            tc_p = root / mod.TOOLCHAIN_FILENAME
            tc_orig = tc_p.read_bytes()
            tc_p.write_bytes(b"leanprover/lean4:v4.18.0\n")
            _expect_s21h_error("TOOLCHAIN_DRIFT", mod.check_track_certificate, cert_path, live_lean=False)
            tc_p.write_bytes(tc_orig)

            # 4. Real on-disk track directory CLI checks (--standalone, --check --offline, --json, error exit)
            rc_s, out_s, err_s = _run_cli(["--standalone"])
            _req(rc_s == 0 and err_s == "", f"--standalone failed: rc={rc_s} err={err_s}")
            cert_disk = (TRACK_DIR / mod.DEFAULT_CERT_FILENAME).read_bytes()
            _req(out_s.encode("ascii") == cert_disk, "--standalone output disagrees with on-disk certificate")
            # Standalone rejects drifted Lean file on disk
            orig_read = mod.read_regular_bytes
            def _drifted_read(p: Path, label: str) -> bytes:
                b = orig_read(p, label)
                return b + b"\n" if label == mod.LEAN_FILENAME else b
            with mock.patch.object(mod, "read_regular_bytes", side_effect=_drifted_read):
                rc_sd, _, err_sd = _run_cli(["--standalone"])
                _req(rc_sd == 2 and json.loads(err_sd)["code"] == "LEAN_DRIFT", f"standalone drift missed: {rc_sd} {err_sd}")

            rc_c1, out_c1, _ = _run_cli(["--check", "--offline"])
            _req(rc_c1 == 0 and out_c1.startswith("OK "), f"--check --offline failed: {rc_c1} {out_c1}")
            rc_c2, out_c2, _ = _run_cli(["--check", str(TRACK_DIR / mod.DEFAULT_CERT_FILENAME), "--offline", "--json"])
            _req(rc_c2 == 0 and json.loads(out_c2)["valid"] is True, f"--check --offline --json failed: {out_c2}")

            with mock.patch.object(mod, "compile_and_verify_track", return_value=comp):
                rc_m1, out_m1, _ = _run_cli(["--compile", "--offline"])
                _req(rc_m1 == 0 and out_m1.startswith("COMPILED "), f"--compile text failed: {out_m1}")
                rc_m2, out_m2, _ = _run_cli(["--compile", "--offline", "--json"])
                _req(rc_m2 == 0 and json.loads(out_m2)["compiled"] is True, f"--compile json failed: {out_m2}")

            rc_bad, _, err_bad = _run_cli(["--bogus-flag"])
            _req(rc_bad == 2 and json.loads(err_bad)["code"] == "UNKNOWN_FLAG", f"unknown flag failed: {rc_bad} {err_bad}")


if __name__ == "__main__":
    unittest.main()
