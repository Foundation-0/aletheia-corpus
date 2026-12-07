#!/usr/bin/env python3
"""Track S224 R1-R5 Test Suite & 100% Mutation-Kill Harness.

Zero bare `assert`s (`unittest.TestCase` only), zero floats, zero `unix_home_path`
leaks, LF-only, R4-clean under `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import verify_s224_exact as s224


def _copy_track_minimal(dst: Path) -> None:
    dst.joinpath("S224").mkdir(parents=True, exist_ok=True)
    for rel in (
        "PREREGISTRATION.md",
        "S224.lean",
        "S224/Poly.lean",
        "VerifyAxioms.lean",
        "axiom_audit.log",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
        "verify_s224_exact.py",
        "test_s224.py",
    ):
        src = TRACK_DIR.joinpath(rel)
        if src.is_file():
            shutil.copy2(src, dst.joinpath(rel))


def _make_fake_runner(
    axiom_text: str,
    ver_rc: int = 0,
    ver_out: str = "Lean (version 4.36.0, Release)\n",
    build_rc: int = 0,
    chk_rc: int = 0,
    ax_rc: int = 0,
):
    def _runner(cmd: list[str], cwd: Path, timeout: int = 180) -> tuple[int, str, str]:
        if cmd[:2] == ["lean", "--version"]:
            return ver_rc, ver_out, ""
        if cmd[:2] == ["lake", "build"]:
            return build_rc, "", "build failed" if build_rc != 0 else ""
        if "leanchecker" in cmd:
            return chk_rc, "", "checker failed" if chk_rc != 0 else ""
        if "VerifyAxioms.lean" in cmd:
            return ax_rc, axiom_text, "ax failed" if ax_rc != 0 else ""
        raise s224.VerifyError(f"Unexpected cmd: {cmd}")

    return _runner


class TestS224PrimitivesAndIO(unittest.TestCase):
    def test_int_pow_and_frac_pow(self) -> None:
        self.assertEqual(s224.int_pow(2, 0), 1)
        self.assertEqual(s224.int_pow(2, 10), 1024)
        self.assertEqual(s224.int_pow(3, 5), 243)
        self.assertEqual(s224.frac_pow(Fraction(3, 2), 3), Fraction(27, 8))
        with self.assertRaisesRegex(s224.VerifyError, "strict int"):
            s224.int_pow(True, 2)
        with self.assertRaisesRegex(s224.VerifyError, "strict int"):
            s224.int_pow(2, True)
        with self.assertRaisesRegex(s224.VerifyError, "nonneg exponent"):
            s224.int_pow(2, -1)
        with self.assertRaisesRegex(s224.VerifyError, "Fraction base"):
            s224.frac_pow(3, 2)

    def test_parse_bounded_int_edges(self) -> None:
        self.assertEqual(s224.parse_bounded_int(" 42 "), 42)
        self.assertEqual(s224.parse_bounded_int("-7"), -7)
        self.assertEqual(s224.parse_bounded_int("1234", max_digits=4), 1234)
        self.assertTrue(s224._strict_int_eq(1, 1))
        self.assertFalse(s224._strict_int_eq(True, 1))
        self.assertFalse(s224._strict_int_eq(2, 1))
        with self.assertRaisesRegex(s224.VerifyError, "must be str"):
            s224.parse_bounded_int(123)
        with self.assertRaisesRegex(s224.VerifyError, "Empty integer"):
            s224.parse_bounded_int("   ")
        with self.assertRaisesRegex(s224.VerifyError, "Non-digit"):
            s224.parse_bounded_int("+")
        with self.assertRaisesRegex(s224.VerifyError, "Non-digit"):
            s224.parse_bounded_int("12a")
        with self.assertRaisesRegex(s224.VerifyError, "Non-digit"):
            s224.parse_bounded_int("\u00b2")
        with self.assertRaisesRegex(s224.VerifyError, "Non-digit"):
            s224.parse_bounded_int("\u0663")
        with self.assertRaisesRegex(s224.VerifyError, "exceeds max_digits"):
            s224.parse_bounded_int("12345", max_digits=4)

    def test_read_utf8_no_crlf_and_atomic_write(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            good = root.joinpath("good.txt")
            s224.atomic_write_text(good, "hello\n")
            self.assertEqual(s224.read_utf8_no_crlf(good), "hello\n")
            with self.assertRaisesRegex(s224.VerifyError, "CR forbidden"):
                s224.atomic_write_text(good, "bad\r\n")
            bad_elf = root.joinpath("elf.bin")
            bad_elf.write_bytes(b"\x7fELF\x02\x01\x01\x00")
            with self.assertRaisesRegex(s224.VerifyError, "ELF binary forbidden"):
                s224.read_utf8_no_crlf(bad_elf)
            bad_cr = root.joinpath("cr.txt")
            bad_cr.write_bytes(b"a\rb\n")
            with self.assertRaisesRegex(s224.VerifyError, "CR byte forbidden"):
                s224.read_utf8_no_crlf(bad_cr)
            bad_utf = root.joinpath("bad.bin")
            bad_utf.write_bytes(b"\xff\xfe")
            with self.assertRaisesRegex(s224.VerifyError, "Invalid UTF-8"):
                s224.read_utf8_no_crlf(bad_utf)

    def test_json_strict_and_eq(self) -> None:
        parsed = s224.load_json_strict('{"a": 1, "b": [true, "x"]}')
        self.assertTrue(s224.strict_json_eq(parsed, {"a": 1, "b": [True, "x"]}))
        self.assertFalse(s224.strict_json_eq(True, 1))
        self.assertFalse(s224.strict_json_eq({"a": 1}, {"a": 1, "b": 2}))
        self.assertFalse(s224.strict_json_eq({"a": 1}, {"b": 1}))
        self.assertFalse(s224.strict_json_eq([1, 2], [1]))
        self.assertFalse(s224.strict_json_eq([1, 2], [1, 3]))
        with self.assertRaisesRegex(s224.VerifyError, "Duplicate JSON key"):
            s224.load_json_strict('{"k": 1, "k": 2}')
        with self.assertRaisesRegex(s224.VerifyError, "Forbidden JSON constant"):
            s224.load_json_strict('{"k": NaN}')
        with self.assertRaisesRegex(s224.VerifyError, "Forbidden JSON constant"):
            s224.load_json_strict('{"k": Infinity}')
        with self.assertRaisesRegex(s224.VerifyError, "Invalid JSON"):
            s224.load_json_strict("{broken")

    def test_zphi_type_and_sign_guards(self) -> None:
        self.assertEqual(s224.ZPhi(0, 0).sign(), 0)
        self.assertEqual(s224.ZPhi(1, 0).sign(), 1)
        self.assertEqual(s224.ZPhi(-1, 0).sign(), -1)
        self.assertEqual(s224.ZPhi(2, -1).sign(), 1)
        self.assertEqual(s224.ZPhi(1, -1).sign(), -1)
        self.assertEqual(s224.ZPhi(-1, 1).sign(), 1)
        self.assertEqual(s224.ZPhi(-2, 1).sign(), -1)
        self.assertFalse(s224.ZPhi(1, 0) == 1)
        with self.assertRaisesRegex(s224.VerifyError, "strict int"):
            s224.ZPhi(True, 0)
        with self.assertRaisesRegex(s224.VerifyError, "strict int"):
            s224.ZPhi(0, False)
        with self.assertRaisesRegex(s224.VerifyError, "Non-even"):
            s224.zphi_qmul_half((s224.Z1, s224.Z0, s224.Z0, s224.Z0), (s224.Z1, s224.Z0, s224.Z0, s224.Z0))
        self.assertEqual(s224.ZPhiSqrt2(s224.Z0, s224.Z0).sign(), 0)
        self.assertEqual(s224.ZPhiSqrt2(s224.Z1, s224.Z0).sign(), 1)
        self.assertEqual(s224.ZPhiSqrt2(-s224.Z1, s224.Z0).sign(), -1)
        self.assertEqual(s224.ZPhiSqrt2(s224.Z2, -s224.Z1).sign(), 1)
        self.assertEqual(s224.ZPhiSqrt2(s224.Z1, -s224.Z1).sign(), -1)
        self.assertEqual(s224.ZPhiSqrt2(-s224.Z1, s224.Z1).sign(), 1)
        self.assertEqual(s224.ZPhiSqrt2(-s224.Z2, s224.Z1).sign(), -1)
        self.assertEqual(-s224.ZPhiSqrt2(s224.Z1, s224.Z2), s224.ZPhiSqrt2(-s224.Z1, -s224.Z2))
        self.assertFalse(s224.ZPhiSqrt2(s224.Z1, s224.Z0) == 1)
        with self.assertRaisesRegex(s224.VerifyError, "must be ZPhi"):
            s224.ZPhiSqrt2(1, s224.Z0)
        with self.assertRaisesRegex(s224.VerifyError, "must be ZPhi"):
            s224.ZPhiSqrt2(s224.Z0, 1)


class TestS224Family1Exact600CellV720(unittest.TestCase):
    def setUp(self) -> None:
        self.v120 = s224.build_v120_x2()
        self.v0 = (s224.Z2, s224.Z0, s224.Z0, s224.Z0)
        self.v1 = (s224.ZPHI, s224.Z1, s224.ZPHI_INV, s224.Z0)
        self.v2 = (s224.ZPHI, s224.Z0, s224.Z1, s224.ZPHI_INV)
        self.v3 = (s224.ZPHI, s224.ZPHI_INV, s224.Z0, s224.Z1)
        self.cell = (self.v0, self.v1, self.v2, self.v3)
        self.w_star = (s224.ZPhi(1, 2), s224.Z1, s224.Z1, s224.Z1)
        self.gens = ((s224.Z0, s224.Z2, s224.Z0, s224.Z0), (s224.Z0, s224.Z0, s224.Z2, s224.Z0), (s224.Z1, s224.Z1, s224.Z1, s224.Z1), self.v1)
        self.v600 = s224.build_v600_from_v120(self.v120)

    def test_family1_pass(self) -> None:
        res = s224.verify_family1_600cell_v720()
        self.assertEqual(res["v120_count"], 120)
        self.assertEqual(res["v120_closure_pairs"], 14400)
        self.assertEqual(res["v120_tetrahedral_cells"], 600)
        self.assertEqual(res["v600_distinct_count"], 600)
        self.assertEqual(res["v720_union_count"], 720)
        self.assertEqual(res["v720_qstar_v120_hits"], 1)
        self.assertEqual(res["v720_qstar_v600_hits"], 5)
        self.assertEqual(res["w_star_max_dot_hits"], 4)
        self.assertTrue(res["v720_mc_136_obstruction_verified"])

    def test_family1_closure_and_cell_guards(self) -> None:
        with self.assertRaisesRegex(s224.VerifyError, "cardinality mismatch"):
            s224.verify_v120_closure_and_cells(self.v120[:119], self.gens)
        with self.assertRaisesRegex(s224.VerifyError, "duplicate vertices"):
            s224.verify_v120_closure_and_cells(self.v120[:119] + [self.v120[0]], self.gens)
        bad_norm = [(s224.ZPhi(3, 0), s224.Z0, s224.Z0, s224.Z0)] + self.v120[1:]
        with self.assertRaisesRegex(s224.VerifyError, "norm\\^2 != 4"):
            s224.verify_v120_closure_and_cells(bad_norm, self.gens)
        neg_v0 = (-self.v0[0], s224.Z0, s224.Z0, s224.Z0)
        odd_golden = (s224.ZPHI, s224.ZPHI_INV, s224.Z1, s224.Z0)
        missing_anti = [odd_golden if v == neg_v0 else v for v in self.v120]
        with self.assertRaisesRegex(s224.VerifyError, "missing antipodal"):
            s224.verify_v120_closure_and_cells(missing_anti, self.gens)
        neg_odd = (-odd_golden[0], -odd_golden[1], -odd_golden[2], -odd_golden[3])
        v0_alt = self.v120[2]
        neg_alt = (-v0_alt[0], -v0_alt[1], -v0_alt[2], -v0_alt[3])
        broken_closure = [odd_golden if v == v0_alt else (neg_odd if v == neg_alt else v) for v in self.v120]
        with self.assertRaisesRegex(s224.VerifyError, "2I quaternion closure"):
            s224.verify_v120_closure_and_cells(broken_closure, self.gens)
        with self.assertRaisesRegex(s224.VerifyError, "orbit size"):
            s224.verify_v120_closure_and_cells(self.v120, (self.gens[0], self.gens[1]))
        with self.assertRaisesRegex(s224.VerifyError, "exceeds packing bound"):
            s224.verify_v120_closure_and_cells(self.v120, self.gens, max_pack_dot=s224.Z1)
        with self.assertRaisesRegex(s224.VerifyError, "Nearest-neighbor degree"):
            s224.verify_v120_closure_and_cells(self.v120, self.gens, expected_nn=11)
        with self.assertRaisesRegex(s224.VerifyError, "cell sum norm\\^2"):
            s224.verify_v120_closure_and_cells(self.v120, self.gens, expected_cell_norm2=s224.ZPhi(16, 25))
        with self.assertRaisesRegex(s224.VerifyError, "Tetrahedral cell count"):
            s224.verify_v120_closure_and_cells(self.v120, self.gens, expected_cells=599)

    def test_family1_covering_and_v720_guards(self) -> None:
        with self.assertRaisesRegex(s224.VerifyError, "must have 4 vertices"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell[:3], self.w_star)
        bad_cell = (self.v0, self.v1, self.v2, (-self.v0[0], s224.Z0, s224.Z0, s224.Z0))
        with self.assertRaisesRegex(s224.VerifyError, "edge dot != 2\\*phi"):
            s224.verify_covering_and_v720_bounds(self.v120, bad_cell, self.w_star)
        with self.assertRaisesRegex(s224.VerifyError, "witness norm\\^2"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell, (s224.Z2, s224.Z1, s224.Z1, s224.Z1))
        huge_v = [(s224.ZPhi(10, 0), s224.Z0, s224.Z0, s224.Z0)] + self.v120[1:]
        with self.assertRaisesRegex(s224.VerifyError, "exceeds 2\\+4\\*phi"):
            s224.verify_covering_and_v720_bounds(huge_v, self.cell, self.w_star)
        no_v3 = [v for v in self.v120 if v != self.v3]
        with self.assertRaisesRegex(s224.VerifyError, "maximizing vertices"):
            s224.verify_covering_and_v720_bounds(no_v3, self.cell, self.w_star)
        other_w = (-self.w_star[0], self.w_star[1], self.w_star[2], self.w_star[3])
        with self.assertRaisesRegex(s224.VerifyError, "edge-midpoint"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell, other_w)
        with self.assertRaisesRegex(s224.VerifyError, "theta_cov\\) lower"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, cov_lo_num=8568)
        with self.assertRaisesRegex(s224.VerifyError, "theta_cov\\) upper"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, cov_hi_num=8567)
        with self.assertRaisesRegex(s224.VerifyError, "18 deg\\) lower"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, pack_lo_num=9046)
        with self.assertRaisesRegex(s224.VerifyError, "18 deg\\) upper"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, pack_hi_num=9045)
        # Exact tie and strict fail on verify_chord_ratio_strict_gt (kills > -> >= AND guard deletion)
        with self.assertRaisesRegex(s224.VerifyError, "Chord underestimate"):
            s224.verify_chord_ratio_strict_gt(0, 0, 1, 1)
        with self.assertRaisesRegex(s224.VerifyError, "Chord underestimate"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, chord_min_pct=124)
        with self.assertRaisesRegex(s224.VerifyError, "Cone test ray must be nonzero"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, cone_rays=((s224.Z0, s224.Z0, s224.Z0, s224.Z0),))
        with self.assertRaisesRegex(s224.VerifyError, "global cone covering"):
            s224.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, cone_cov_num=s224.ZPhi(3, 3))

    def test_family1_v600_and_v720_qstar_guards(self) -> None:
        z0s = s224.ZPhiSqrt2(s224.Z0, s224.Z0)
        z1s = s224.ZPhiSqrt2(s224.Z1, s224.Z0)
        z2s = s224.ZPhiSqrt2(s224.Z2, s224.Z0)
        res = s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1)
        self.assertEqual(res["v600_distinct_count"], 600)
        self.assertEqual(res["v720_union_count"], 720)
        self.assertEqual(res["v720_disjoint_pairs_checked"], 72000)
        self.assertEqual(res["v720_qstar_v120_hits"], 1)
        self.assertEqual(res["v720_qstar_v600_hits"], 5)
        with self.assertRaisesRegex(s224.VerifyError, "V600 count mismatch"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600[:599], self.v0, self.v1)
        with self.assertRaisesRegex(s224.VerifyError, "duplicate dual centers"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600[:599] + [self.v600[0]], self.v0, self.v1)
        with self.assertRaisesRegex(s224.VerifyError, "Cauchy-Schwarz disjointness"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, max_dual_dot=s224.ZPhi(4, 2))
        bad_u = [(s224.ZPhi(3, 0), s224.Z0, s224.Z0, s224.Z0)] + self.v600[1:]
        with self.assertRaisesRegex(s224.VerifyError, "dual center norm\\^2 != 8"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, bad_u, self.v0, self.v1)
        with self.assertRaisesRegex(s224.VerifyError, "V600-V120 dot exceeds"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, max_dual_dot=s224.ZPhi(2, 1))
        with self.assertRaisesRegex(s224.VerifyError, "V120 hit count != 4"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, max_dual_dot=s224.ZPhi(4, 1))
        with self.assertRaisesRegex(s224.VerifyError, "dot exceeds unit bound"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, q_star_override=(z2s, z0s, z0s, z0s))
        with self.assertRaisesRegex(s224.VerifyError, "hit counts != \\(1,5\\)"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, q_star_override=(z0s, z0s, z0s, z0s))
        with self.assertRaisesRegex(s224.VerifyError, "hit counts != \\(1,5\\)"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, q_star_override=(z1s, z0s, z0s, z0s))
        with self.assertRaisesRegex(s224.VerifyError, "algebraic bridge failed"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, expected_phi2_norm2=z0s)
        with self.assertRaisesRegex(s224.VerifyError, "Voronoi corner lower"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, v720_lo_num=9424)
        with self.assertRaisesRegex(s224.VerifyError, "Voronoi corner upper"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, v720_hi_num=9423)
        with self.assertRaisesRegex(s224.VerifyError, "Machin pi upper bound"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, pi_hi_rat=Fraction(314, 100))
        atan5_hi = (
            Fraction(1, 5)
            - Fraction(1, 3 * s224.int_pow(5, 3))
            + Fraction(1, 5 * s224.int_pow(5, 5))
            - Fraction(1, 7 * s224.int_pow(5, 7))
            + Fraction(1, 9 * s224.int_pow(5, 9))
        )
        pi_machin_exact = 4 * (4 * atan5_hi - (Fraction(1, 239) - Fraction(1, 3 * s224.int_pow(239, 3))))
        with self.assertRaisesRegex(s224.VerifyError, "Machin pi upper bound"):
            s224.verify_machin_taylor_cos2_136(pi_machin_exact, Fraction(9447, 10000))
        cos2_lo_exact = s224.verify_machin_taylor_cos2_136(Fraction(355, 113), Fraction(9447, 10000))
        with self.assertRaisesRegex(s224.VerifyError, "Machin\\+Taylor cos\\^2"):
            s224.verify_machin_taylor_cos2_136(Fraction(355, 113), cos2_lo_exact)
        with self.assertRaisesRegex(s224.VerifyError, "Machin\\+Taylor cos\\^2"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, angle136_num=9448)
        with self.assertRaisesRegex(s224.VerifyError, "strictly exceed cos\\^2\\(18"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, pack_hi_num=9423)
        with self.assertRaisesRegex(s224.VerifyError, "strictly below cos\\^2\\(13\\.6"):
            s224.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, angle136_num=9424)


class TestS224Family2HardwareLayout(unittest.TestCase):
    def test_family2_pass_and_guards(self) -> None:
        res = s224.verify_family2_hardware_layout()
        self.assertEqual(res["c4_table1_bytes"], 66)
        self.assertEqual(res["v720_packet_bytes"], 64)
        self.assertEqual(res["lut_pressure_cut_factor"], 30)
        # Exact power-of-2 boundary for codebook_size <= 2^idx_bits (kills <= -> <)
        res_exact = s224.verify_family2_hardware_layout(codebook_size=1024)
        self.assertEqual(res_exact["v720_packet_bytes"], 64)
        # uint16 packing bounds + unpack guard
        self.assertEqual(s224.verify_uint16_packing(0, 0), 0)
        self.assertEqual(s224.verify_uint16_packing(1023, 63), 65535)
        for bad_idx in (-1, 1024):
            with self.assertRaisesRegex(s224.VerifyError, "10-bit range"):
                s224.verify_uint16_packing(bad_idx, 0)
        for bad_rad in (-1, 64):
            with self.assertRaisesRegex(s224.VerifyError, "6-bit range"):
                s224.verify_uint16_packing(0, bad_rad)
        with self.assertRaisesRegex(s224.VerifyError, "unpack mismatch"):
            s224.verify_uint16_packing(5, 3, packed_override=999)
        with self.assertRaisesRegex(s224.VerifyError, "unpack mismatch"):
            s224.verify_uint16_packing(5, 3, packed_override=5 + 1024 * 4)
        with self.assertRaisesRegex(s224.VerifyError, "unpack mismatch"):
            s224.verify_uint16_packing(5, 3, packed_override=6 + 1024 * 3)
        with self.assertRaisesRegex(s224.VerifyError, "bit count mismatch"):
            s224.verify_family2_hardware_layout(c4_t1_bits=512)
        with self.assertRaisesRegex(s224.VerifyError, "must fail cache-line"):
            s224.verify_family2_hardware_layout(cache_line_bytes=66)
        with self.assertRaisesRegex(s224.VerifyError, "cache lines != 2"):
            s224.verify_family2_hardware_layout(cache_line_bytes=32)
        with self.assertRaisesRegex(s224.VerifyError, "Unexpected alignment"):
            s224.verify_family2_hardware_layout(cache_line_bytes=60)
        with self.assertRaisesRegex(s224.VerifyError, "packet bits != 512"):
            s224.verify_family2_hardware_layout(v720_rad_bits=5)
        with self.assertRaisesRegex(s224.VerifyError, "not cache-line aligned"):
            s224.verify_family2_hardware_layout(cache_line_bytes=61)
        with self.assertRaisesRegex(s224.VerifyError, "cannot address codebook"):
            s224.verify_family2_hardware_layout(codebook_size=1025)
        with self.assertRaisesRegex(s224.VerifyError, "8B GQA-8"):
            s224.verify_family2_hardware_layout(vram_8b_layers=31)
        with self.assertRaisesRegex(s224.VerifyError, "Qwen2\\.5-3B"):
            s224.verify_family2_hardware_layout(vram_3b_layers=35)
        with self.assertRaisesRegex(s224.VerifyError, "exceed zero-spill"):
            s224.verify_family2_hardware_layout(reg_cap=60)
        with self.assertRaisesRegex(s224.VerifyError, "transposed LUT regs != 2"):
            s224.verify_family2_hardware_layout(warp_lanes=64)
        with self.assertRaisesRegex(s224.VerifyError, "pressure cut != 30x"):
            s224.verify_family2_hardware_layout(antipodal_axes=58)


class TestS224Family3RoPEHopf(unittest.TestCase):
    def test_family3_pass_and_guards(self) -> None:
        res = s224.verify_family3_rope_hopf_kbias()
        self.assertEqual(res["rope_hopf_cases_checked"], 54)
        self.assertEqual(res["sign_swap_discrepancy_q"], "-96/65")
        cl, sl = Fraction(3, 5), Fraction(4, 5)
        cr, sr = Fraction(5, 13), Fraction(12, 13)
        q = (Fraction(3, 7), Fraction(-5, 7), Fraction(11, 13), Fraction(2, 13))
        b = (Fraction(100), Fraction(-200), Fraction(300), Fraction(-400))
        qx = (Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(1, 7))
        with self.assertRaisesRegex(s224.VerifyError, "must be unit norm"):
            s224.verify_rope_hopf_case(Fraction(1), Fraction(1), cr, sr, q, b, qx)
        with self.assertRaisesRegex(s224.VerifyError, "Two-sided quaternion RoPE"):
            s224.verify_family3_rope_hopf_kbias(right_sign=-1)
        # Injectable operator failures isolating every identity guard
        p_r_inv_tok = (cr, -sr, Fraction(0), Fraction(0))
        bad_qmul_inv = lambda p, r: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)) if r == p_r_inv_tok else s224.q4_mul_f(p, r)
        with self.assertRaisesRegex(s224.VerifyError, "pR\\^-1 angle-swap"):
            s224.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, qmul_fn=bad_qmul_inv)
        scaled_rope = lambda ca, sa, cb, sb, v: tuple(2 * x for x in s224.rope4_f(ca, sa, cb, sb, v))
        scaled_qmul = lambda p, r: tuple(2 * x for x in s224.q4_mul_f(p, r)) if r == (cr, sr, Fraction(0), Fraction(0)) or r == (cr, -sr, Fraction(0), Fraction(0)) else s224.q4_mul_f(p, r)
        with self.assertRaisesRegex(s224.VerifyError, "norm conservation"):
            s224.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, qmul_fn=scaled_qmul, rope_fn=scaled_rope)
        bad_hopf_left = lambda v: s224.hopf_f(v) if v == q else (Fraction(99), Fraction(0), Fraction(0))
        with self.assertRaisesRegex(s224.VerifyError, "left S\\^1-fiber"):
            s224.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, hopf_fn=bad_hopf_left)
        q_left = s224.q4_mul_f((cl, sl, Fraction(0), Fraction(0)), q)
        bad_hopf_right = lambda v: s224.hopf_f(v) if (v == q or v == q_left) else (Fraction(99), Fraction(0), Fraction(0))
        with self.assertRaisesRegex(s224.VerifyError, "2\\*beta base-azimuth"):
            s224.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, hopf_fn=bad_hopf_right)
        nonlin_rope = lambda ca, sa, cb, sb, v: s224.rope4_f(ca, sa, cb, sb, v) if v != tuple(q[i] + b[i] for i in range(4)) else (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        with self.assertRaisesRegex(s224.VerifyError, "bias independence"):
            s224.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, rope_fn=nonlin_rope)
        with self.assertRaisesRegex(s224.VerifyError, "adjoint invariance"):
            s224.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, adjoint_sign=1)
        ca, sa = cl * cr - sl * sr, sl * cr + cl * sr
        cb, sb = cl * cr + sl * sr, sl * cr - cl * sr
        z4 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        with self.assertRaisesRegex(s224.VerifyError, "witness vector must be nonzero"):
            s224.verify_kbias_quant_err_invariance(ca, sa, cb, sb, q, z4)
        with self.assertRaisesRegex(s224.VerifyError, "must shift RoPE"):
            s224.verify_kbias_quant_err_invariance(ca, sa, cb, sb, q, b, rope_fn=lambda a1, a2, a3, a4, v: z4)
        affine_rope = lambda a1, a2, a3, a4, v: (v[0] + Fraction(1, 3), v[1], v[2], v[3])
        with self.assertRaisesRegex(s224.VerifyError, "quantErr\\(RoPE"):
            s224.verify_kbias_quant_err_invariance(ca, sa, cb, sb, q, b, rope_fn=affine_rope)


class TestS224Family4AnnaEpiJEPAHeritage(unittest.TestCase):
    def test_family4_pass_and_guards(self) -> None:
        res = s224.verify_family4_anna_epijepa_heritage()
        self.assertEqual(res["anna_antipodal_dirichlet"], 0)
        self.assertEqual(res["epijepa_gram_checks"], 12)
        self.assertEqual(res["epijepa_4x4_gap_at_eta1"], 11)
        self.assertEqual(
            s224.det_exact_fraction([[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]]),
            Fraction(0),
        )
        self.assertEqual(
            s224.det_exact_fraction([[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]),
            Fraction(-1),
        )
        with self.assertRaisesRegex(s224.VerifyError, "common sphere"):
            s224.verify_anna_chordal(
                (Fraction(2), Fraction(0), Fraction(0), Fraction(0)),
                (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
            )
        with self.assertRaisesRegex(s224.VerifyError, "chordal Dirichlet"):
            s224.verify_anna_chordal(
                (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
                (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
                dot_fn=lambda a, b: Fraction(99),
            )
        with self.assertRaisesRegex(s224.VerifyError, "even n >= 4"):
            s224.verify_family4_anna_epijepa_heritage(antipodal_rows=[(1, 1, 1, 1), (-1, -1, -1, -1)])
        with self.assertRaisesRegex(s224.VerifyError, "non-empty rows"):
            s224.compute_offset_share_q([])
        with self.assertRaisesRegex(s224.VerifyError, "nonzero total energy"):
            s224.compute_offset_share_q([(0, 0, 0, 0)])
        with self.assertRaisesRegex(s224.VerifyError, "offset_share != 0"):
            s224.verify_family4_anna_epijepa_heritage(
                antipodal_rows=[(1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (-1, -1, -1, -1)]
            )
        with self.assertRaisesRegex(s224.VerifyError, "Shifted control offset_share"):
            s224.verify_family4_anna_epijepa_heritage(
                shifted_rows=[(1, 1, 1, 1), (1, 1, 1, 1), (-1, -1, -1, -1), (-1, -1, -1, -1)]
            )
        with self.assertRaisesRegex(s224.VerifyError, "variance != 1"):
            s224.verify_family4_anna_epijepa_heritage(
                antipodal_rows=[(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0)]
            )
        rows_bad_sphere = [
            (2, 2, 2, 2),
            (-1, -1, -1, -1),
            (-1, -1, -1, -1),
            (0, 0, 0, 0),
            (0, 0, 0, 0),
            (0, 0, 0, 0),
        ]
        with self.assertRaisesRegex(s224.VerifyError, "sphere norm\\^2 != 4"):
            s224.verify_family4_anna_epijepa_heritage(antipodal_rows=rows_bad_sphere)
        with self.assertRaisesRegex(s224.VerifyError, "nonzero 2x2 minor"):
            s224.verify_family4_anna_epijepa_heritage(
                antipodal_rows=[(1, 1, 1, 1), (1, -1, 1, -1), (-1, 1, -1, 1), (-1, -1, -1, -1)]
            )
        with self.assertRaisesRegex(s224.VerifyError, "Dirichlet energy != 0"):
            s224.verify_dirichlet_zero([(1, 1, 1, 1), (-1, -1, -1, -1)])
        with self.assertRaisesRegex(s224.VerifyError, "eta must be positive"):
            s224.verify_family4_anna_epijepa_heritage(etas=(Fraction(0),))
        with self.assertRaisesRegex(s224.VerifyError, "eta must be positive"):
            s224.verify_family4_anna_epijepa_heritage(etas=(Fraction(-1, 2),))
        # Exact tie on det_r1 == det_or (kills < -> <= AND guard deletion!)
        with self.assertRaisesRegex(s224.VerifyError, "EpiJEPA barrier failed"):
            s224.verify_family4_anna_epijepa_heritage(det_fn=lambda m: Fraction(5))
        girih_good = (s224.ZPhi(2, 0), s224.ZPhi(0, 1), s224.ZPhi(-1, 1), s224.ZPhi(1, -1), s224.ZPhi(0, -1), s224.ZPhi(-2, 0))
        with self.assertRaisesRegex(s224.VerifyError, "6 decagonal"):
            s224.verify_sop16_heritage(girih_good[:5])
        with self.assertRaisesRegex(s224.VerifyError, "Chebyshev closure"):
            s224.verify_sop16_heritage((s224.ZPhi(2, 0), s224.ZPhi(0, 1), s224.ZPhi(9, 9), s224.ZPhi(1, -1), s224.ZPhi(0, -1), s224.ZPhi(-2, 0)))
        with self.assertRaisesRegex(s224.VerifyError, "Al-Kashi 1/225"):
            s224.verify_sop16_heritage(girih_good, kashi_r=59)
        with self.assertRaisesRegex(s224.VerifyError, "Al-Kashi 1/625"):
            s224.verify_sop16_heritage(girih_good, kashi_alt_r=49)
        with self.assertRaisesRegex(s224.VerifyError, "Al-Tusi"):
            s224.verify_sop16_heritage(girih_good, tusi_sign=-1)


class TestS224LeanAuditHygieneAndArtifacts(unittest.TestCase):
    def test_lean_lexer_comments_strings_and_chars(self) -> None:
        src = (
            'def a\' := /- outer /- inner -/ still -/ "sorry \\"axiom\\"" -- sorry\n'
            'let c := \'a\'\n'
            'let d := \'\\n\'\n'
            'let e := \'\\x27\'\n'
            'let f := \'\\u0027\'\n'
            'let r1 := r#" " sorry "#\n'
            'let s1 := s!"hello { {1} } \\"world\\""\n'
            'def x := 1\n'
        )
        cleaned = s224.strip_lean_comments_and_strings(src)
        self.assertNotIn("sorry", cleaned)
        self.assertNotIn("axiom", cleaned)
        self.assertIn("def a'", cleaned)
        self.assertIn("def x := 1", cleaned)
        # Char quote bypass, raw-string close, and interpolation bypass expose `sorry`
        self.assertIn("sorry", s224.strip_lean_comments_and_strings('let q := \'"\' ++ sorry'))
        self.assertIn("sorry", s224.strip_lean_comments_and_strings('let q := r#" " "# ++ sorry'))
        self.assertIn("sorry", s224.strip_lean_comments_and_strings('def z := s!"{"}" ++ sorry}"'))
        for bad_tok in ("sorry", "decide", "dsimp", "macro", "elab", "syntax", "opaque", "grind", "@[simp]"):
            with self.assertRaisesRegex(s224.VerifyError, "Banned Lean token"):
                s224.check_lean_banned_tokens(f"def x := {bad_tok}\n", "bad.lean")
        with self.assertRaisesRegex(s224.VerifyError, "Unclosed Lean block"):
            s224.strip_lean_comments_and_strings("/- nested /- unclosed -/")
        with self.assertRaisesRegex(s224.VerifyError, "Unclosed Lean raw string"):
            s224.strip_lean_comments_and_strings('def x := r#" unclosed')
        with self.assertRaisesRegex(s224.VerifyError, "Unclosed Lean string literal"):
            s224.strip_lean_comments_and_strings('def x := "unclosed')
        with self.assertRaisesRegex(s224.VerifyError, "Unclosed Lean interpolated string"):
            s224.strip_lean_comments_and_strings('def x := s!"unclosed')
        with self.assertRaisesRegex(s224.VerifyError, "Unclosed Lean string interpolation"):
            s224.strip_lean_comments_and_strings('def x := s!"unclosed {1')

    def test_preregistration_parser_guards(self) -> None:
        orig_prereg = TRACK_DIR.joinpath("PREREGISTRATION.md").read_text(encoding="utf-8")
        stats = s224.parse_and_verify_preregistration(orig_prereg)
        self.assertEqual(stats["constants_count"], len(s224.EXPECTED_CONSTANTS))
        self.assertEqual(stats["kill_gates_count"], 4)
        self.assertEqual(stats["theorems_count"], 24)
        with self.assertRaisesRegex(s224.VerifyError, "Duplicate PREREGISTRATION constant"):
            s224.parse_and_verify_preregistration(orig_prereg + "\n| `v120AxisCount` | `8` | F1 | dup |\n")
        with self.assertRaisesRegex(s224.VerifyError, "constant table mismatch"):
            s224.parse_and_verify_preregistration(orig_prereg.replace("| `v120TotalCount` | `120` |", "| `v120TotalCount` | `121` |"))
        with self.assertRaisesRegex(s224.VerifyError, "missing kill gate"):
            s224.parse_and_verify_preregistration(orig_prereg.replace("`KG-2` (`family2_hardware_and_family3_rope_hopf_exact`)", "removed"))
        with self.assertRaisesRegex(s224.VerifyError, "theorem numbering gap"):
            s224.parse_and_verify_preregistration(orig_prereg.replace("2. `v120_cardinality_strata_and_unit_norm`", "9. `v120_cardinality_strata_and_unit_norm`"))
        with self.assertRaisesRegex(s224.VerifyError, "theorem inventory mismatch"):
            s224.parse_and_verify_preregistration(orig_prereg.replace("1. `zphi_ring_laws_and_golden_identity`", "1. `tampered_theorem`"))

    def test_axiom_log_parser_guards(self) -> None:
        good = "\n".join(f"'S224.{t}' does not depend on any axioms" for t in s224.EXPECTED_THEOREMS) + "\n"
        self.assertEqual(s224.parse_axiom_audit_log(good, "S224", s224.EXPECTED_THEOREMS), s224.EXPECTED_THEOREMS)
        with self.assertRaisesRegex(s224.VerifyError, "Axiom log line count"):
            s224.parse_axiom_audit_log("", "S224", s224.EXPECTED_THEOREMS)
        with self.assertRaisesRegex(s224.VerifyError, "Forbidden axiom"):
            s224.parse_axiom_audit_log(good.replace("does not depend on any axioms", "depends on axioms: [propext]", 1), "S224", s224.EXPECTED_THEOREMS)
        with self.assertRaisesRegex(s224.VerifyError, "Unexpected axiom audit line"):
            s224.parse_axiom_audit_log(good.replace("does not depend on any axioms", "weird line", 1), "S224", s224.EXPECTED_THEOREMS)
        with self.assertRaisesRegex(s224.VerifyError, "module mismatch"):
            s224.parse_axiom_audit_log(good.replace("'S224.", "'Other.", 1), "S224", s224.EXPECTED_THEOREMS)
        swapped = list(s224.EXPECTED_THEOREMS)
        swapped[0], swapped[1] = swapped[1], swapped[0]
        with self.assertRaisesRegex(s224.VerifyError, "order/set mismatch"):
            s224.parse_axiom_audit_log(good, "S224", swapped)

    def test_audit_lean_sources_guards(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_track_minimal(root)
            res = s224.audit_lean_sources(root)
            self.assertEqual(res["theorem_count"], 24)
            self.assertEqual(res["constants_bound"], len(s224.EXPECTED_CONSTANTS))

            orig_tc = root.joinpath("lean-toolchain").read_text(encoding="utf-8")
            root.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.18.0\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "lean-toolchain"):
                s224.audit_lean_sources(root)
            root.joinpath("lean-toolchain").write_text(orig_tc, encoding="utf-8")

            orig_mf = root.joinpath("lake-manifest.json").read_text(encoding="utf-8")
            root.joinpath("lake-manifest.json").write_text('{"packages": ["mathlib"]}\n', encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "packages must be"):
                s224.audit_lean_sources(root)
            root.joinpath("lake-manifest.json").write_text(orig_mf, encoding="utf-8")

            orig_lf = root.joinpath("lakefile.toml").read_text(encoding="utf-8")
            root.joinpath("lakefile.toml").write_text("name = [\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "Invalid lakefile\\.toml"):
                s224.audit_lean_sources(root)
            root.joinpath("lakefile.toml").write_text('moreLeanArgs = ["-DwarningAsError=false"]\n' + orig_lf, encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "forbidden keys"):
                s224.audit_lean_sources(root)
            root.joinpath("lakefile.toml").write_text(orig_lf + '\nmoreLeanArgs = ["-DwarningAsError=false"]\n', encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "only S224 lean_lib"):
                s224.audit_lean_sources(root)
            root.joinpath("lakefile.toml").write_text('name = "Other"\n[[lean_lib]]\nname = "Other"\n', encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "only S224 lean_lib"):
                s224.audit_lean_sources(root)
            root.joinpath("lakefile.toml").write_text(orig_lf, encoding="utf-8")

            # Inject `sorry` inside an existing proof body (preserves theorem count so ONLY banned-token check catches it!)
            orig_lean = root.joinpath("S224.lean").read_text(encoding="utf-8")
            root.joinpath("S224.lean").write_text(
                orig_lean.replace("exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hall_v, hbeq, hnd, hiff, hwords_eq⟩", "exact sorry", 1),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(s224.VerifyError, "Banned Lean token"):
                s224.audit_lean_sources(root)
            root.joinpath("S224.lean").write_text("import Mathlib\n" + orig_lean, encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "Forbidden Lean import"):
                s224.audit_lean_sources(root)
            root.joinpath("S224.lean").write_text(orig_lean + "\nimport S224.Poly\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "Mid-file Lean import"):
                s224.audit_lean_sources(root)
            root.joinpath("S224.lean").write_text(orig_lean + "\ndef zTmp : Nat := 1; import S224.Poly\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "Inline/mid-file Lean import"):
                s224.audit_lean_sources(root)
            root.joinpath("S224.lean").write_text(orig_lean + "\ndef v120TotalCount : Nat := 999\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "Duplicate Lean declaration"):
                s224.audit_lean_sources(root)
            root.joinpath("S224.lean").write_text(orig_lean.replace("def v120TotalCount : Nat := 120", "def v120TotalCount : Nat := 121"), encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "Lean constant v120TotalCount"):
                s224.audit_lean_sources(root)
            root.joinpath("S224.lean").write_text(orig_lean.replace("def v120TotalCount : Nat := 120", ""), encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "Missing Lean constant"):
                s224.audit_lean_sources(root)
            root.joinpath("S224.lean").write_text(orig_lean.replace("theorem zphi_ring_laws_and_golden_identity", "theorem renamed_thm"), encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "Theorem list mismatch"):
                s224.audit_lean_sources(root)
            root.joinpath("S224.lean").write_text(orig_lean, encoding="utf-8")

            orig_va = root.joinpath("VerifyAxioms.lean").read_text(encoding="utf-8")
            root.joinpath("VerifyAxioms.lean").write_text("import S224\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "VerifyAxioms\\.lean"):
                s224.audit_lean_sources(root)
            root.joinpath("VerifyAxioms.lean").write_text(orig_va, encoding="utf-8")

    def test_python_hygiene_guards(self) -> None:
        self.assertEqual(s224.audit_python_source_text("x = 1 + 2\n", "ok.py")["assert_nodes"], 0)
        home_raw = 'p = "' + chr(47) + 'ho' + 'me' + chr(47) + 'user"\n'
        users_raw = 'p = "' + chr(47) + 'Us' + 'ers' + chr(47) + 'alice"\n'
        home_fold = 'p = "' + chr(47) + 'ho" + "me' + chr(47) + 'user"\n'
        users_fold = 'p = "' + chr(47) + 'Us" + "ers' + chr(47) + 'alice"\n'
        bad_cases = (
            ("x = 1\r\n", "CR byte"),
            (home_raw, "unix_home_path"),
            (users_raw, "unix_home_path"),
            (home_fold, "Folded unix_home_path"),
            (users_fold, "Folded unix_home_path"),
            ("assert True\n", "Bare assert"),
            ("x = 1 / 2\n", "True division"),
            ("x = 2 ** 3\n", "Power"),
            ("x: int = 1\n", "AnnAssign"),
            ("if (x := 1): pass\n", "NamedExpr"),
            ("try:\n    pass\nexcept* ValueError:\n    pass\n", "Forbidden syntax TryStar"),
            ("match x:\n    case 1:\n        pass\n", "Forbidden syntax Match"),
            ("x = 1.5\n", "Float/complex"),
            ("x = 1j\n", "Float/complex"),
            ("import torch\n", "Banned import"),
            ("import operator\n", "Banned import"),
            ("import builtins\n", "Banned import"),
            ("from numpy import array\n", "Banned import"),
            ("from decimal import Decimal\n", "Banned import"),
            ("from . import foo\n", "Relative import"),
            ("from math import *\n", "Star import"),
            ("x = float(1)\n", "Banned call"),
            ("x = round(1)\n", "Banned call"),
            ("x = divmod(5, 2)\n", "Banned call"),
            ("x = __import__('math')\n", "Banned call"),
            ("x = obj.eval('1')\n", "Banned attr call"),
            ("x = (1).__truediv__(2)\n", "Banned attribute"),
            ("x = sys.modules\n", "Banned attribute"),
            ("from fractions import Fraction\nx = Fraction('0.5')\n", "String Fraction arg"),
            ("from fractions import Fraction as F\nx = F('0.5')\n", "String Fraction arg"),
            ("import fractions\nx = fractions.Fraction('0.' + '5')\n", "String Fraction arg"),
            ("def f():\n    pass\ndef f():\n    pass\n", "AST_DUP_DEF"),
            ("if True:\n    def g():\n        pass\n    def g():\n        pass\n", "AST_DUP_DEF"),
            ("try:\n    def h():\n        pass\n    def h():\n        pass\nexcept Exception:\n    pass\n", "AST_DUP_DEF"),
        )
        for snip, pat in bad_cases:
            with self.assertRaisesRegex(s224.VerifyError, pat):
                s224.audit_python_source_text(snip, "bad.py")
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_track_minimal(root)
            root.joinpath("PREREGISTRATION.md").write_text("leak " + chr(47) + "ho" + "me" + chr(47) + "x\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "unix_home_path"):
                s224.audit_track_hygiene(root)
            root.joinpath("PREREGISTRATION.md").write_text(TRACK_DIR.joinpath("PREREGISTRATION.md").read_text(encoding="utf-8"), encoding="utf-8")
            root.joinpath("lean-toolchain").write_text("leak " + chr(47) + "Us" + "ers" + chr(47) + "x\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "unix_home_path"):
                s224.audit_track_hygiene(root)

    def test_live_lean_runner_and_artifacts_with_fake_runner(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_track_minimal(root)
            ax_text = root.joinpath("axiom_audit.log").read_text(encoding="utf-8")
            ok_runner = _make_fake_runner(ax_text)

            with self.assertRaisesRegex(s224.VerifyError, "lean --version"):
                s224.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, ver_rc=1))
            with self.assertRaisesRegex(s224.VerifyError, "Unexpected Lean version"):
                s224.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, ver_out="Lean 4.18.0"))
            with self.assertRaisesRegex(s224.VerifyError, "lake build failed"):
                s224.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, build_rc=1))
            with self.assertRaisesRegex(s224.VerifyError, "leanchecker --fresh"):
                s224.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, chk_rc=1))
            with self.assertRaisesRegex(s224.VerifyError, "VerifyAxioms\\.lean failed"):
                s224.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, ax_rc=1))
            with self.assertRaisesRegex(s224.VerifyError, "differs from pinned"):
                s224.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text + "\n"))

            with self.assertRaisesRegex(s224.VerifyError, "Subprocess failed"):
                s224._default_run_cmd(["definitely_missing_binary_s224_xyz"], root, timeout=5)

            rc_w = s224.main(["--write"], track_dir=root, run_cmd_fn=ok_runner)
            self.assertEqual(rc_w, 0)
            rc_c = s224.main(["--check"], track_dir=root, run_cmd_fn=ok_runner)
            self.assertEqual(rc_c, 0)
            rc_z = s224.main([], track_dir=root, run_cmd_fn=ok_runner)
            self.assertEqual(rc_z, 0)
            with self.assertRaisesRegex(s224.VerifyError, "Usage:"):
                s224.main(["--unknown"], track_dir=root, run_cmd_fn=ok_runner)

            static_v = s224.verify_all(root, run_live_lean=False)
            self.assertFalse(static_v["payload"]["overall_pass"])
            self.assertIn("static_only_no_live_lean", s224.render_stage1_report(static_v))
            with self.assertRaisesRegex(s224.VerifyError, "non-PASS verdict"):
                s224.write_artifacts(root, run_live_lean=False)

            orig_v = root.joinpath("STAGE1_VERDICT.json").read_text(encoding="utf-8")
            root.joinpath("STAGE1_VERDICT.json").write_text('{"tampered": true}\n', encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "STAGE1_VERDICT\\.json differs"):
                s224.check_artifacts(root, run_live_lean=True, run_cmd_fn=ok_runner)
            root.joinpath("STAGE1_VERDICT.json").write_text(orig_v, encoding="utf-8")

            orig_r = root.joinpath("STAGE1_REPORT.md").read_text(encoding="utf-8")
            root.joinpath("STAGE1_REPORT.md").write_text("# tampered\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "STAGE1_REPORT\\.md differs"):
                s224.check_artifacts(root, run_live_lean=True, run_cmd_fn=ok_runner)
            root.joinpath("STAGE1_REPORT.md").write_text(orig_r, encoding="utf-8")

            s224.atomic_write_text(root.joinpath("STAGE1_VERDICT.json"), s224.dumps_json_canonical(static_v))
            s224.atomic_write_text(root.joinpath("STAGE1_REPORT.md"), s224.render_stage1_report(static_v))
            with self.assertRaisesRegex(s224.VerifyError, "Overall verdict is not PASS"):
                s224.check_artifacts(root, run_live_lean=False)
            s224.atomic_write_text(root.joinpath("STAGE1_VERDICT.json"), orig_v)
            s224.atomic_write_text(root.joinpath("STAGE1_REPORT.md"), orig_r)

            extra = root.joinpath("extra_unlisted.txt")
            extra.write_text("oops\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "Unlisted files"):
                s224.check_unlisted_files(root)
            extra.unlink()

            sym_file = root.joinpath("sym_extra.txt")
            sym_file.symlink_to(root.joinpath("PREREGISTRATION.md"))
            with self.assertRaisesRegex(s224.VerifyError, "Symlink file forbidden"):
                s224.check_unlisted_files(root)
            sym_file.unlink()

            sym_dir = root.joinpath("sym_dir")
            sym_dir.symlink_to(root.joinpath("S224"))
            with self.assertRaisesRegex(s224.VerifyError, "Symlink directory forbidden"):
                s224.check_unlisted_files(root)
            sym_dir.unlink()

            lake_dir = root.joinpath(".lake")
            lake_dir.mkdir()
            with self.assertRaisesRegex(s224.VerifyError, "Forbidden build/cache directory"):
                s224.check_unlisted_files(root)
            lake_dir.rmdir()

            orig_prereg = root.joinpath("PREREGISTRATION.md").read_text(encoding="utf-8")
            root.joinpath("PREREGISTRATION.md").write_text("# empty\n", encoding="utf-8")
            with self.assertRaisesRegex(s224.VerifyError, "constant table mismatch"):
                s224.verify_all(root, run_live_lean=False)
            root.joinpath("PREREGISTRATION.md").write_text(orig_prereg, encoding="utf-8")

    def test_r5_30_must_fail_controls(self) -> None:
        killed = s224.run_r5_controls()
        self.assertEqual(len(killed), 30)
        with self.assertRaisesRegex(s224.VerifyError, "unexpectedly PASSED"):
            s224.must_fail_control("should_fail_if_no_error", "anything", lambda: None)

        def _raise_other() -> None:
            raise s224.VerifyError("actual_bar")

        with self.assertRaisesRegex(s224.VerifyError, "raised wrong error"):
            s224.must_fail_control("wrong_msg", "expected_foo", _raise_other)


if __name__ == "__main__":
    failfast = "-f" in sys.argv[1:]
    test_classes = (
        TestS224PrimitivesAndIO,
        TestS224Family1Exact600CellV720,
        TestS224Family2HardwareLayout,
        TestS224Family3RoPEHopf,
        TestS224Family4AnnaEpiJEPAHeritage,
        TestS224LeanAuditHygieneAndArtifacts,
    )
    suite = unittest.TestSuite([unittest.defaultTestLoader.loadTestsFromTestCase(cls) for cls in test_classes])
    result = unittest.TextTestRunner(verbosity=1, failfast=failfast).run(suite)
    sys.exit(0 if result.wasSuccessful() else 1)
