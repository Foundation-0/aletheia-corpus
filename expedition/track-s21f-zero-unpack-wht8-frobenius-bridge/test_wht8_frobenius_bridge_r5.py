#!/usr/bin/env python3
"""
Track S21f (`AUDIT-121F`): R5 Adversarial, Mathematical, Cryptographic, Zone-B,
and Mutation-Killing Test Suite (`test_wht8_frobenius_bridge_r5.py`).

Pure stdlib, zero bare `assert`s (`-O`-safe), zero floats on trust paths,
4-mode `-I` parity verified.
"""
from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import hashlib
import io
import json
import os
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import wht8_frobenius_bridge_audit as audit  # noqa: E402
import wht8_frobenius_bridge_oracle as oracle  # noqa: E402


class _IntSub(int):
    pass


class _DictSub(dict):
    pass


class _StrSub(str):
    pass


class _EvilPath(type(Path())):
    pass


class TestTrackS21fWht8FrobeniusBridgeR5(unittest.TestCase):
    cert: dict[str, object]

    @classmethod
    def setUpClass(cls) -> None:
        cls.cert = oracle.generate_certificate()

    def test_01_theorems_isometry_eisenstein_and_exact_witnesses(self) -> None:
        p = self.cert["payload"]
        self.assertIsInstance(p, dict)
        t1 = p["theorem1_wht8_isometry"]
        self.assertEqual(
            t1,
            {
                "h8_symmetric": True,
                "h8_gram_equals_8_i8": True,
                "butterfly_24op_matches_h8_all_basis": True,
                "exact_norm_scale_factor": 8,
            },
        )
        # Verify apply_h8_butterfly norm identity ||H_8 z||^2 == 8 ||z||^2 on all 240 E_8 roots
        e8_t = oracle.build_e8_shell_tables(4)
        e8_4_t = oracle.build_e8_4_shell_tables(4)
        self.assertEqual(e8_t["shell_counts"], (1, 240, 2160, 6720, 17520))
        self.assertTrue(e8_t["eisenstein_e4_exact"])
        self.assertTrue(e8_4_t["e4_squared_equals_e8_exact"])
        for idx in range(1, 241):
            z = oracle.unrank_e8(idx, e8_t)
            self.assertEqual(oracle.rank_e8(z, e8_t), idx)
            rot = oracle.apply_h8_butterfly(z)
            self.assertEqual(sum(x * x for x in rot), 8 * sum(x * x for x in z))
            self.assertEqual(sum(x * x for x in z), 8)
        self.assertEqual(oracle.unrank_e8(0, e8_t), (0, 0, 0, 0, 0, 0, 0, 0))
        self.assertEqual(oracle.rank_e8((0, 0, 0, 0, 0, 0, 0, 0), e8_t), 0)

        # Invalid apply_h8_butterfly inputs
        for bad_v in (123, (1, 2), [True] + [0] * 7):
            with self.assertRaises(oracle.Wht8BridgeError):
                oracle.apply_h8_butterfly(bad_v)  # type: ignore[arg-type]

        # E_8^4 roundtrips across m=0, m=1, m=4 including zero blocks and boundary offsets
        z0 = (0, 0, 0, 0, 0, 0, 0, 0)
        z1 = (2, 2, 0, 0, 0, 0, 0, 0)
        z1h = (1, 1, 1, 1, 1, 1, 1, 1)
        z2 = (2, 2, 2, 2, 0, 0, 0, 0)
        for quad in ((z0, z0, z0, z0), (z0, z1, z0, z0), (z1, z1h, z0, z2), (z2, z0, z1, z1h)):
            k4 = oracle.rank_e8_4(quad, e8_t, e8_4_t)
            self.assertEqual(oracle.unrank_e8_4(k4, e8_t, e8_4_t), quad)
            m_got, _ = oracle.shell_from_index(k4, e8_4_t["cum_counts"])
            self.assertEqual(m_got, sum(sum(c * c for c in blk) // 8 for blk in quad))

        # Exact boundary m == max_shell passes validate_doubled_e8 (kills m > max_shell -> >=)
        _, _, m_exact = oracle.validate_doubled_e8((4, 4, 0, 0, 0, 0, 0, 0), 4)
        self.assertEqual(m_exact, 4)

        # Validation rejections for validate_doubled_e8, rank_e8_4, shell_from_index
        for bad_z, code in (
            (123, "INVALID_E8_VEC"),
            ((0, 0), "INVALID_E8_VEC"),
            ((1, 2, 0, 0, 0, 0, 0, 0), "INVALID_E8_COSET"),
            ((2, 0, 0, 0, 0, 0, 0, 0), "INVALID_E8_PARITY"),
            ((1, 1, 1, 1, 1, 1, 1, -1), "INVALID_E8_PARITY"),
            ((6, 2, 0, 0, 0, 0, 0, 0), "E8_SHELL_EXCEEDED"),
        ):
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_z:
                oracle.validate_doubled_e8(bad_z, 4)
            self.assertEqual(ctx_z.exception.code, code)

        for bad_q4, code in (
            (123, "INVALID_E8_4_BLOCK"),
            ((z0, z0, z0), "INVALID_E8_4_BLOCK"),
            ((z2, z2, z1, z0), "E8_4_SHELL_EXCEEDED"),
        ):
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_q4:
                oracle.rank_e8_4(bad_q4, e8_t, e8_4_t)  # type: ignore[arg-type]
            self.assertEqual(ctx_q4.exception.code, code)

        with self.assertRaises(oracle.Wht8BridgeError) as ctx_oob:
            oracle.shell_from_index(e8_t["total_points"], e8_t["cum_counts"])
        self.assertEqual(ctx_oob.exception.code, "SHELL_INDEX_OUT_OF_RANGE")

        # Certificate theorem payload exact numbers
        t2 = p["theorem2_eisenstein_shell_identities"]
        self.assertEqual(t2["e8_4_88bit_max_shell"], 48)
        self.assertEqual(t2["e8_4_88bit_bsearch_max_cmp"], 6)
        self.assertEqual(t2["e8_4_136bit_max_shell"], 391)
        self.assertEqual(t2["e8_4_136bit_bsearch_max_cmp"], 9)
        self.assertEqual(t2["op_count_per_32w_superblock"]["speedup_ratio_88bit"], "191/9")
        self.assertEqual(t2["op_count_per_32w_superblock"]["speedup_ratio_136bit"], "191/12")

        t34 = p["theorem3_4_zero_unpack_and_tier2_exact_parity"]
        self.assertTrue(t34["rank1_honest_exact_match"])
        self.assertTrue(t34["rank2_exact_match"])
        self.assertTrue(t34["e8_4_superblock_exact_match"])
        self.assertTrue(t34["e8_4_superblock_roundtrip_exact"])
        self.assertTrue(t34["rank2_tight_tier2"]["gram_diag_matches_tier1"])
        self.assertEqual(t34["rank1_honest_tier1"]["tier_used"], "TIER1_ZERO_UNPACK_EXACT_RANK1")
        self.assertEqual(t34["rank2_fast_accept_tier1"]["tier_used"], "TIER1_ZERO_UNPACK_FAST_ACCEPT")
        self.assertEqual(t34["rank2_tight_tier2"]["tier_used"], "TIER2_WHT8_BYPASSED_GRAM_BAREISS")
        self.assertEqual(t34["rank2_tight_tier2"]["wht8_butterflies_run"], 0)
        self.assertEqual(t34["e8_4_superblock_tier1"]["coordinates_unranked"], 0)

        t5 = p["theorem5_cross_org_attack_closures"]
        for key in (
            "wd40_05_radix_scale_exp2_relabel_32_to_48",
            "warp13_b_times_8_scale_forgery",
            "warp13_alpha_32_metadata_inflation",
            "shell_index_bump_m1_to_m3",
            "rank2_bareiss_1ulp_spectral_understatement",
        ):
            self.assertTrue(t5[key]["blocked"], key)

    def test_02_bareiss_psd_and_bitstream_stage2_edge_cases(self) -> None:
        # Bareiss exact PSD & indefinite edge cases (including pivoting, rank deficiency, zero-diag, prev_piv > 1)
        self.assertTrue(oracle.bareiss_is_psd([]))
        self.assertTrue(oracle.bareiss_is_psd([[0]]))
        self.assertTrue(oracle.bareiss_is_psd([[0, 0, 0], [0, 0, 0], [0, 0, 0]]))
        self.assertFalse(oracle.bareiss_is_psd([[-1]]))
        self.assertTrue(oracle.bareiss_is_psd([[0, 0], [0, 1]]))
        self.assertFalse(oracle.bareiss_is_psd([[0, 1], [1, 0]]))
        self.assertTrue(oracle.bareiss_is_psd([[1, 1, 1], [1, 1, 1], [1, 1, 2]]))
        self.assertFalse(oracle.bareiss_is_psd([[1, 1, 2], [1, 1, 1], [2, 1, 2]]))
        self.assertFalse(oracle.bareiss_is_psd([[1, 1, 2], [1, 1, 1], [2, 1, 4]]))
        self.assertTrue(oracle.bareiss_is_psd([[2, 1, 1], [1, 2, 1], [1, 1, 2]]))
        for bad_m, code in (
            ("not_mat", "INVALID_MATRIX"),
            ((), "INVALID_MATRIX"),
            ([[1, 2]], "INVALID_MATRIX"),
            (["bad"], "INVALID_MATRIX"),
            ([[1, 2], [3, 1]], "NON_SYMMETRIC_MATRIX"),
        ):
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_m:
                oracle.bareiss_is_psd(bad_m)  # type: ignore[arg-type]
            self.assertEqual(ctx_m.exception.code, code)

        # pack_e8had_adapter validation boundaries
        for bad_kw, code in (
            (dict(b_scales=[[1]], b_indices=[[0]], a_scales=[[1]], a_indices=[[0]], scale_exp2=0, max_shell=2, alpha_num=1, superblock_e8_4=1), "INVALID_FLAG"),
            (dict(b_scales=[], b_indices=[], a_scales=[], a_indices=[], scale_exp2=0, max_shell=2, alpha_num=1), "INVALID_RANK"),
            (dict(b_scales=[[1]], b_indices=(), a_scales=[[1]], a_indices=[[0]], scale_exp2=0, max_shell=2, alpha_num=1), "INVALID_PACK_INPUT"),
            (dict(b_scales=[[1]], b_indices=[[0]], a_scales=(), a_indices=[[0]], scale_exp2=0, max_shell=2, alpha_num=1), "INVALID_PACK_INPUT"),
            (dict(b_scales=[[1]], b_indices=[[0]], a_scales=[[1]], a_indices=(), scale_exp2=0, max_shell=2, alpha_num=1), "INVALID_PACK_INPUT"),
            (dict(b_scales=[[1]], b_indices=[[0], [0]], a_scales=[[1]], a_indices=[[0]], scale_exp2=0, max_shell=2, alpha_num=1), "RANK_MISMATCH"),
            (dict(b_scales=[[1]], b_indices=[[0]], a_scales=[[1], [1]], a_indices=[[0]], scale_exp2=0, max_shell=2, alpha_num=1), "RANK_MISMATCH"),
            (dict(b_scales=[[1]], b_indices=[[0]], a_scales=[[1]], a_indices=[[0], [0]], scale_exp2=0, max_shell=2, alpha_num=1), "RANK_MISMATCH"),
            (dict(b_scales=[(1,)], b_indices=[[0]], a_scales=[[1]], a_indices=[[0]], scale_exp2=0, max_shell=2, alpha_num=1), "INVALID_ROW"),
            (dict(b_scales=[[1]], b_indices=[(0,)], a_scales=[[1]], a_indices=[[0]], scale_exp2=0, max_shell=2, alpha_num=1), "INVALID_ROW"),
            (dict(b_scales=[[1], [1, 1]], b_indices=[[0], [0, 0]], a_scales=[[1], [1]], a_indices=[[0], [0]], scale_exp2=0, max_shell=2, alpha_num=1), "BLOCK_COUNT_MISMATCH"),
            (dict(b_scales=[[1]], b_indices=[[0, 0]], a_scales=[[1]], a_indices=[[0]], scale_exp2=0, max_shell=2, alpha_num=1), "BLOCK_COUNT_MISMATCH"),
        ):
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_pk:
                oracle.pack_e8had_adapter(**bad_kw)  # type: ignore[arg-type]
            self.assertEqual(ctx_pk.exception.code, code)

        # parse_e8had_bitstream fail-closed header/length/alpha/flag checks
        with self.assertRaises(oracle.Wht8BridgeError) as c_bt:
            oracle.parse_e8had_bitstream("bytes")  # type: ignore[arg-type]
        self.assertEqual(c_bt.exception.code, "INVALID_BITSTREAM_TYPE")
        with self.assertRaises(oracle.Wht8BridgeError) as c_tr:
            oracle.parse_e8had_bitstream(b"SQE8")
        self.assertEqual(c_tr.exception.code, "TRUNCATED_HEADER")
        with self.assertRaises(oracle.Wht8BridgeError) as c_big:
            oracle.parse_e8had_bitstream(b"\x00" * (oracle.MAX_BITSTREAM_BYTES + 1))
        self.assertEqual(c_big.exception.code, "BITSTREAM_TOO_LARGE")
        with self.assertRaises(oracle.Wht8BridgeError) as c_exact_lim:
            oracle.parse_e8had_bitstream(b"BADMAGIC" + b"\x00" * (oracle.MAX_BITSTREAM_BYTES - 8))
        self.assertEqual(c_exact_lim.exception.code, "INVALID_MAGIC")

        def _hdr(magic=oracle.BITSTREAM_MAGIC, ver=1, flags=0, rank=1, do=1, di=1, qs=0, ms=2, ib=2, sb=1, an=1, ad=1, extra=b""):
            return struct.pack(oracle._HEADER_FMT, magic, ver, flags, rank, do, di, qs, ms, ib, sb, an, ad) + extra

        for raw_bad, code in (
            (_hdr(magic=b"BADMAGIC"), "INVALID_MAGIC"),
            (_hdr(ver=2), "INVALID_VERSION"),
            (_hdr(flags=2), "INVALID_FLAGS"),
            (_hdr(rank=0), "INVALID_RANK"),
            (_hdr(rank=oracle.MAX_RANK + 1), "INVALID_RANK"),
            (_hdr(do=0), "INVALID_BLOCK_COUNT"),
            (_hdr(do=oracle.MAX_BLOCKS_PER_VEC + 1), "INVALID_BLOCK_COUNT"),
            (_hdr(di=0), "INVALID_BLOCK_COUNT"),
            (_hdr(di=oracle.MAX_BLOCKS_PER_VEC + 1), "INVALID_BLOCK_COUNT"),
            (_hdr(qs=oracle.MAX_SCALE_EXP2 + 1), "INVALID_SCALE_EXP2"),
            (_hdr(ms=0), "INVALID_MAX_SHELL"),
            (_hdr(ms=oracle.MAX_CERT_SHELL + 1), "INVALID_MAX_SHELL"),
            (_hdr(ib=0), "INVALID_RECORD_WIDTH"),
            (_hdr(ib=17), "INVALID_RECORD_WIDTH"),
            (_hdr(sb=0), "INVALID_RECORD_WIDTH"),
            (_hdr(sb=9), "INVALID_RECORD_WIDTH"),
            (_hdr(an=1, ad=0), "NON_UNIT_ALPHA_SCALE"),
            (_hdr(an=2, ad=1), "NON_UNIT_ALPHA_SCALE"),
            (_hdr(extra=b"\x00" * 5), "BITSTREAM_LENGTH_MISMATCH"),
            (_hdr(extra=b"\x00" * 7), "BITSTREAM_LENGTH_MISMATCH"),
        ):
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_h:
                oracle.parse_e8had_bitstream(raw_bad)
            self.assertEqual(ctx_h.exception.code, code)

        # Boundary checks: exact MAX_RANK, MAX_BLOCKS_PER_VEC, MAX_SCALE_EXP2, MAX_CERT_SHELL, ib=16, sb=8, exact size
        valid_edge = _hdr(rank=oracle.MAX_RANK, do=1, di=1, qs=oracle.MAX_SCALE_EXP2, ms=oracle.MAX_CERT_SHELL, ib=16, sb=8, an=oracle.MAX_RANK, ad=1, extra=b"\x00" * (oracle.MAX_RANK * 2 * 24))
        self.assertEqual(oracle.parse_e8had_bitstream(valid_edge)["rank"], oracle.MAX_RANK)
        valid_edge2 = _hdr(rank=1, do=oracle.MAX_BLOCKS_PER_VEC, di=oracle.MAX_BLOCKS_PER_VEC, qs=0, ms=1, ib=1, sb=1, an=1, ad=1, extra=b"\x00" * (2 * oracle.MAX_BLOCKS_PER_VEC * 2))
        self.assertEqual(oracle.parse_e8had_bitstream(valid_edge2)["d_out_blocks"], oracle.MAX_BLOCKS_PER_VEC)

        # Stage-2 verifier branches (cert validation, Tier 1 exact rank-1 spectral fail, Tier 2 frob fail, E_8^4 Tier 2)
        e8_t = oracle.build_e8_shell_tables(4)
        e8_4_t = oracle.build_e8_4_shell_tables(4)
        z1 = (2, 2, 0, 0, 0, 0, 0, 0)
        z0 = (0, 0, 0, 0, 0, 0, 0, 0)
        k1 = oracle.rank_e8(z1, e8_t)
        raw_r1 = oracle.pack_e8had_adapter(
            b_scales=[[1]], b_indices=[[k1]], a_scales=[[1]], a_indices=[[k1]],
            scale_exp2=0, max_shell=4, alpha_num=1,
        )
        # ||B||^2=2, ||A||^2=2 -> ||BA||_F^2 = 4, sigma_max^2 = 4
        sha_r1 = hashlib.sha256(raw_r1).hexdigest()
        base_cert = {
            "adapter_sha256": sha_r1,
            "radix_scale_exp2": 0,
            "frobenius_sq_scaled": 4,
            "spectral_norm_sq_scaled": 4,
            "max_frobenius_sq_scaled": 4,
            "max_spectral_norm_sq_scaled": 4,
        }
        self.assertTrue(oracle.verify_packed_e8had_stage2(raw_r1, base_cert)["admitted"])
        # Force Tier 2 on E_8^4 super-block AND rank-1!
        k4 = oracle.rank_e8_4((z1, z0, z0, z0), e8_t, e8_4_t)
        raw_sb = oracle.pack_e8had_adapter(
            b_scales=[[1]], b_indices=[[k4]], a_scales=[[1]], a_indices=[[k4]],
            scale_exp2=0, max_shell=4, alpha_num=1, superblock_e8_4=True,
        )
        cert_sb = dict(base_cert, adapter_sha256=hashlib.sha256(raw_sb).hexdigest())
        res_sb_t2 = oracle.verify_packed_e8had_stage2(raw_sb, cert_sb, force_exact_tier2=True)
        self.assertEqual(res_sb_t2["tier_used"], "TIER2_WHT8_BYPASSED_GRAM_BAREISS")
        self.assertEqual(res_sb_t2["coordinates_unranked"], 64)
        self.assertTrue(res_sb_t2["gram_diag_matches_tier1"])

        # Rank-1 spectral fail (frob=4 ok, spec=3 < 4)
        with self.assertRaises(oracle.Wht8BridgeError) as c_sp1:
            oracle.verify_packed_e8had_stage2(raw_r1, dict(base_cert, spectral_norm_sq_scaled=3))
        self.assertEqual(c_sp1.exception.code, "SPECTRAL_EXCEEDS_CERTIFIED")
        # Tier-2 frob fail
        with self.assertRaises(oracle.Wht8BridgeError) as c_f2:
            oracle.verify_packed_e8had_stage2(raw_r1, dict(base_cert, frobenius_sq_scaled=3, spectral_norm_sq_scaled=3), force_exact_tier2=True)
        self.assertEqual(c_f2.exception.code, "FROBENIUS_EXCEEDS_CERTIFIED")

        # Rank-2 cs_rank < cs_prod path (kills cs_prod <= cs_rank mutant!)
        # B diags = [2, 0], A diags = [0, 2] -> cs_prod = 4, cs_rank = 2*(0+0) = 0 -> zero_unpack_ub = 0!
        raw_disj = oracle.pack_e8had_adapter(
            b_scales=[[1], [0]], b_indices=[[k1], [0]], a_scales=[[0], [1]], a_indices=[[0], [k1]],
            scale_exp2=0, max_shell=4, alpha_num=2,
        )
        cert_disj = {
            "adapter_sha256": hashlib.sha256(raw_disj).hexdigest(),
            "radix_scale_exp2": 0,
            "frobenius_sq_scaled": 0,
            "spectral_norm_sq_scaled": 0,
            "max_frobenius_sq_scaled": 0,
            "max_spectral_norm_sq_scaled": 0,
        }
        res_disj = oracle.verify_packed_e8had_stage2(raw_disj, cert_disj)
        self.assertEqual(res_disj["tier_used"], "TIER1_ZERO_UNPACK_FAST_ACCEPT")
        self.assertEqual(res_disj["zero_unpack_ub_q"], "0")
        # Rank-2 fast-accept rejected when only frob passes but spec fails (kills BoolOp and->or on fast-accept!)
        raw_r2_eq = oracle.pack_e8had_adapter(
            b_scales=[[1], [1]], b_indices=[[k1], [k1]], a_scales=[[1], [1]], a_indices=[[k1], [k1]],
            scale_exp2=0, max_shell=4, alpha_num=2,
        )
        # B=[[v, v]], A=[[v],[v]]^T -> BA = 2 v v^T -> ||BA||_F^2 = 16, sigma_max^2 = 16, ub = 16
        cert_r2_spec_tight = {
            "adapter_sha256": hashlib.sha256(raw_r2_eq).hexdigest(),
            "radix_scale_exp2": 0,
            "frobenius_sq_scaled": 16,
            "spectral_norm_sq_scaled": 15,
            "max_frobenius_sq_scaled": 20,
            "max_spectral_norm_sq_scaled": 20,
        }
        with self.assertRaises(oracle.Wht8BridgeError) as c_r2s:
            oracle.verify_packed_e8had_stage2(raw_r2_eq, cert_r2_spec_tight)
        self.assertEqual(c_r2s.exception.code, "SPECTRAL_EXCEEDS_CERTIFIED")

        # Stage-2 cert bad inputs
        with self.assertRaises(oracle.Wht8BridgeError) as c_fb:
            oracle.verify_packed_e8had_stage2(raw_r1, base_cert, force_exact_tier2=1)  # type: ignore[arg-type]
        self.assertEqual(c_fb.exception.code, "INVALID_BOOL_TYPE")
        for bad_c, code in (
            ([], "INVALID_STAGE2_CERT"),
            ({}, "INVALID_STAGE2_KEYS"),
            (dict(base_cert, spectral_norm_sq_scaled=5, max_spectral_norm_sq_scaled=5), "SPECTRAL_EXCEEDS_FROBENIUS"),
            (dict(base_cert, frobenius_sq_scaled=5, max_frobenius_sq_scaled=4), "FROBENIUS_EXCEEDS_POLICY"),
            (dict(base_cert, spectral_norm_sq_scaled=4, max_spectral_norm_sq_scaled=3), "SPECTRAL_EXCEEDS_POLICY"),
        ):
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_sc:
                oracle.verify_packed_e8had_stage2(raw_r1, bad_c)  # type: ignore[arg-type]
            self.assertEqual(ctx_sc.exception.code, code)

    def test_03_zone_b_strict_io_and_helpers(self) -> None:
        max_2048 = (1 << oracle.MAX_INT_BITS) - 1
        over_2048 = 1 << oracle.MAX_INT_BITS
        self.assertEqual(oracle.require_int(max_2048, "m"), max_2048)
        self.assertEqual(oracle.require_int(5, "b", lo=5, hi=5), 5)
        for bad_call in (
            lambda: oracle.require_int(True, "b"),
            lambda: oracle.require_int(_IntSub(1), "s"),
            lambda: oracle.require_int(over_2048, "o"),
            lambda: oracle.require_int(10**5000, "h"),
            lambda: oracle.require_int(4, "lo", lo=5),
            lambda: oracle.require_int(6, "hi", hi=5),
            lambda: oracle.require_int(5, "b_lo", lo=True),
            lambda: oracle.require_int(5, "s_lo", lo=_IntSub(0)),
            lambda: oracle.require_int(5, "b_hi", hi=True),
            lambda: oracle.require_int(5, "s_hi", hi=_IntSub(10)),
            lambda: oracle.require_int(1, "huge_lo", lo=10**5000),
            lambda: oracle.require_int(1, "huge_hi", hi=-(10**5000)),
        ):
            with self.assertRaises(oracle.Wht8BridgeError):
                bad_call()

        good_hex = "0123456789abcdef" * 4
        other_hex = "fedcba9876543210" * 4
        self.assertTrue(oracle.constant_time_hex64_equal(good_hex, good_hex))
        self.assertFalse(oracle.constant_time_hex64_equal(good_hex, other_hex))
        for bad_hex in (123, "a" * 63, "a" * 65, "A" * 64, "\u00e9" * 64, chr(0xD800) * 64):
            with self.assertRaises(oracle.Wht8BridgeError):
                oracle.constant_time_hex64_equal(bad_hex, good_hex)

        self.assertEqual(oracle.fmt_q(Fraction(3, 1)), "3")
        self.assertEqual(oracle.fmt_q(Fraction(1, 6)), "1/6")
        self.assertEqual(oracle.fmt_q(Fraction(max_2048, max_2048 - 1)), f"{max_2048}/{max_2048 - 1}")
        for bad_q in (
            lambda: oracle.fmt_q(1),  # type: ignore[arg-type]
            lambda: oracle.fmt_q(Fraction(over_2048, 1)),
            lambda: oracle.fmt_q(Fraction(1, over_2048)),
            lambda: oracle.fmt_q(Fraction(10**5000, 1)),
        ):
            with self.assertRaises(oracle.Wht8BridgeError):
                bad_q()

        d64: object = 0
        for _ in range(64):
            d64 = [d64]
        oracle.validate_json_value(d64, max_depth=64)
        oracle.validate_json_value({"a": True, "b": None, "c": max_2048, "d": -max_2048, "s": "ok"})
        d65 = [d64]
        deep1500: object = 0
        for _ in range(1500):
            deep1500 = [deep1500]
        for bad_val in (
            d65,
            deep1500,
            {1: "a"},
            {chr(0xD800): "a"},
            {"s": chr(0xD800)},
            {"n": over_2048},
            {"n": 10**5000},
            {"n": _IntSub(1)},
            {"o": object()},
            _DictSub(a=1),
        ):
            with self.assertRaises(oracle.Wht8BridgeError):
                oracle.validate_json_value(bad_val)
        with self.assertRaises(oracle.Wht8BridgeError) as ctx_flt:
            oracle.validate_json_value({"x": 1.5})
        self.assertEqual(ctx_flt.exception.code, "FLOAT_FORBIDDEN")

        self.assertEqual(oracle._parse_capped_int_token("-42"), -42)
        self.assertEqual(oracle._parse_capped_int_token(str(max_2048)), max_2048)
        with self.assertRaises(oracle.Wht8BridgeError) as ctx_d620:
            oracle._parse_capped_int_token("1" + ("0" * (oracle.MAX_INT_DIGITS - 1)))
        self.assertEqual(ctx_d620.exception.code, "INT_BIT_LIMIT")
        with self.assertRaises(oracle.Wht8BridgeError) as ctx_d621:
            oracle._parse_capped_int_token("9" * (oracle.MAX_INT_DIGITS + 1))
        self.assertEqual(ctx_d621.exception.code, "INT_DIGIT_LIMIT")
        with self.assertRaises(oracle.Wht8BridgeError) as ctx_b2049:
            oracle._parse_capped_int_token(str(over_2048))
        self.assertEqual(ctx_b2049.exception.code, "INT_BIT_LIMIT")

        self.assertEqual(oracle.parse_strict_json_text('{"k":1}'), {"k": 1})
        self.assertEqual(oracle.parse_strict_json_text("[1,2]", require_object=False), [1, 2])
        for bad_ro in (0, 1, "yes", None):
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_ro:
                oracle.parse_strict_json_text("[1]", require_object=bad_ro)  # type: ignore[arg-type]
            self.assertEqual(ctx_ro.exception.code, "INVALID_BOOL_TYPE")
        exact_max_str = '{"a":"' + ("x" * (oracle.MAX_JSON_BYTES - 8)) + '"}'
        self.assertEqual(len(oracle.parse_strict_json_text(exact_max_str)["a"]), oracle.MAX_JSON_BYTES - 8)
        with self.assertRaises(oracle.Wht8BridgeError) as ctx_empty:
            oracle.parse_strict_json_text("   ")
        self.assertEqual(ctx_empty.exception.code, "EMPTY_JSON_INPUT")
        for bad_txt in (
            123,
            chr(0xD800),
            exact_max_str + " ",
            "{bad",
            '{"x":1.5}',
            '{"x":NaN}',
            '{"x":Infinity}',
            '{"a":1,"a":2}',
            '{"n":' + ("9" * 5000) + "}",
            '{"s":"\\ud800"}',
            "[" * 100 + "0" + "]" * 100,
            "[1,2]",
        ):
            with self.assertRaises(oracle.Wht8BridgeError):
                oracle.parse_strict_json_text(bad_txt)  # type: ignore[arg-type]

    def test_04_auditor_symlink_pwd_and_cli_gates(self) -> None:
        cert_path = _HERE / "wht8_frobenius_bridge_certificate.json"
        res = audit.verify_certificate_file(cert_path)
        self.assertTrue(res["valid"])
        self.assertEqual(res["payload_sha256"], self.cert["payload_sha256"])
        self.assertEqual(res["certificate_sha256"], self.cert["certificate_sha256"])

        good_copy = json.loads(oracle.canonical_json_bytes(self.cert).decode("ascii"))
        forged_payload = {"forged": 1}
        fp_sha = oracle.canonical_sha256(forged_payload)
        forged_body = {"schema": good_copy["schema"], "payload_sha256": fp_sha, "payload": forged_payload}
        forged_cert = {
            "schema": good_copy["schema"],
            "payload_sha256": fp_sha,
            "certificate_sha256": oracle.canonical_sha256(forged_body),
            "payload": forged_payload,
        }
        for bad_cert, want_code in (
            ([], "INVALID_CERT_TYPE"),
            ({k: v for k, v in good_copy.items() if k != "schema"}, "INVALID_CERT_KEYS"),
            (dict(good_copy, schema=123), "INVALID_SCHEMA"),
            (dict(good_copy, schema=_StrSub(good_copy["schema"])), "INVALID_SCHEMA"),
            (dict(good_copy, schema="wrong.schema"), "INVALID_SCHEMA"),
            (dict(good_copy, payload=[1, 2]), "INVALID_PAYLOAD_TYPE"),
            (dict(good_copy, payload_sha256="0" * 64), "PAYLOAD_SHA_MISMATCH"),
            (dict(good_copy, certificate_sha256="0" * 64), "CERT_SHA_MISMATCH"),
            (forged_cert, "RECOMPUTE_PAYLOAD_MISMATCH"),
        ):
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_c:
                audit.verify_certificate_dict(bad_cert)
            self.assertEqual(ctx_c.exception.code, want_code)

        for bad_p in ("not_a_path", _EvilPath("c.json"), Path("bad" + chr(0xD800)), Path("bad\x00path")):
            with self.assertRaises(oracle.Wht8BridgeError):
                audit.require_no_symlink_path(bad_p)  # type: ignore[arg-type]

        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            real_dir = tmp / "real"
            real_dir.mkdir()
            real_sub = real_dir / "sub"
            real_sub.mkdir()
            other_dir = tmp / "other"
            other_dir.mkdir()
            real_file = real_dir / "c.json"
            real_file.write_bytes(oracle.canonical_json_bytes(self.cert))
            sub_file = real_sub / "c.json"
            sub_file.write_bytes(oracle.canonical_json_bytes(self.cert))
            self.assertTrue(audit.verify_certificate_file(real_file)["valid"])

            with self.assertRaises(oracle.Wht8BridgeError) as ctx_ep:
                audit.verify_certificate_file(_EvilPath(real_file))
            self.assertEqual(ctx_ep.exception.code, "INVALID_PATH_TYPE")

            sym_file = tmp / "sym.json"
            sym_file.symlink_to(real_file)
            with self.assertRaises(oracle.Wht8BridgeError):
                audit.verify_certificate_file(sym_file)

            sym_dir = tmp / "symdir"
            sym_dir.symlink_to(real_dir)
            with self.assertRaises(oracle.Wht8BridgeError):
                audit.verify_certificate_file(sym_dir / "c.json")
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_dotdot:
                audit.verify_certificate_file(sym_dir / ".." / "real" / "c.json")
            self.assertEqual(ctx_dotdot.exception.code, "SYMLINK_ANCESTOR_FORBIDDEN")

            sym_other = tmp / "symother"
            sym_other.symlink_to(other_dir)
            orig_cwd = os.getcwd()
            try:
                os.chdir(real_dir)
                with mock.patch.dict(os.environ, {"PWD": str(real_dir)}):
                    self.assertTrue(audit.verify_certificate_file(Path("c.json"))["valid"])
                with mock.patch.dict(os.environ, {}, clear=False):
                    os.environ.pop("PWD", None)
                    self.assertTrue(audit.verify_certificate_file(Path("c.json"))["valid"])
                with mock.patch.dict(os.environ, {"PWD": str(sym_other)}):
                    self.assertTrue(audit.verify_certificate_file(Path("c.json"))["valid"])
                with mock.patch.dict(os.environ, {"PWD": str(sym_dir)}):
                    with self.assertRaises(oracle.Wht8BridgeError) as ctx_pwd1:
                        audit.verify_certificate_file(Path("c.json"))
                    self.assertEqual(ctx_pwd1.exception.code, "SYMLINK_ANCESTOR_FORBIDDEN")
                    err_pwd = io.StringIO()
                    with redirect_stderr(err_pwd):
                        self.assertEqual(audit.main(["--check", "c.json"]), 1)
                    self.assertIn("FAIL SYMLINK_ANCESTOR_FORBIDDEN", err_pwd.getvalue())
                os.chdir(real_sub)
                with mock.patch.dict(os.environ, {"PWD": str(sym_dir / "sub")}):
                    with self.assertRaises(oracle.Wht8BridgeError) as ctx_pwd2:
                        audit.verify_certificate_file(Path("c.json"))
                    self.assertEqual(ctx_pwd2.exception.code, "SYMLINK_ANCESTOR_FORBIDDEN")
            finally:
                os.chdir(orig_cwd)

            with self.assertRaises(oracle.Wht8BridgeError):
                audit.verify_certificate_file(tmp / "missing.json")

            exact_sz = tmp / "exact_max.json"
            exact_sz.write_bytes(('{"a":"' + ("x" * (oracle.MAX_JSON_BYTES - 8)) + '"}').encode("ascii"))
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_ex:
                audit.verify_certificate_file(exact_sz)
            self.assertEqual(ctx_ex.exception.code, "INVALID_CERT_KEYS")

            over_sz = tmp / "over_max.json"
            over_sz.write_bytes(b" " * (oracle.MAX_JSON_BYTES + 1))
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_ov:
                audit.verify_certificate_file(over_sz)
            self.assertEqual(ctx_ov.exception.code, "FILE_TOO_LARGE")

            cr_file = tmp / "cr.json"
            cr_file.write_bytes(oracle.canonical_json_bytes(self.cert) + b"\r\n")
            with self.assertRaises(oracle.Wht8BridgeError) as ctx_cr:
                audit.verify_certificate_file(cr_file)
            self.assertEqual(ctx_cr.exception.code, "CR_FORBIDDEN")

            bad_utf8 = tmp / "bad_utf8.json"
            bad_utf8.write_bytes(b"\xff\xfe")
            with self.assertRaises(oracle.Wht8BridgeError):
                audit.verify_certificate_file(bad_utf8)

            pretty = tmp / "pretty.json"
            pretty.write_text(json.dumps(self.cert, indent=2) + "\n", encoding="utf-8")
            with self.assertRaises(oracle.Wht8BridgeError):
                audit.verify_certificate_file(pretty)

        buf_oj, buf_ot = io.StringIO(), io.StringIO()
        with redirect_stdout(buf_oj):
            self.assertEqual(oracle.main(["--standalone", "--json"]), 0)
        self.assertEqual(json.loads(buf_oj.getvalue())["certificate_sha256"], self.cert["certificate_sha256"])
        with redirect_stdout(buf_ot):
            self.assertEqual(oracle.main(("--standalone",)), 0)
        self.assertIn("OK TRACK-S21F-WHT8-FROBENIUS", buf_ot.getvalue())

        self.assertIsNone(oracle.validate_cli_argv(None))
        for bad_argv, want_code in (
            ([123], "INVALID_ARGV"),
            (123, "INVALID_ARGV"),
            ([_StrSub("--standalone")], "INVALID_ARGV"),
            ([chr(0xD800)], "INVALID_UTF8"),
        ):
            err_o, err_a = io.StringIO(), io.StringIO()
            with redirect_stderr(err_o):
                self.assertEqual(oracle.main(bad_argv), 1)  # type: ignore[arg-type]
            self.assertIn(f"FAIL {want_code}", err_o.getvalue())
            with redirect_stderr(err_a):
                self.assertEqual(audit.main(bad_argv), 1)  # type: ignore[arg-type]
            self.assertIn(f"FAIL {want_code}", err_a.getvalue())

        buf_aj, buf_at, buf_ae = io.StringIO(), io.StringIO(), io.StringIO()
        with redirect_stdout(buf_aj):
            self.assertEqual(audit.main(["--check", str(cert_path), "--json"]), 0)
        self.assertTrue(json.loads(buf_aj.getvalue())["valid"])
        with redirect_stdout(buf_at):
            self.assertEqual(audit.main(["--standalone"]), 0)
        self.assertIn("OK TRACK-S21F-WHT8-FROBENIUS-AUDIT", buf_at.getvalue())
        with redirect_stderr(buf_ae):
            self.assertEqual(audit.main(["--check", str(_HERE / "nonexistent_cert.json")]), 1)
        self.assertIn("FAIL FILE_NOT_FOUND", buf_ae.getvalue())


if __name__ == "__main__":
    unittest.main()
