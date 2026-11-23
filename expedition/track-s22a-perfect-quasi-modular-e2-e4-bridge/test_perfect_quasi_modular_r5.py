#!/usr/bin/env python3
"""Track S22a (AUDIT-122A) R1-R5 Adversarial Verification & Mutation-Kill Suite.

Tests:
  1. Theorem 1: Quasi-modular E_2 <-> E_4 (E_8 shells) / E_6 / E_8 / Delta / Leech Theta,
     perfect-defect operator (6n-1)*delta_perf(n), and naive modular drop negative control.
  2. Theorem 2: Euclid-Euler bijection, 12 Mersenne prime Lucas-Lehmer certificates up to M_127,
     Z[sqrt(3)] trace invariant, exhaustive sieve <= 10,000, and 5 composite Mersenne witnesses.
  3. Theorem 3: Perfect fixed points, 5 amicable pairs, Poulet 5-cycle & 28-cycle,
     terminating & aspiring controls, Guy-Selfridge prime-power driver classification +
     3-perfect composite drivers, and exact 26-term Lehmer-5 276 trajectory.
  4. Strict domain/type/JSON/Zone-B refusal guards (every boundary, bool/float/subclass,
     surrogate/NUL, hex64, bit_length, depth 64 vs 65, BOM, duplicate keys, symlinks,
     unnormalized `..` symlink traversal, symlinked PWD, FIFO read/write, oversized files).
  5. CLI runner (`--standalone --json`, `--write`, `--check`, bad argv, conflicting modes)
     and live on-disk certificate integrity.

100% pure Python 3 stdlib, ZERO bare asserts, ZERO floats (except explicit negative-control
refusal inputs built via `float("1.5")` or literals inside refusal assertions).
"""
from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import perfect_quasi_modular_audit as audit  # noqa: E402
import perfect_quasi_modular_oracle as oracle  # noqa: E402


class _IntSub(int):
    pass


class _StrSub(str):
    pass


class _PathSub(type(Path())):
    pass


def _flip_hex(h: str) -> str:
    return ("0" if h[0] != "0" else "1") + h[1:]


class TestTrackS22aPerfectQuasiModular(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.cert = oracle.build_certificate()

    def _expect_err(self, code: str, fn) -> None:
        with self.assertRaises(oracle.PerfectModularError) as ctx:
            fn()
        self.assertEqual(ctx.exception.code, code)

    # ------------------------------------------------------------------
    # 1. Theorem 1: Quasi-Modular E_2 <-> E_4 (E_8) / Delta / Leech
    # ------------------------------------------------------------------
    def test_01_theorem1_quasi_modular_and_leech_bridge(self) -> None:
        t1 = self.cert["payload"]["theorem1_quasi_modular_e2_e4_leech"]
        self.assertTrue(t1["all_passed"])
        self.assertEqual(t1["degree_verified"], 36)
        self.assertTrue(t1["ode1_12thetaE2_eq_E2sq_minus_E4"])
        self.assertTrue(t1["ode2_3thetaE4_eq_E2E4_minus_E6"])
        self.assertTrue(t1["ode3_2thetaE6_eq_E2E6_minus_E4sq"])
        self.assertTrue(t1["e4_sq_equals_e8"])
        self.assertTrue(t1["ramanujan_sigma1_sigma3_convolution_exact"])
        self.assertTrue(t1["perfect_defect_operator_law_exact"])
        self.assertEqual(t1["perfect_numbers_detected_up_to_deg"], [6, 28])
        self.assertEqual(t1["tau_first_6"], [1, -24, 252, -1472, 4830, -6048])
        self.assertEqual(t1["leech_theta_first_5"], [1, 0, 196560, 16773120, 398034000])
        self.assertTrue(t1["delta_exact_divisible_1728_and_matches_euler_product"])
        self.assertTrue(t1["hecke_multiplicativity_ok"])
        self.assertTrue(t1["hecke_prime_square_recurrence_ok"])
        self.assertTrue(t1["leech_theta_exact_bridge_ok"])
        self.assertTrue(t1["naive_modular_anomaly_drop_refuted"])

        # Independent spot checks on n=6 (perfect), n=10 (deficient), n=12 (abundant), n=28 (perfect)
        w = t1["spot_witnesses"]
        self.assertEqual(w["n_6"]["r_E8_shell_240_sigma3"], 60480)
        self.assertEqual(w["n_6"]["delta_perf"], 0)
        self.assertEqual(w["n_6"]["perfect_operator_residual"], 0)
        self.assertEqual(w["n_10"]["delta_perf"], -2)
        self.assertEqual(w["n_10"]["perfect_operator_residual"], -118)
        self.assertEqual(w["n_12"]["delta_perf"], 4)
        self.assertEqual(w["n_12"]["perfect_operator_residual"], 284)
        self.assertEqual(w["n_28"]["r_E8_shell_240_sigma3"], 6026880)
        self.assertEqual(w["n_28"]["perfect_operator_residual"], 0)

        # Direct primitives & qseries boundaries
        self.assertEqual(oracle.sigma_k(1, 0), 1)
        self.assertEqual(oracle.sigma_k(12, 0), 6)
        self.assertEqual(oracle.sigma_k(28, 1), 56)
        self.assertEqual(oracle.perfect_defect(28), 0)
        self.assertEqual(oracle.perfect_defect(10), -2)
        self.assertEqual(oracle.qseries_mul([1, 2], [3, 4], 1), [3, 10])
        self.assertEqual(oracle.qseries_mul([0, 2], [3, 4], 1), [0, 6])
        self.assertEqual(oracle.qseries_mul([5], [7], 0), [35])
        self.assertEqual(oracle.qseries_theta([5, 7, 11]), [0, 7, 22])
        self._expect_err("SERIES_LENGTH", lambda: oracle.qseries_mul([1], [1, 2], 1))
        self._expect_err("SERIES_LENGTH", lambda: oracle.qseries_mul([1, 2], [1], 1))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.certify_theorem1_quasi_modular_bridge(27))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.certify_theorem1_quasi_modular_bridge(65))
        t1_min = oracle.certify_theorem1_quasi_modular_bridge(28)
        self.assertTrue(t1_min["all_passed"])

    # ------------------------------------------------------------------
    # 2. Theorem 2: Euclid-Euler, Lucas-Lehmer, & Composite Mersennes
    # ------------------------------------------------------------------
    def test_02_theorem2_mersenne_lucas_lehmer_and_sieve(self) -> None:
        t2 = self.cert["payload"]["theorem2_mersenne_lucas_lehmer_euclid_euler"]
        self.assertTrue(t2["all_passed"])
        self.assertEqual(t2["mersenne_prime_exponents_certified"], [2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127])
        self.assertTrue(t2["first_12_all_lucas_lehmer_prime_and_euclid_euler"])
        self.assertTrue(t2["direct_factorization_sigma_first_5_ok"])
        self.assertTrue(t2["z_sqrt3_trace_invariant_ok"])
        self.assertEqual(t2["exhaustive_sieve_up_to_10000"], [6, 28, 496, 8128])
        self.assertEqual(
            t2["m127_even_perfect_str"],
            str((1 << 126) * ((1 << 127) - 1)),
        )
        self.assertTrue(t2["all_composite_counterexamples_certified"])
        self.assertEqual(len(t2["composite_mersenne_counterexamples"]), 5)
        self.assertEqual(t2["composite_mersenne_counterexamples"][0]["ll_nonzero_residue_str"], "1736")
        self.assertEqual(t2["composite_mersenne_counterexamples"][4]["p"], 67)

        # Prime & Lucas-Lehmer exact boundaries & refusals
        for n, want in ((0, False), (1, False), (2, True), (3, True), (4, False), (9, False), (25, False), (49, False), (29, True), (37, True)):
            self.assertEqual(oracle.is_prime_exact(n), want)
        self._expect_err("NOT_PRIME_EXPONENT", lambda: oracle.lucas_lehmer_certificate(4))
        self._expect_err("NOT_PRIME_EXPONENT", lambda: oracle.lucas_lehmer_certificate(9))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.lucas_lehmer_certificate(1))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.lucas_lehmer_certificate(522))
        self._expect_err("NOT_PRIME_EXPONENT", lambda: oracle.verify_z_sqrt3_lucas_invariant(9))
        self.assertFalse(oracle.verify_z_sqrt3_lucas_invariant(5, s0=3))
        self.assertFalse(oracle.verify_z_sqrt3_lucas_invariant(5, s0=27))  # -4 mod 31: reconverges at k=1, catches step-0 mismatch!
        self.assertTrue(oracle.verify_mersenne_factor_euler(11, 23))
        self.assertTrue(oracle.verify_mersenne_factor_euler(11, 89))
        self.assertFalse(oracle.verify_mersenne_factor_euler(11, 15))
        self.assertFalse(oracle.verify_mersenne_factor_euler(11, 17))
        self.assertFalse(oracle.verify_mersenne_factor_euler(11, 67))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.verify_z_sqrt3_lucas_invariant(2))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.verify_z_sqrt3_lucas_invariant(14))
        self.assertEqual(oracle.sieve_perfect_numbers_up_to(1), [])
        self.assertEqual(oracle.sieve_perfect_numbers_up_to(6), [6])
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.sieve_perfect_numbers_up_to(0))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.sieve_perfect_numbers_up_to(20_001))

    # ------------------------------------------------------------------
    # 3. Theorem 3: Aliquot Dynamics, Drivers, & Lehmer-5 276
    # ------------------------------------------------------------------
    def test_03_theorem3_aliquot_drivers_and_lehmer276(self) -> None:
        t3 = self.cert["payload"]["theorem3_aliquot_dynamics_drivers_lehmer276"]
        self.assertTrue(t3["all_passed"])
        self.assertTrue(t3["perfect_fixed_points_ok"])
        self.assertEqual(t3["amicable_pairs_certified"], 5)
        self.assertTrue(t3["amicable_all_ok"])
        self.assertTrue(t3["poulet_5_cycle"]["verified"])
        self.assertEqual(t3["poulet_5_cycle"]["period"], 5)
        self.assertTrue(t3["poulet_28_cycle"]["verified"])
        self.assertEqual(t3["poulet_28_cycle"]["period"], 28)
        self.assertTrue(t3["terminating_control_ok"])
        self.assertTrue(t3["aspiring_95_25_6_ok"])

        drv = t3["guy_selfridge_driver_classification"]
        self.assertTrue(drv["verified"])
        self.assertEqual(drv["non_perfect_prime_power_drivers_found"], [2, 24])
        self.assertEqual(drv["even_perfect_drivers_found_count"], 7)  # p in {2,3,5,7,13,17,19} <= 25
        self.assertTrue(drv["composite_3perfect_drivers_120_672_523776_ok"])
        self.assertTrue(drv["guide_12_correctly_rejected_as_driver"])

        # Direct negative & positive driver & classifier checks
        self.assertTrue(oracle.is_guy_selfridge_driver_condition(1, 1))   # d=2
        self.assertTrue(oracle.is_guy_selfridge_driver_condition(3, 3))   # d=24
        self.assertFalse(oracle.is_guy_selfridge_driver_condition(2, 3))  # guide 12 not driver
        self.assertFalse(oracle.is_guy_selfridge_driver_condition(4, 1))  # cond2 fails (8 !| 1)
        self.assertEqual(oracle.classify_aliquot_driver_tag(28, 2), "driver_28_perfect")
        self.assertEqual(oracle.classify_aliquot_driver_tag(56, 3), "transition")
        self.assertEqual(oracle.classify_aliquot_driver_tag(20, 2), "transition")
        self.assertEqual(oracle.classify_aliquot_driver_tag(24, 3), "driver_24_abundant")
        self.assertEqual(oracle.classify_aliquot_driver_tag(48, 4), "transition")
        self.assertEqual(oracle.classify_aliquot_driver_tag(40, 3), "transition")
        self.assertEqual(oracle.classify_aliquot_driver_tag(10, 1), "downdriver_2")
        self._expect_err("EVEN_ODD_PART", lambda: oracle.is_guy_selfridge_driver_condition(1, 2))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.verify_prime_power_driver_classification_bound(3))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.verify_prime_power_driver_classification_bound(31))

        # Cycle refusal & non-closing negative control
        bad_cyc = oracle.trace_aliquot_cycle_exact(220, 1)
        self.assertFalse(bad_cyc["verified"])
        self.assertFalse(bad_cyc["closes_exact"])
        dup_cyc = oracle.trace_aliquot_cycle_exact(6, 2)
        self.assertFalse(dup_cyc["verified"])
        self.assertFalse(dup_cyc["all_vertices_distinct"])
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.trace_aliquot_cycle_exact(1, 1))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.trace_aliquot_cycle_exact(6, 0))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.trace_aliquot_cycle_exact(6, 65))

        # Lehmer-5 276 trajectory checks & boundaries
        l276 = t3["lehmer_276_driver_trajectory"]
        self.assertTrue(l276["verified"])
        self.assertEqual(l276["a0"], 276)
        self.assertEqual(l276["a_final"], 465780)
        self.assertEqual(l276["consecutive_driver_28_steps"], 18)
        self.assertEqual(l276["lehmer5_abundancies"]["276"], "56/23")
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.trace_lehmer276_driver_trajectory(9))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.trace_lehmer276_driver_trajectory(26))
        l276_10 = oracle.trace_lehmer276_driver_trajectory(10)
        self.assertTrue(l276_10["verified"])
        self.assertEqual(l276_10["a_final"], 5964)

    # ------------------------------------------------------------------
    # 4. Strict Type, Domain, Rational, JSON & Certificate Zone-B Guards
    # ------------------------------------------------------------------
    def test_04_strict_type_json_and_certificate_guards(self) -> None:
        # require_exact_int boundaries
        self.assertEqual(oracle.require_exact_int(0, "x", lo=0, hi=0), 0)
        self.assertEqual(oracle.require_exact_int((1 << 4000) - 1, "x"), (1 << 4000) - 1)
        self._expect_err("INVALID_INT_TYPE", lambda: oracle.require_exact_int(True, "x"))
        self._expect_err("INVALID_INT_TYPE", lambda: oracle.require_exact_int(_IntSub(5), "x"))
        self._expect_err("INVALID_INT_TYPE", lambda: oracle.require_exact_int(1.0, "x"))
        self._expect_err("INT_BIT_LIMIT", lambda: oracle.require_exact_int(1 << 4000, "x"))
        self._expect_err("INVALID_BOUND_TYPE", lambda: oracle.require_exact_int(5, "x", lo=True))
        self._expect_err("INVALID_BOUND_TYPE", lambda: oracle.require_exact_int(5, "x", hi=False))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.require_exact_int(4, "x", lo=5))
        self._expect_err("INT_OUT_OF_RANGE", lambda: oracle.require_exact_int(6, "x", hi=5))

        # require_bool / require_str / hex64 / format_rational
        self.assertIs(oracle.require_bool(True, "b"), True)
        self._expect_err("INVALID_BOOL_TYPE", lambda: oracle.require_bool(1, "b"))
        self.assertEqual(oracle.require_str("ok", "s"), "ok")
        self._expect_err("INVALID_STR_TYPE", lambda: oracle.require_str(_StrSub("ok"), "s"))
        self._expect_err("INVALID_STR_CHAR", lambda: oracle.require_str("a\x00b", "s"))
        self._expect_err("INVALID_STR_CHAR", lambda: oracle.require_str("a\ud800b", "s"))
        self._expect_err("INVALID_STR_CHAR", lambda: oracle.require_str("a\udfffb", "s"))

        valid_hex = "0123456789abcdef" * 4
        self.assertEqual(oracle.require_hex64_lower_ascii(valid_hex, "h"), valid_hex)
        self._expect_err("INVALID_HEX64", lambda: oracle.require_hex64_lower_ascii(valid_hex[:-1], "h"))
        self._expect_err("INVALID_HEX64", lambda: oracle.require_hex64_lower_ascii(valid_hex.upper(), "h"))
        self._expect_err("INVALID_HEX64", lambda: oracle.require_hex64_lower_ascii("é" * 64, "h"))
        self._expect_err("INVALID_HEX64", lambda: oracle.require_hex64_lower_ascii(123, "h"))

        self.assertEqual(oracle.format_rational(Fraction(6, 2)), "3")
        self.assertEqual(oracle.format_rational(Fraction(28, 11)), "28/11")
        self._expect_err("INVALID_FRACTION", lambda: oracle.format_rational(3))  # type: ignore[arg-type]
        self._expect_err("RATIONAL_BIT_LIMIT", lambda: oracle.format_rational(Fraction(1 << 4000, 1)))
        self._expect_err("RATIONAL_BIT_LIMIT", lambda: oracle.format_rational(Fraction(1, 1 << 4000)))

        # Strict JSON parser (BOM, size, depth 64 vs 65, huge int 1000 vs 1001, float, NaN/Inf, dup keys, root)
        self.assertEqual(oracle.parse_strict_json_text('{"a":1,"b":[true,null,"x"]}'), {"a": 1, "b": [True, None, "x"]})
        self.assertEqual(oracle.parse_strict_json_text("[1,2]", require_object=False), [1, 2])
        self.assertEqual(oracle.parse_strict_json_text(f'{{"n": -{"9" * 1000}}}'), {"n": -int("9" * 1000)})
        self._expect_err("BOM_FORBIDDEN", lambda: oracle.parse_strict_json_text('\ufeff{"a":1}'))
        exact_1m_json = '{"a":"' + ("x" * (oracle.MAX_JSON_BYTES - 8)) + '"}'
        self.assertEqual(len(exact_1m_json.encode("utf-8")), oracle.MAX_JSON_BYTES)
        self.assertEqual(len(oracle.parse_strict_json_text(exact_1m_json)["a"]), oracle.MAX_JSON_BYTES - 8)
        self._expect_err("JSON_TOO_LARGE", lambda: oracle.parse_strict_json_text('{"a":"' + ("x" * oracle.MAX_JSON_BYTES) + '"}'))
        self._expect_err("INT_DIGIT_LIMIT", lambda: oracle.parse_strict_json_text(f'{{"n": {"9" * 1001}}}'))
        self._expect_err("FLOAT_FORBIDDEN", lambda: oracle.parse_strict_json_text('{"x": 1.5}'))
        self._expect_err("NONFINITE_CONSTANT", lambda: oracle.parse_strict_json_text('{"x": NaN}'))
        self._expect_err("DUPLICATE_KEY", lambda: oracle.parse_strict_json_text('{"a": 1, "a": 2}'))
        self._expect_err("JSON_PARSE_ERROR", lambda: oracle.parse_strict_json_text("{bad"))
        self._expect_err("JSON_ROOT_NOT_OBJECT", lambda: oracle.parse_strict_json_text("[1, 2]"))
        self._expect_err("INVALID_BOOL_TYPE", lambda: oracle.parse_strict_json_text("{}", require_object=1))  # type: ignore[arg-type]
        # Exact depth 64 allowed vs depth 65 rejected
        d64 = '{"a":' * 64 + '1' + '}' * 64
        d65 = '{"a":' * 65 + '1' + '}' * 65
        oracle.parse_strict_json_text(d64)
        self._expect_err("JSON_DEPTH_EXCEEDED", lambda: oracle.parse_strict_json_text(d65))
        # Direct tree validator checks (exact 4000-bit int allowed, 4001-bit & float rejected)
        self.assertIn(b"x", oracle.canonical_json_bytes({"x": (1 << 4000) - 1}))
        self._expect_err("FORBIDDEN_JSON_TYPE", lambda: oracle.canonical_json_bytes({"x": 1.5}))
        self._expect_err("INT_BIT_LIMIT", lambda: oracle.canonical_json_bytes({"x": 1 << 4000}))

        # Certificate payload validation (every branch)
        res = oracle.validate_certificate_payload(copy.deepcopy(self.cert))
        self.assertTrue(res["valid"])
        self._expect_err("CERT_NOT_DICT", lambda: oracle.validate_certificate_payload([]))
        bad_keys = copy.deepcopy(self.cert)
        bad_keys["extra"] = 1
        self._expect_err("CERT_KEYS_MISMATCH", lambda: oracle.validate_certificate_payload(bad_keys))
        bad_schema = copy.deepcopy(self.cert)
        bad_schema["schema"] = "wrong"
        self._expect_err("CERT_SCHEMA_MISMATCH", lambda: oracle.validate_certificate_payload(bad_schema))
        bad_track = copy.deepcopy(self.cert)
        bad_track["track_id"] = "wrong"
        self._expect_err("CERT_TRACK_MISMATCH", lambda: oracle.validate_certificate_payload(bad_track))
        bad_pay_type = copy.deepcopy(self.cert)
        bad_pay_type["payload"] = []
        self._expect_err("PAYLOAD_NOT_DICT", lambda: oracle.validate_certificate_payload(bad_pay_type))
        bad_p_sha = copy.deepcopy(self.cert)
        bad_p_sha["payload_sha256"] = _flip_hex(bad_p_sha["payload_sha256"])
        self._expect_err("PAYLOAD_SHA_MISMATCH", lambda: oracle.validate_certificate_payload(bad_p_sha))
        bad_c_sha = copy.deepcopy(self.cert)
        bad_c_sha["certificate_sha256"] = _flip_hex(bad_c_sha["certificate_sha256"])
        self._expect_err("CERT_SHA_MISMATCH", lambda: oracle.validate_certificate_payload(bad_c_sha))
        # Re-signed tampered payload forgery (bool->int swap & re-signed hashes)
        forged = copy.deepcopy(self.cert)
        forged["payload"]["all_passed"] = 1
        forged["payload_sha256"] = hashlib.sha256(oracle.canonical_json_bytes(forged["payload"])).hexdigest()
        env_f = {
            "schema": forged["schema"],
            "track_id": forged["track_id"],
            "payload_sha256": forged["payload_sha256"],
            "payload": forged["payload"],
        }
        forged["certificate_sha256"] = hashlib.sha256(oracle.canonical_json_bytes(env_f)).hexdigest()
        self._expect_err("CANONICAL_CERT_MISMATCH", lambda: oracle.validate_certificate_payload(forged))

    # ------------------------------------------------------------------
    # 5. Zone-B File I/O, Symlinks, Lexical `..`, PWD, FIFO, CLI, & On-Disk Cert
    # ------------------------------------------------------------------
    def test_05_zone_b_io_symlinks_fifo_and_cli(self) -> None:
        self._expect_err("INVALID_PATH_TYPE", lambda: oracle.require_concrete_path("not_a_path", "p"))
        self._expect_err("INVALID_PATH_TYPE", lambda: oracle.require_concrete_path(_PathSub("x"), "p"))

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            real_sub = root / "real_sub"
            real_sub.mkdir()
            cert_file = real_sub / "cert.json"
            cert_text = oracle.canonical_json_bytes(self.cert).decode("utf-8") + "\n"
            oracle.write_regular_utf8_file(cert_file, cert_text)
            self.assertTrue(oracle.verify_certificate_file(cert_file)["valid"])

            # Non-canonical bytes (CRLF and pretty-printed JSON) rejected
            crlf_file = root / "crlf.json"
            crlf_file.write_bytes(cert_text.replace("\n", "\r\n").encode("utf-8"))
            self._expect_err("NONCANONICAL_CERT_BYTES", lambda: oracle.verify_certificate_file(crlf_file))
            pretty_file = root / "pretty.json"
            pretty_file.write_text(json.dumps(self.cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            self._expect_err("NONCANONICAL_CERT_BYTES", lambda: oracle.verify_certificate_file(pretty_file))

            # Direct symlink & lexical `sym_dir/../real_sub/cert.json` rejection
            sym_file = root / "sym_cert.json"
            os.symlink(cert_file, sym_file)
            self._expect_err("SYMLINK_FORBIDDEN", lambda: oracle.read_regular_utf8_file(sym_file))
            sym_dir = root / "sym_dir"
            os.symlink(real_sub, sym_dir)
            traversal = sym_dir / ".." / "real_sub" / "cert.json"
            self._expect_err("SYMLINK_FORBIDDEN", lambda: oracle.read_regular_utf8_file(traversal))
            self._expect_err("SYMLINK_FORBIDDEN", lambda: oracle.write_regular_utf8_file(sym_file, "{}"))

            # Directory & FIFO rejection (zero hang on FIFO read/write!)
            self._expect_err("NOT_A_REGULAR_FILE", lambda: oracle.read_regular_utf8_file(real_sub))
            self._expect_err("NOT_A_REGULAR_FILE", lambda: oracle.write_regular_utf8_file(real_sub, "{}"))
            fifo_path = root / "pipe.fifo"
            os.mkfifo(fifo_path)
            self._expect_err("NOT_A_REGULAR_FILE", lambda: oracle.read_regular_utf8_file(fifo_path))
            self._expect_err("NOT_A_REGULAR_FILE", lambda: oracle.write_regular_utf8_file(fifo_path, "{}"))

            # Missing file, BOM, invalid UTF-8, oversized file
            self._expect_err("FILE_READ_ERROR", lambda: oracle.read_regular_utf8_file(root / "missing.json"))
            self._expect_err("FILE_WRITE_ERROR", lambda: oracle.write_regular_utf8_file(root / "no_dir" / "out.json", "{}"))
            bom_file = root / "bom.json"
            bom_file.write_bytes(b"\xef\xbb\xbf{}")
            self._expect_err("BOM_FORBIDDEN", lambda: oracle.read_regular_utf8_file(bom_file))
            bad_utf8 = root / "bad.bin"
            bad_utf8.write_bytes(b"\xff\xfe")
            self._expect_err("INVALID_UTF8", lambda: oracle.read_regular_utf8_file(bad_utf8))
            exact_file = root / "exact_1m.txt"
            exact_file.write_bytes(b"a" * oracle.MAX_JSON_BYTES)
            self.assertEqual(len(oracle.read_regular_utf8_file(exact_file)), oracle.MAX_JSON_BYTES)
            big_file = root / "big.json"
            big_file.write_bytes(b" " * (oracle.MAX_JSON_BYTES + 1))
            self._expect_err("FILE_TOO_LARGE", lambda: oracle.read_regular_utf8_file(big_file))

            # Relative-path symlinked PWD rejection via live subprocess
            env_sym = {**os.environ, "PWD": str(sym_dir), "PYTHONDONTWRITEBYTECODE": "1"}
            proc_pwd = subprocess.run(
                [sys.executable, "-I", "-O", "-B", "-W", "error", str(HERE / "perfect_quasi_modular_audit.py"), "--check", "cert.json"],
                cwd=str(real_sub),
                env=env_sym,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_pwd.returncode, 1)
            self.assertIn("SYMLINK_FORBIDDEN", proc_pwd.stderr)

            # Relative non-absolute PWD pointing to a symlink matching cwd must be ignored (only absolute PWD checked)
            rel_sym = real_sub / "rel_self"
            os.symlink(".", rel_sym)
            env_rel_pwd = {**os.environ, "PWD": "rel_self", "PYTHONDONTWRITEBYTECODE": "1"}
            proc_rel_pwd = subprocess.run(
                [sys.executable, "-I", "-O", "-B", "-W", "error", str(HERE / "perfect_quasi_modular_audit.py"), "--check", "cert.json"],
                cwd=str(real_sub),
                env=env_rel_pwd,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_rel_pwd.returncode, 0)

            # Relative-path clean read inside real_sub (also testing stale/nonexistent PWD env)
            env_stale = {**os.environ, "PWD": str(root / "nonexistent_pwd"), "PYTHONDONTWRITEBYTECODE": "1"}
            proc_ok = subprocess.run(
                [sys.executable, "-I", "-O", "-B", "-W", "error", str(HERE / "perfect_quasi_modular_audit.py"), "--check", "cert.json"],
                cwd=str(real_sub),
                env=env_stale,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc_ok.returncode, 0)
            self.assertIn('"valid":true', proc_ok.stdout)

            # In-process CLI modes & refusals (capture stdout/stderr cleanly)
            def _run_cli(argv) -> tuple[int, str, str]:
                old_out, old_err = sys.stdout, sys.stderr
                buf_out, buf_err = io.StringIO(), io.StringIO()
                sys.stdout, sys.stderr = buf_out, buf_err
                try:
                    rc = audit.main(argv)
                finally:
                    sys.stdout, sys.stderr = old_out, old_err
                return rc, buf_out.getvalue(), buf_err.getvalue()

            rc, out_s, _ = _run_cli(["--standalone", "--json"])
            self.assertEqual(rc, 0)
            self.assertEqual(out_s, cert_text)

            out_w = root / "written.json"
            rc, out_ws, _ = _run_cli(["--write", str(out_w)])
            self.assertEqual(rc, 0)
            self.assertIn('"status":"WROTE"', out_ws)
            rc, out_cs, _ = _run_cli(["--check", str(out_w)])
            self.assertEqual(rc, 0)
            self.assertIn('"valid":true', out_cs)

            # CLI refusal cases (kills every _parse_args & validate_cli_argv guard!)
            for bad_argv, expected_code in (
                ("not_a_list", "INVALID_ARGV_TYPE"),
                ([123], "INVALID_STR_TYPE"),
                ([_StrSub("--json")], "INVALID_STR_TYPE"),
                (["\ud800"], "INVALID_STR_CHAR"),
                ([], "MISSING_CLI_MODE"),
                (["--standalone"], "STANDALONE_REQUIRES_JSON"),
                (["--check"], "MISSING_CHECK_PATH"),
                (["--standalone", "--write"], "CONFLICTING_CLI_MODES"),
                (["--write", "--standalone"], "CONFLICTING_CLI_MODES"),
                (["--write", "--check", str(out_w)], "CONFLICTING_CLI_MODES"),
                (["--bogus"], "UNKNOWN_CLI_ARG"),
            ):
                rc_b, _, err_b = _run_cli(bad_argv)  # type: ignore[arg-type]
                self.assertEqual(rc_b, 1, f"Expected rc=1 for {bad_argv!r}")
                self.assertIn(expected_code, err_b)

            # Also verify --write with default path works when called in a temp copy or check real on-disk cert
            if audit.DEFAULT_CERT_PATH.is_file():
                self.assertTrue(oracle.verify_certificate_file(audit.DEFAULT_CERT_PATH)["valid"])


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestTrackS22aPerfectQuasiModular)
    runner = unittest.TextTestRunner(verbosity=2, stream=sys.stderr)
    res = runner.run(suite)
    out = {
        "suite": "test_perfect_quasi_modular_r5",
        "tests_run": res.testsRun,
        "failures": len(res.failures),
        "errors": len(res.errors),
        "ok": res.wasSuccessful(),
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))
    return 0 if res.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
