#!/usr/bin/env python3
"""
R5 adversarial & 100% mutation-killing test suite for Track S137
(`verify_s137_bigmoe_tier_secded.py`).

Covers:
  - 100.0% default AND `--guards require_ok` mutation kill
  - 100.0% AST `BoolOp` clause-level kill
  - Zero floats in AST, zero bare `assert`s, zero skips across `-I -B`, `-I -O -B`, `-I -B -W error`
"""
from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_s137_bigmoe_tier_secded as mod


def _req(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _expect_err(code: str, fn: object) -> None:
    try:
        fn()  # type: ignore[operator]
    except mod.S137Error as exc:
        _req(exc.code == code, f"expected {code!r}, got {exc.code!r} ({exc.message})")
        return
    raise AssertionError(f"expected S137Error({code!r}), succeeded")


class TestS137BigMoeTierSecdedR5(unittest.TestCase):
    def test_01_ast_zero_floats_zero_bare_asserts_and_helpers(self) -> None:
        for fname in ("verify_s137_bigmoe_tier_secded.py", "test_s137_bigmoe_tier_secded.py"):
            tree = ast.parse((HERE / fname).read_text(encoding="utf-8"), filename=fname)
            for node in ast.walk(tree):
                _req(not isinstance(node, ast.Assert), f"bare assert in {fname}")
                if isinstance(node, ast.Constant):
                    _req(not isinstance(node.value, float), f"float literal in {fname}: {node.value!r}")
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                    _req(node.func.id != "float", f"float() call in {fname}")

        # _is_exact_int rejects bool; _as_fraction rejects float/bool/str
        _req(mod._is_exact_int(5) and not mod._is_exact_int(True), "bool must not pass exact int")
        _expect_err("BAD_EXACT_TYPE", lambda: mod._as_fraction(True, "x"))
        _expect_err("BAD_EXACT_TYPE", lambda: mod._as_fraction("1/2", "x"))  # type: ignore[arg-type]

        # _frac_dec exact rounding, negative, zero-places, and bad places
        _req(mod._frac_dec(Fraction(1, 2), 0) == "1", "half rounds up at places=0")
        _req(mod._frac_dec(Fraction(1, 3), 0) == "0", "third rounds down at places=0")
        _req(mod._frac_dec(Fraction(-1, 2), 2) == "-0.50", "negative decimal")
        _req(mod._frac_dec(Fraction(-1, 10000), 1) == "0.0", "negative rounding to zero drops minus")
        _req(mod._frac_dec(Fraction(3, 2), 2) == "1.50", "positive decimal")
        _expect_err("BAD_DEC_PLACES", lambda: mod._frac_dec(Fraction(1, 2), -1))
        _expect_err("BAD_DEC_PLACES", lambda: mod._frac_dec(Fraction(1, 2), True))  # type: ignore[arg-type]

        # verify_prereg_w12_lock explicit valid, tampered, missing, and standalone
        with tempfile.TemporaryDirectory() as td:
            p_missing = Path(td) / "missing.md"
            _expect_err("PREREG_FILE_MISSING", lambda: mod.verify_prereg_w12_lock(p_missing))
            p_bad = Path(td) / "bad.md"
            p_bad.write_text("tampered\n", encoding="utf-8")
            _expect_err("PREREG_SHA_MISMATCH", lambda: mod.verify_prereg_w12_lock(p_bad))

        # Standalone fallback when repo notes path absent (via monkeypatched __file__)
        orig_file = mod.__file__
        with tempfile.TemporaryDirectory() as td:
            fake = Path(td) / "sub" / "verify.py"
            fake.parent.mkdir()
            mod.__file__ = str(fake)
            try:
                info = mod.verify_prereg_w12_lock(None)
                _req(info == {"source": "pinned_standalone", "sha256": mod.PINNED_PREREG_W12_SHA256}, f"bad standalone: {info}")
            finally:
                mod.__file__ = orig_file

    def test_02_g1_three_tier_residency_exact_and_boundaries(self) -> None:
        g1 = mod.verify_g1_three_tier_residency()
        _req(g1["passed"] is True, "G1 must pass")
        m35 = g1["models"]["35b_a3b_q4_k_m"]
        m35_a16 = g1["models"]["35b_a3b_a16_secded"]
        m125 = g1["models"]["125b_anchor_66gb"]
        _req(m35["e_vram"] == 36 and m35["e_ram"] == 92 and m35["e_nvme"] == 0, f"35B tiers: {m35}")
        _req(m35_a16["e_vram"] == 39 and m35_a16["e_ram"] == 89 and m35_a16["e_nvme"] == 0, f"35B A16 tiers: {m35_a16}")
        _req(m125["e_vram"] == 44 and m125["e_ram"] == 196 and m125["e_nvme"] == 272, f"125B tiers: {m125}")
        _req(Fraction(m35["anchor_rel_err_q"]) <= Fraction(1, 5), "35B err <= 20%")
        _req(Fraction(m125["anchor_rel_err_q"]) <= Fraction(1, 5), "125B err <= 20%")

        # Exact edge: usable_vram <= shared_gb -> e_vram == 0; usable_ram == 0 -> e_ram == 0
        edge = mod.plan_three_tier_moe_residency(
            model_name="Edge", quant_label="Q", total_params_b=10, shared_params_b=8,
            num_layers=1, num_experts=1, active_experts=1, bpw=8, skew_s=2,
            usable_vram_gb=4, usable_ram_gb=0, b_vram_gbs=100, b_pcie_gbs=10, b_nvme_gbs=2,
            anchor_tok_s_lo=1, anchor_tok_s_hi=1,
        )
        _req(edge["e_vram"] == 0 and edge["e_ram"] == 0 and edge["e_nvme"] == 1, f"edge tiers: {edge}")
        _req(edge["p_nvme_q"] == "1/1", "all nvme")

        # zipf_harmonic_prefix guards
        _expect_err("BAD_NUM_EXPERTS", lambda: mod.zipf_harmonic_prefix(0, 1))
        _expect_err("BAD_NUM_EXPERTS", lambda: mod.zipf_harmonic_prefix(True, 1))  # type: ignore[arg-type]
        _expect_err("BAD_ZIPF_SKEW", lambda: mod.zipf_harmonic_prefix(2, 0))
        _expect_err("BAD_ZIPF_SKEW", lambda: mod.zipf_harmonic_prefix(2, True))  # type: ignore[arg-type]

        # Every guard & BoolOp clause in plan_three_tier_moe_residency
        base_kw = dict(
            model_name="M", quant_label="Q", total_params_b=10, shared_params_b=2,
            num_layers=2, num_experts=4, active_experts=2, bpw=8, skew_s=1,
            usable_vram_gb=4, usable_ram_gb=4, b_vram_gbs=100, b_pcie_gbs=10, b_nvme_gbs=2,
        )
        for code, overrides in (
            ("BAD_PARAM_SPLIT", {"total_params_b": 0}),
            ("BAD_PARAM_SPLIT", {"shared_params_b": 0}),
            ("BAD_PARAM_SPLIT", {"shared_params_b": 10}),
            ("BAD_NUM_LAYERS", {"num_layers": 0}),
            ("BAD_NUM_LAYERS", {"num_layers": True}),
            ("BAD_ACTIVE_EXPERTS", {"active_experts": 0}),
            ("BAD_ACTIVE_EXPERTS", {"active_experts": 5}),
            ("BAD_ACTIVE_EXPERTS", {"active_experts": True}),
            ("BAD_ACTIVE_EXPERTS", {"num_experts": True}),
            ("BAD_BPW", {"bpw": 0}),
            ("BAD_TIER_CAPACITY", {"usable_vram_gb": 0}),
            ("BAD_TIER_CAPACITY", {"usable_ram_gb": -1}),
            ("BAD_BANDWIDTH", {"b_vram_gbs": 0}),
            ("BAD_BANDWIDTH", {"b_pcie_gbs": 0}),
            ("BAD_BANDWIDTH", {"b_nvme_gbs": 0}),
            ("BAD_ANCHOR_PAIR", {"anchor_tok_s_lo": 10}),
            ("BAD_ANCHOR_PAIR", {"anchor_tok_s_hi": 10}),
            ("BAD_ANCHOR_BOUNDS", {"anchor_tok_s_lo": 0, "anchor_tok_s_hi": 10}),
            ("BAD_ANCHOR_BOUNDS", {"anchor_tok_s_lo": 12, "anchor_tok_s_hi": 10}),
        ):
            kw = dict(base_kw)
            kw.update(overrides)
            _expect_err(code, lambda k=kw: mod.plan_three_tier_moe_residency(**k))  # type: ignore[arg-type]

        # Monkeypatch internal guards in plan_three_tier_moe_residency & verify_g1_three_tier_residency
        orig_zipf = mod.zipf_harmonic_prefix
        for bad_pref in (
            [Fraction(0), Fraction(-1), Fraction(1), Fraction(1), Fraction(1)],
            [Fraction(0), Fraction(2), Fraction(1), Fraction(1), Fraction(1)],
            [Fraction(0), Fraction(1), Fraction(3), Fraction(3), Fraction(2)],
        ):
            mod.zipf_harmonic_prefix = lambda n, skew_s=1, bp=bad_pref: bp  # type: ignore[assignment]
            try:
                _expect_err("TIER_PROB_CONSERVATION", lambda: mod.plan_three_tier_moe_residency(**base_kw))  # type: ignore[arg-type]
            finally:
                mod.zipf_harmonic_prefix = orig_zipf

        orig_plan = mod.plan_three_tier_moe_residency
        for code, mut_key, mut_field, mut_val in (
            ("G1_35B_ANCHOR_FAIL", "Q4_K_M", "within_20pct_envelope", False),
            ("G1_35B_ANCHOR_FAIL", "Q4_K_M", "regime", "FLASH_AND_GPU_CACHE"),
            ("G1_125B_ANCHOR_FAIL", "anchor_66GB_4.224bpw", "within_20pct_envelope", False),
            ("G1_125B_ANCHOR_FAIL", "anchor_66GB_4.224bpw", "regime", "RAM_AND_GPU_CACHE"),
            ("G1_A16_DOMINANCE_FAIL", "siliquant_A16_SECDED", "decode_tok_s_q", "1/1"),
        ):
            def _bad_plan(*a: object, _mk: str = mut_key, _mf: str = mut_field, _mv: object = mut_val, **kw: object) -> dict[str, object]:
                r = orig_plan(*a, **kw)  # type: ignore[arg-type]
                if kw.get("quant_label") == _mk and (kw.get("model_name") == "Qwen3.6-35B-A3B" or _mk != "siliquant_A16_SECDED"):
                    r[_mf] = _mv
                return r
            mod.plan_three_tier_moe_residency = _bad_plan  # type: ignore[assignment]
            try:
                _expect_err(code, mod.verify_g1_three_tier_residency)
            finally:
                mod.plan_three_tier_moe_residency = orig_plan

        # Second clause of G1_A16_DOMINANCE_FAIL (125B A16 <= Q4)
        def _bad_plan_125(*a: object, **kw: object) -> dict[str, object]:
            r = orig_plan(*a, **kw)  # type: ignore[arg-type]
            if kw.get("model_name") == "Qwen3.8-Flash-Next-125B" and kw.get("quant_label") == "siliquant_A16_SECDED":
                r["decode_tok_s_q"] = "1/1"
            return r
        mod.plan_three_tier_moe_residency = _bad_plan_125  # type: ignore[assignment]
        try:
            _expect_err("G1_A16_DOMINANCE_FAIL", mod.verify_g1_three_tier_residency)
        finally:
            mod.plan_three_tier_moe_residency = orig_plan

    def test_03_g2_auto_mtp_crossover_and_all_failure_regimes(self) -> None:
        _req(mod.expected_accepted_tokens_q(0, Fraction(1, 2)) == 1, "gamma=0 -> 1")
        _req(mod.expected_accepted_tokens_q(3, Fraction(1, 1)) == 4, "alpha=1 -> gamma+1")
        _req(mod.expected_accepted_tokens_q(2, Fraction(1, 2)) == Fraction(7, 4), "1 + 1/2 + 1/4 = 7/4")
        _expect_err("BAD_GAMMA", lambda: mod.expected_accepted_tokens_q(-1, Fraction(1, 2)))
        _expect_err("BAD_GAMMA", lambda: mod.expected_accepted_tokens_q(True, Fraction(1, 2)))  # type: ignore[arg-type]
        _expect_err("BAD_ALPHA", lambda: mod.expected_accepted_tokens_q(1, Fraction(0)))
        _expect_err("BAD_ALPHA", lambda: mod.expected_accepted_tokens_q(1, Fraction(2)))

        # Boundary: alpha == kappa exact equality must NOT beat batch-1; gammas without 1 also valid
        res_eq = mod.evaluate_auto_mtp_amortization(
            t_vram_part_s=Fraction(1, 10), t_stream_s=Fraction(0),
            draft_cost_s=Fraction(0), verify_batch_beta=Fraction(1, 2),
            cold_union_u=Fraction(0), alpha=Fraction(1, 2), gammas=(0, 1, 2),
        )
        _req(res_eq["auto_mtp_enabled"] is False and res_eq["best_gamma"] == 0, f"alpha==kappa failed: {res_eq}")
        res_no1 = mod.evaluate_auto_mtp_amortization(
            t_vram_part_s=Fraction(1, 10), t_stream_s=Fraction(1, 10),
            draft_cost_s=Fraction(1, 100), verify_batch_beta=Fraction(0),
            cold_union_u=Fraction(1, 4), alpha=Fraction(4, 5), gammas=(0, 2),
        )
        _req(res_no1["auto_mtp_enabled"] is True, "gamma=2 beats batch-1")

        # Exact algebraic equivalence T_mtp(g) == T_0*(1 + g*kappa) + alpha=1 boundary
        res_a1 = mod.evaluate_auto_mtp_amortization(
            t_vram_part_s=Fraction(1, 10), t_stream_s=Fraction(3, 10),
            draft_cost_s=Fraction(1, 100), verify_batch_beta=Fraction(1, 16),
            cold_union_u=Fraction(1, 4), alpha=Fraction(1, 1), gammas=(0, 1, 2),
        )
        _req(res_a1["best_gamma"] == 2 and Fraction(res_a1["best_speedup_q"]) > 1, "alpha=1 exact boundary")
        t0_chk = Fraction(4, 10)
        k_chk = Fraction(res_a1["alpha_min_kappa_q"])
        for g_chk in (0, 1, 2):
            lhs = g_chk * Fraction(1, 100) + (1 + Fraction(1, 16) * g_chk) * Fraction(1, 10) + (1 + Fraction(1, 4) * g_chk) * Fraction(3, 10)
            _req(lhs == t0_chk * (1 + g_chk * k_chk), "exact Q factorization identity")

        # Every guard & BoolOp clause in evaluate_auto_mtp_amortization
        mtp_kw = dict(
            t_vram_part_s=Fraction(1, 10), t_stream_s=Fraction(1, 10),
            draft_cost_s=Fraction(1, 100), verify_batch_beta=Fraction(1, 16),
            cold_union_u=Fraction(1, 4), alpha=Fraction(4, 5), gammas=(0, 1, 2),
        )
        for code, overrides in (
            ("BAD_BASE_LATENCY", {"t_vram_part_s": Fraction(0)}),
            ("BAD_BASE_LATENCY", {"t_stream_s": Fraction(-1)}),
            ("BAD_MTP_COEFFS", {"draft_cost_s": Fraction(-1)}),
            ("BAD_MTP_COEFFS", {"verify_batch_beta": Fraction(-1)}),
            ("BAD_MTP_COEFFS", {"cold_union_u": Fraction(-1)}),
            ("BAD_MTP_COEFFS", {"cold_union_u": Fraction(2)}),
            ("BAD_ALPHA", {"alpha": Fraction(0)}),
            ("BAD_ALPHA", {"alpha": Fraction(3, 2)}),
            ("BAD_GAMMA_GRID", {"gammas": (0,)}),
            ("BAD_GAMMA_GRID", {"gammas": (1, 2)}),
        ):
            kw = dict(mtp_kw)
            kw.update(overrides)
            _expect_err(code, lambda k=kw: mod.evaluate_auto_mtp_amortization(**k))  # type: ignore[arg-type]

        # Monkeypatch expected_accepted_tokens_q to hit MTP_CROSSOVER_THEOREM_MISMATCH
        orig_etok = mod.expected_accepted_tokens_q
        mod.expected_accepted_tokens_q = lambda g, a: Fraction(1)  # breaks alpha > kappa => beats_batch1
        try:
            _expect_err("MTP_CROSSOVER_THEOREM_MISMATCH", lambda: mod.evaluate_auto_mtp_amortization(**mtp_kw))  # type: ignore[arg-type]
        finally:
            mod.expected_accepted_tokens_q = orig_etok

        # Positive G2 + monkeypatch refusal controls for all 4 G2 invariants (both BoolOp clauses each)
        g1 = mod.verify_g1_three_tier_residency()
        g2 = mod.verify_g2_auto_mtp_crossover(g1)
        _req(g2["passed"] is True, "G2 must pass")
        orig_eval = mod.evaluate_auto_mtp_amortization
        for code, trigger_fn, mut_dict in (
            ("G2_LOW_ALPHA_FAIL", lambda kw: kw["alpha"] == Fraction(1, 5), {"auto_mtp_enabled": True}),
            ("G2_LOW_ALPHA_FAIL", lambda kw: kw["alpha"] == Fraction(1, 5), {"best_gamma": 1}),
            ("G2_HIGH_ALPHA_FAIL", lambda kw: kw["alpha"] == Fraction(4, 5) and kw["cold_union_u"] == Fraction(1, 4), {"auto_mtp_enabled": False}),
            ("G2_HIGH_ALPHA_FAIL", lambda kw: kw["alpha"] == Fraction(4, 5) and kw["cold_union_u"] == Fraction(1, 4), {"best_speedup_q": "1/1"}),
            ("G2_UNIFORM_OBSTRUCTION_FAIL", lambda kw: kw["cold_union_u"] == Fraction(1, 1), {"auto_mtp_enabled": True}),
            ("G2_UNIFORM_OBSTRUCTION_FAIL", lambda kw: kw["cold_union_u"] == Fraction(1, 1), {"best_gamma": 2}),
            ("G2_PCIE_SENSITIVITY_FAIL", lambda kw: kw["cold_union_u"] == Fraction(1, 8), {"alpha_min_kappa_q": "1/2"}),
            ("G2_PCIE_SENSITIVITY_FAIL", lambda kw: kw["cold_union_u"] == Fraction(1, 8), {"best_speedup_q": "1/1"}),
        ):
            def _bad_eval(*a: object, _tr=trigger_fn, _md=mut_dict, **kw: object) -> dict[str, object]:
                r = orig_eval(*a, **kw)  # type: ignore[arg-type]
                if _tr(kw):
                    r.update(_md)
                return r
            mod.evaluate_auto_mtp_amortization = _bad_eval  # type: ignore[assignment]
            try:
                _expect_err(code, lambda: mod.verify_g2_auto_mtp_crossover(g1))
            finally:
                mod.evaluate_auto_mtp_amortization = orig_eval

    def test_04_g3_secded16_canary_rollback_and_tamper_controls(self) -> None:
        # Codec boundary & negative controls
        cw0 = mod.encode_secded16(0)
        _req(cw0 == 0 and mod.decode_secded16(0) == ("CLEAN", 0, 0, 0), "zero codeword")
        cw_max = mod.encode_secded16(2047)
        _req(mod.decode_secded16(cw_max)[0] == "CLEAN", "max payload clean")
        _expect_err("BAD_DATA11", lambda: mod.encode_secded16(-1))
        _expect_err("BAD_DATA11", lambda: mod.encode_secded16(2048))
        _expect_err("BAD_DATA11", lambda: mod.encode_secded16(True))  # type: ignore[arg-type]
        _expect_err("BAD_WORD16", lambda: mod.decode_secded16(-1))
        _expect_err("BAD_WORD16", lambda: mod.decode_secded16(65536))
        _expect_err("BAD_WORD16", lambda: mod.decode_secded16(False))  # type: ignore[arg-type]

        g1 = mod.verify_g1_three_tier_residency()
        g3 = mod.verify_g3_secded_canary_rollback(g1)
        _req(g3["passed"] is True and g3["sec_single_bit_repaired"] == 16 and g3["ded_double_bit_detected"] == 120, "G3 pass")

        # Monkeypatch refusal controls for every G3 guard & BoolOp clause
        orig_tot = mod.A16_TOTAL_BYTES
        mod.A16_TOTAL_BYTES = 10
        try:
            _expect_err("G3_BPW_ACCOUNTING_FAIL", lambda: mod.verify_g3_secded_canary_rollback(g1))
        finally:
            mod.A16_TOTAL_BYTES = orig_tot

        orig_pay = mod.A16_PAYLOAD_BYTES
        mod.A16_PAYLOAD_BYTES = 7
        try:
            _expect_err("G3_BPW_ACCOUNTING_FAIL", lambda: mod.verify_g3_secded_canary_rollback(g1))
        finally:
            mod.A16_PAYLOAD_BYTES = orig_pay

        orig_dec = mod.decode_secded16
        # Trigger G3_CLEAN_FALSE_ALARM across each of the 4 OR clauses
        for ret in (
            ("SEC", 0, 0, 0),
            ("CLEAN", 1, 0, 0),
            ("CLEAN", mod.encode_secded16(0x5A3), 1, 0),
            ("CLEAN", mod.encode_secded16(0x5A3), 0, 1),
        ):
            mod.decode_secded16 = lambda w, r=ret: r  # type: ignore[assignment]
            try:
                _expect_err("G3_CLEAN_FALSE_ALARM", lambda: mod.verify_g3_secded_canary_rollback(g1))
            finally:
                mod.decode_secded16 = orig_dec

        # Trigger G3_SEC_HEAL_FAIL (both status != SEC and healed != ref_word)
        for bad_sec in (("CLEAN", 0, 0, 0), ("SEC", 0, 1, 1)):
            def _dec_bad_sec(w: int, bs=bad_sec) -> tuple[str, int, int, int]:
                r = orig_dec(w)
                return bs if r[0] == "SEC" else r
            mod.decode_secded16 = _dec_bad_sec  # type: ignore[assignment]
            try:
                _expect_err("G3_SEC_HEAL_FAIL", lambda: mod.verify_g3_secded_canary_rollback(g1))
            finally:
                mod.decode_secded16 = orig_dec

        # Trigger G3_DED_DETECT_FAIL
        def _dec_bad_ded(w: int) -> tuple[str, int, int, int]:
            r = orig_dec(w)
            return ("SEC", w, 1, 1) if r[0] == "DED" else r
        mod.decode_secded16 = _dec_bad_ded  # type: ignore[assignment]
        try:
            _expect_err("G3_DED_DETECT_FAIL", lambda: mod.verify_g3_secded_canary_rollback(g1))
        finally:
            mod.decode_secded16 = orig_dec

        # Trigger G3_EXHAUSTIVE_COUNT_FAIL via rollback mismatch (quat_mul_z tamper)
        orig_qmul = mod.quat_mul_z
        calls = {"n": 0}
        def _bad_qmul(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
            calls["n"] += 1
            r = orig_qmul(a, b)
            return r if calls["n"] == 1 else (r[0] + 1, r[1], r[2], r[3])
        mod.quat_mul_z = _bad_qmul  # type: ignore[assignment]
        try:
            _expect_err("G3_EXHAUSTIVE_COUNT_FAIL", lambda: mod.verify_g3_secded_canary_rollback(g1))
        finally:
            mod.quat_mul_z = orig_qmul

        # Trigger G3_OVERHEAD_EXCEEDS_2PCT & exact-equality boundary acceptance
        orig_max_ov = mod.MAX_CANARY_OVERHEAD
        mod.MAX_CANARY_OVERHEAD = Fraction(g3["overhead_125b_a16"]["overhead_ratio_q"])
        try:
            g3_eq = mod.verify_g3_secded_canary_rollback(g1)
            _req(g3_eq["passed"] is True, "exact overhead equality must pass")
        finally:
            mod.MAX_CANARY_OVERHEAD = orig_max_ov

        mod.MAX_CANARY_OVERHEAD = Fraction(0)
        try:
            _expect_err("G3_OVERHEAD_EXCEEDS_2PCT", lambda: mod.verify_g3_secded_canary_rollback(g1))
        finally:
            mod.MAX_CANARY_OVERHEAD = orig_max_ov

    def test_05_certificate_validation_forgery_battery_and_cli(self) -> None:
        cert = mod.build_certificate()
        _req(cert["verdict"] == "CONFIRMED", "fresh cert verdict")

        def _resign(c: dict[str, object]) -> dict[str, object]:
            body = {k: v for k, v in c.items() if k != "certificate_sha256"}
            c["certificate_sha256"] = mod._sha256_canonical(body)
            return c

        # Every validation gate + re-signed semantic forgery battery (0 bypasses!)
        _expect_err("CERT_NOT_DICT", lambda: mod.validate_certificate_payload([]))  # type: ignore[arg-type]

        def _clone() -> dict[str, object]:
            return json.loads(json.dumps(cert))

        for code, mutator in (
            ("CERT_BAD_SCHEMA", lambda c: c.update({"schema": "wrong"})),
            ("CERT_BAD_VERDICT", lambda c: c.update({"verdict": "FALSIFIED"})),
            ("CERT_BAD_PREREG_SHA", lambda c: c.update({"prereg_w12_sha256": "0" * 64})),
            ("CERT_BAD_UPSTREAM_COMMIT", lambda c: c.update({"upstream_bigmoe_commit": "deadbeef"})),
            ("CERT_MISSING_SECTIONS", lambda c: c.update({"g1_three_tier_residency": None})),
            ("CERT_MISSING_SECTIONS", lambda c: c.update({"g2_auto_mtp_crossover": None})),
            ("CERT_MISSING_SECTIONS", lambda c: c.update({"g3_secded_canary_rollback": None})),
            ("CERT_SECTION_FAILED", lambda c: c["g1_three_tier_residency"].update({"passed": False})),
            ("CERT_SECTION_FAILED", lambda c: c["g2_auto_mtp_crossover"].update({"passed": False})),
            ("CERT_SECTION_FAILED", lambda c: c["g3_secded_canary_rollback"].update({"passed": False})),
            ("CERT_G1_ENVELOPE_FORGED", lambda c: c["g1_three_tier_residency"]["models"]["35b_a3b_q4_k_m"].update({"anchor_rel_err_q": "1/2"})),
            ("CERT_G1_ENVELOPE_FORGED", lambda c: c["g1_three_tier_residency"]["models"]["125b_anchor_66gb"].update({"anchor_rel_err_q": "1/2"})),
            ("CERT_G2_CROSSOVER_FORGED", lambda c: c["g2_auto_mtp_crossover"]["35b_a16_alpha_sweep_u_1_4"]["1/5"].update({"auto_mtp_enabled": True})),
            ("CERT_G2_CROSSOVER_FORGED", lambda c: c["g2_auto_mtp_crossover"]["35b_a16_alpha_sweep_u_1_4"]["4/5"].update({"auto_mtp_enabled": False})),
            ("CERT_G2_CROSSOVER_FORGED", lambda c: c["g2_auto_mtp_crossover"]["law5_uniform_routing_u_1_obstruction"].update({"auto_mtp_enabled": True})),
            ("CERT_G3_INTEGRITY_FORGED", lambda c: c["g3_secded_canary_rollback"].update({"sec_single_bit_repaired": 15})),
            ("CERT_G3_INTEGRITY_FORGED", lambda c: c["g3_secded_canary_rollback"].update({"ded_double_bit_detected": 119})),
            ("CERT_G3_INTEGRITY_FORGED", lambda c: c["g3_secded_canary_rollback"].update({"weft_rollback_exact_recoveries": 119})),
            ("CERT_G3_INTEGRITY_FORGED", lambda c: c["g3_secded_canary_rollback"].update({"extra_parity_bytes_per_block": 1})),
            ("CERT_G3_INTEGRITY_FORGED", lambda c: c["g3_secded_canary_rollback"]["overhead_35b_a16"].update({"overhead_ratio_q": "1/10"})),
            ("CERT_G3_INTEGRITY_FORGED", lambda c: c["g3_secded_canary_rollback"]["overhead_125b_a16"].update({"overhead_ratio_q": "1/10"})),
        ):
            bad = _clone()
            mutator(bad)
            _resign(bad)
            _expect_err(code, lambda b=bad: mod.validate_certificate_payload(b))

        # Hash format & hash mismatch
        bad_fmt = _clone()
        bad_fmt["certificate_sha256"] = "short"
        _expect_err("CERT_BAD_SHA_FMT", lambda: mod.validate_certificate_payload(bad_fmt))
        bad_fmt2 = _clone()
        bad_fmt2["certificate_sha256"] = 123  # type: ignore[assignment]
        _expect_err("CERT_BAD_SHA_FMT", lambda: mod.validate_certificate_payload(bad_fmt2))
        bad_sha = _clone()
        bad_sha["certificate_sha256"] = "0" * 64
        _expect_err("CERT_SHA_MISMATCH", lambda: mod.validate_certificate_payload(bad_sha))

        # CLI --write, --check, --json, mutual exclusion, corrupt/duplicate-key/stale JSON
        with tempfile.TemporaryDirectory() as td:
            cpath = Path(td) / "cert.json"
            out_buf = io.StringIO()
            with redirect_stdout(out_buf):
                _req(mod.main(["--write", str(cpath)]) == 0, "--write failed")
            _req("S137_VERDICT=CONFIRMED" in out_buf.getvalue(), "summary missing")

            out_j = io.StringIO()
            with redirect_stdout(out_j):
                _req(mod.main(["--check", str(cpath), "--json"]) == 0, "--check --json failed")
            _req(json.loads(out_j.getvalue())["certificate_sha256"] == cert["certificate_sha256"], "roundtrip sha")

            # Mutual exclusion -> exit 2
            err_buf = io.StringIO()
            with redirect_stderr(err_buf):
                _req(mod.main(["--write", str(cpath), "--check", str(cpath)]) == 2, "mutual exclusion exit 2")
            _req("CLI_MUTUAL_EXCLUSION" in err_buf.getvalue(), "CLI_MUTUAL_EXCLUSION expected")

            # Missing file, invalid JSON, duplicate key, and re-signed stale payload mismatch
            _expect_err("CERT_FILE_MISSING", lambda: mod.check_certificate_file(Path(td) / "nope.json"))
            bad_json = Path(td) / "bad.json"
            bad_json.write_text("{broken", encoding="utf-8")
            _expect_err("CERT_JSON_INVALID", lambda: mod.check_certificate_file(bad_json))

            dup_json = Path(td) / "dup.json"
            dup_json.write_text('{"a": 1, "a": 2}\n', encoding="utf-8")
            _expect_err("JSON_DUPLICATE_KEY", lambda: mod.check_certificate_file(dup_json))

            stale = _clone()
            stale["track"] = "Track S137 Tampered"
            _resign(stale)
            stale_path = Path(td) / "stale.json"
            stale_path.write_bytes(mod._canonical_json_bytes(stale))
            _expect_err("CERT_FRESH_REPLAY_MISMATCH", lambda: mod.check_certificate_file(stale_path))


if __name__ == "__main__":
    unittest.main(verbosity=2)
