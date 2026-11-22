#!/usr/bin/env python3
"""Exhaustive R5 mutation-killing unit test suite for AUDIT-090 warp-drive governance certifier.

Pure Python 3 stdlib unittest, ZERO bare asserts (safe under python3 -I -O -B -W error).
"""

from __future__ import annotations

import io
import json
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import warp_drive_governance_certifier as g


def _clean_slot(slot_id: int, banks: tuple[str, ...]) -> dict[str, object]:
    return {
        "id": slot_id,
        "is_processing": False,
        "recurrent_state_tainted": False,
        "ssm_state_tainted": False,
        "lattice_state_tainted": False,
        "lattice_layers_tainted": 0,
        "n_decoded": 0,
        "n_prompt_tokens_cache": 0,
        "active_lora_ids": [],
        "state_banks": {
            b: {
                "bank": b,
                "tainted": False,
                "active_lora_ids": [],
                "tokens_or_layers": 0,
            }
            for b in banks
        },
    }


class TestCoreHelpers(unittest.TestCase):
    def test_verify_no_floats_rejects_nested_floats(self) -> None:
        g.verify_no_floats({"a": [1, {"b": "ok"}, (2, True, None)]})
        for bad in (1.5, {"x": 0.0}, [1, 2.5], (0.1,)):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_no_floats(bad)
            self.assertEqual(ctx.exception.code, "ERR_FLOAT_FORBIDDEN")

    def test_canonical_sha256_is_deterministic(self) -> None:
        h1 = g.canonical_sha256({"b": 1, "a": 2})
        h2 = g.canonical_sha256({"a": 2, "b": 1})
        self.assertEqual(h1, h2)
        self.assertEqual(len(h1), 64)

    def test_expect_error_code_guards(self) -> None:
        def _raise_a() -> None:
            raise g.WarpGovernanceError("boom", code="ERR_A")

        res = g._expect_error_code(_raise_a, "ERR_A")
        self.assertTrue(res["blocked"])
        with self.assertRaises(g.WarpGovernanceError) as ctx1:
            g._expect_error_code(_raise_a, "ERR_B")
        self.assertEqual(ctx1.exception.code, "ERR_SELFCHECK")
        with self.assertRaises(g.WarpGovernanceError) as ctx2:
            g._expect_error_code(lambda: None, "ERR_A")
        self.assertEqual(ctx2.exception.code, "ERR_SELFCHECK")


class TestIssue22CerebrasModelEcho(unittest.TestCase):
    VALID_SHA = "a" * 64

    def test_exact_match_passes(self) -> None:
        res = g.verify_cerebras_served_model_strict("kimi-k3.1-pro", "kimi-k3.1-pro")
        self.assertEqual(
            res,
            {
                "requested_model": "kimi-k3.1-pro",
                "served_model": "kimi-k3.1-pro",
                "model_verified": True,
            },
        )

    def test_wrong_model_rejected_with_substitution_code(self) -> None:
        with self.assertRaises(g.WarpGovernanceError) as ctx:
            g.verify_cerebras_served_model_strict("kimi-k3.1-pro", "qwen-3.8-27b")
        self.assertEqual(ctx.exception.code, "ERR_CEREBRAS_MODEL_SUBSTITUTION")

    def test_omitted_model_rejected_by_default_and_flagged_when_optional(self) -> None:
        with self.assertRaises(g.WarpGovernanceError) as ctx:
            g.verify_cerebras_served_model_strict("kimi-k3.1-pro", None)
        self.assertEqual(ctx.exception.code, "ERR_CEREBRAS_MODEL_MISSING")
        opt = g.verify_cerebras_served_model_strict("kimi-k3.1-pro", None, require_served_model=False)
        self.assertFalse(opt["model_verified"])
        self.assertIsNone(opt["served_model"])

    def test_invalid_model_types_whitespace_length_and_ascii(self) -> None:
        for bad_req in (123, "", " kimi", "kimi\n", "a" * 129, "kimi\x7f"):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_cerebras_served_model_strict(bad_req, "kimi-k3.1-pro")
            self.assertEqual(ctx.exception.code, "ERR_CEREBRAS_SCHEMA")
        with self.assertRaises(g.WarpGovernanceError) as ctx:
            g.verify_cerebras_served_model_strict("kimi-k3.1-pro", "kimi-k3.1-pro", require_served_model=1)  # type: ignore[arg-type]
        self.assertEqual(ctx.exception.code, "ERR_CEREBRAS_SCHEMA")
        for bad_srv in (123, True, "", "   ", " kimi-k3.1-pro", "kimi-k3.1-pro\n", "a" * 129, "kimi\x1f"):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_cerebras_served_model_strict("kimi-k3.1-pro", bad_srv)
            self.assertEqual(ctx.exception.code, "ERR_CEREBRAS_MODEL_INVALID")
        # Exact boundary length 128 and ASCII bounds (32 and 126) pass
        boundary = "a" + " " + "~" + ("x" * 125)
        self.assertEqual(len(boundary), 128)
        ok = g.verify_cerebras_served_model_strict(boundary, boundary)
        self.assertTrue(ok["model_verified"])

    def test_envelope_valid_and_all_failure_modes(self) -> None:
        valid_payload = {
            "model": "kimi-k3.1-pro",
            "choices": [{"message": {"content": '{"rank":8}'}}],
            "usage": {"prompt_tokens": 10, "completion_tokens": 20, "total_tokens": 30},
        }
        out = g.evaluate_cerebras_response_envelope_strict(
            valid_payload,
            requested_model="kimi-k3.1-pro",
            call_kind="propose",
            prompt_sha256=self.VALID_SHA,
        )
        self.assertEqual(out["content"], '{"rank":8}')
        self.assertEqual(out["receipt"]["status"], "ok")
        self.assertEqual(out["receipt"]["total_tokens"], 30)

        # Bad call_kind and prompt_sha256
        with self.assertRaises(g.WarpGovernanceError):
            g.evaluate_cerebras_response_envelope_strict(
                valid_payload, requested_model="kimi-k3.1-pro", call_kind="other", prompt_sha256=self.VALID_SHA
            )
        with self.assertRaises(g.WarpGovernanceError):
            g.evaluate_cerebras_response_envelope_strict(
                valid_payload, requested_model="kimi-k3.1-pro", call_kind="propose", prompt_sha256="a" * 63
            )
        with self.assertRaises(g.WarpGovernanceError):
            g.evaluate_cerebras_response_envelope_strict(
                valid_payload, requested_model="kimi-k3.1-pro", call_kind="propose", prompt_sha256=self.VALID_SHA + "\n"
            )
        with self.assertRaises(g.WarpGovernanceError):
            g.evaluate_cerebras_response_envelope_strict(
                valid_payload, requested_model="kimi-k3.1-pro", call_kind="propose", prompt_sha256="0" * 64
            )

        # Non-object, bad choices, bad message, blank content
        for bad_env in (
            ["not", "dict"],
            {"model": "kimi-k3.1-pro", "choices": []},
            {"model": "kimi-k3.1-pro", "choices": [{}, {}]},
            {"model": "kimi-k3.1-pro", "choices": ["bad"]},
            {"model": "kimi-k3.1-pro", "choices": [{"message": "bad"}]},
            {"model": "kimi-k3.1-pro", "choices": [{"message": {"content": "   "}}]},
            {"model": "kimi-k3.1-pro", "choices": [{"message": {"content": 123}}]},
        ):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.evaluate_cerebras_response_envelope_strict(
                    bad_env,
                    requested_model="kimi-k3.1-pro",
                    call_kind="diagnose",
                    prompt_sha256=self.VALID_SHA,
                )
            self.assertEqual(ctx.exception.code, "ERR_CEREBRAS_SCHEMA")
            self.assertIsNotNone(ctx.exception.receipt)
            self.assertEqual(ctx.exception.receipt["status"], "error")  # type: ignore[index]

        # Invalid served_model (oversized or ANSI/NUL) must NOT leak into receipt['served_model']
        for bad_model in ("qwen-" + ("x" * 200), "qwen\x1b[31mevil\x00"):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.evaluate_cerebras_response_envelope_strict(
                    {"model": bad_model, "choices": [{"message": {"content": "ok"}}]},
                    requested_model="kimi-k3.1-pro",
                    call_kind="compare",
                    prompt_sha256=self.VALID_SHA,
                )
            self.assertEqual(ctx.exception.code, "ERR_CEREBRAS_MODEL_INVALID")
            self.assertIsNone(ctx.exception.receipt["served_model"])  # type: ignore[index]

        with self.assertRaises(g.WarpGovernanceError) as ctx:
            g.evaluate_cerebras_response_envelope_strict(
                {"model": "qwen-3.8-27b", "choices": [{"message": {"content": "ok"}}]},
                requested_model="kimi-k3.1-pro",
                call_kind="compare",
                prompt_sha256=self.VALID_SHA,
            )
        self.assertEqual(ctx.exception.code, "ERR_CEREBRAS_MODEL_SUBSTITUTION")
        self.assertEqual(ctx.exception.receipt["served_model"], "qwen-3.8-27b")  # type: ignore[index]
        self.assertEqual(ctx.exception.receipt["error_code"], "ERR_CEREBRAS_MODEL_SUBSTITUTION")  # type: ignore[index]

        # Usage edge cases: non-dict, negative/bool tokens, total < prompt + completion (all must attach error receipt!)
        for bad_usage in (
            "bad",
            {"prompt_tokens": -1},
            {"prompt_tokens": True},
            {"completion_tokens": -1},
            {"total_tokens": -1},
            {"prompt_tokens": 10, "total_tokens": 5},
            {"prompt_tokens": 10, "completion_tokens": 20, "total_tokens": 29},
        ):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.evaluate_cerebras_response_envelope_strict(
                    {
                        "model": "kimi-k3.1-pro",
                        "choices": [{"message": {"content": "ok"}}],
                        "usage": bad_usage,
                    },
                    requested_model="kimi-k3.1-pro",
                    call_kind="propose",
                    prompt_sha256=self.VALID_SHA,
                )
            self.assertEqual(ctx.exception.code, "ERR_CEREBRAS_SCHEMA")
            self.assertIsNotNone(ctx.exception.receipt)
            self.assertEqual(ctx.exception.receipt["status"], "error")  # type: ignore[index]


class TestWDSB01To04Closures(unittest.TestCase):
    VALID_ZONE = "sha256:" + ("c" * 64)

    def test_wdsb02_state_bank_status_strict(self) -> None:
        ok = g.validate_state_bank_status_strict(
            {
                "bank": g.STATE_BANK_KV,
                "tainted": False,
                "active_lora_ids": [],
                "tokens_or_layers": 0,
                "capability_tag": 255,
                "zone_manifest_id": self.VALID_ZONE,
            }
        )
        self.assertTrue(ok["is_clean"])
        dirty_lora = g.validate_state_bank_status_strict(
            {"bank": g.STATE_BANK_SSM, "tainted": False, "active_lora_ids": [0], "tokens_or_layers": 0}
        )
        self.assertFalse(dirty_lora["is_clean"])
        dirty_tok = g.validate_state_bank_status_strict(
            {"bank": g.STATE_BANK_LATTICE, "tainted": False, "active_lora_ids": [], "tokens_or_layers": 1}
        )
        self.assertFalse(dirty_tok["is_clean"])

        for bad in (
            "not-a-dict",
            {"bank": "bogus", "tainted": False, "active_lora_ids": [], "tokens_or_layers": 0},
            {"bank": g.STATE_BANK_KV, "tainted": 0, "active_lora_ids": [], "tokens_or_layers": 0},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": "bad", "tokens_or_layers": 0},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": {0}, "tokens_or_layers": 0},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [True], "tokens_or_layers": 0},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [-1], "tokens_or_layers": 0},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [1, 1], "tokens_or_layers": 0},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [], "tokens_or_layers": False},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [], "tokens_or_layers": -1},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [], "tokens_or_layers": 0, "capability_tag": 256},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [], "tokens_or_layers": 0, "capability_tag": -1},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [], "tokens_or_layers": 0, "zone_manifest_id": "bad"},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [], "tokens_or_layers": 0, "zone_manifest_id": self.VALID_ZONE + "\n"},
            {"bank": g.STATE_BANK_KV, "tainted": False, "active_lora_ids": [], "tokens_or_layers": 0, "zone_manifest_id": "sha256:" + ("0" * 64)},
        ):
            with self.assertRaises(g.WarpGovernanceError):
                g.validate_state_bank_status_strict(bad)  # type: ignore[arg-type]

    def test_wdsb02_bank_flush_receipt_strict(self) -> None:
        ok_clean = g.validate_bank_flush_receipt_strict(
            {
                "slot_id": 0,
                "banks_requested": [g.STATE_BANK_KV, g.STATE_BANK_SSM],
                "banks_confirmed": [g.STATE_BANK_KV, g.STATE_BANK_SSM],
                "zone_manifest_id": self.VALID_ZONE,
                "verified_clean": True,
            }
        )
        self.assertTrue(ok_clean["verified_clean"])
        ok_unclean = g.validate_bank_flush_receipt_strict(
            {
                "slot_id": 1,
                "banks_requested": [g.STATE_BANK_KV],
                "banks_confirmed": [],
                "zone_manifest_id": None,
                "verified_clean": False,
            }
        )
        self.assertFalse(ok_unclean["verified_clean"])

        for bad in (
            "not-a-dict",
            {"slot_id": -1, "banks_requested": [g.STATE_BANK_KV], "banks_confirmed": [g.STATE_BANK_KV], "verified_clean": True},
            {"slot_id": True, "banks_requested": [g.STATE_BANK_KV], "banks_confirmed": [g.STATE_BANK_KV], "verified_clean": True},
            {"slot_id": 0, "banks_requested": [], "banks_confirmed": [], "verified_clean": False},
            {"slot_id": 0, "banks_requested": "kv_cache", "banks_confirmed": [], "verified_clean": False},
            {"slot_id": 0, "banks_requested": {g.STATE_BANK_KV}, "banks_confirmed": [g.STATE_BANK_KV], "verified_clean": True},
            {"slot_id": 0, "banks_requested": [g.STATE_BANK_KV, g.STATE_BANK_KV], "banks_confirmed": [g.STATE_BANK_KV], "verified_clean": True},
            {"slot_id": 0, "banks_requested": [g.STATE_BANK_KV], "banks_confirmed": [g.STATE_BANK_KV, g.STATE_BANK_SSM], "verified_clean": True},
            {"slot_id": 0, "banks_requested": [g.STATE_BANK_KV, g.STATE_BANK_SSM], "banks_confirmed": [g.STATE_BANK_KV], "verified_clean": True},
            {"slot_id": 0, "banks_requested": [g.STATE_BANK_KV], "banks_confirmed": [g.STATE_BANK_KV], "verified_clean": 1},
            {"slot_id": 0, "banks_requested": ["unknown"], "banks_confirmed": [], "verified_clean": False},
        ):
            with self.assertRaises(g.WarpGovernanceError):
                g.validate_bank_flush_receipt_strict(bad)  # type: ignore[arg-type]

    def test_wdsb03_checkpoint_lattice_strict(self) -> None:
        kv = g.validate_checkpoint_lattice_strict(
            has_ssm_recurrent=False, has_horizontal_lattice=False, lattice_layers=0, lattice_width=0
        )
        self.assertEqual(kv["required_state_banks"], [g.STATE_BANK_KV])
        full = g.validate_checkpoint_lattice_strict(
            has_ssm_recurrent=True, has_horizontal_lattice=True, lattice_layers=1, lattice_width=1
        )
        self.assertEqual(full["required_state_banks"], list(g.ALL_STATE_BANKS))

        for kw in (
            {"has_ssm_recurrent": 0, "has_horizontal_lattice": False, "lattice_layers": 0, "lattice_width": 0},
            {"has_ssm_recurrent": False, "has_horizontal_lattice": 1, "lattice_layers": 1, "lattice_width": 1},
            {"has_ssm_recurrent": False, "has_horizontal_lattice": True, "lattice_layers": 0, "lattice_width": 4},
            {"has_ssm_recurrent": False, "has_horizontal_lattice": True, "lattice_layers": 4, "lattice_width": 0},
            {"has_ssm_recurrent": False, "has_horizontal_lattice": False, "lattice_layers": 1, "lattice_width": 0},
            {"has_ssm_recurrent": False, "has_horizontal_lattice": False, "lattice_layers": 0, "lattice_width": 1},
            {"has_ssm_recurrent": False, "has_horizontal_lattice": True, "lattice_layers": -1, "lattice_width": 4},
        ):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.validate_checkpoint_lattice_strict(**kw)
            self.assertEqual(ctx.exception.code, "ERR_CHECKPOINT_MISMATCH")

    def test_wdsb01_slot_flush_strict_and_all_failure_modes(self) -> None:
        banks = (g.STATE_BANK_KV, g.STATE_BANK_SSM, g.STATE_BANK_LATTICE)
        ok = g.verify_slot_flush_strict(
            banks,
            [1, 0],
            {0: {"banks_flushed": list(banks)}, 1: {"banks_flushed": list(banks)}},
            [_clean_slot(0, banks), _clean_slot(1, banks)],
            zone_manifest_id=self.VALID_ZONE,
        )
        self.assertEqual(ok["flushed_slot_ids"], [0, 1])
        self.assertFalse(ok["implicit_kv_compat_used"])

        # Explicit opt-in legacy KV-only omitted banks_flushed
        leg = g.verify_slot_flush_strict(
            (g.STATE_BANK_KV,),
            [0],
            {0: {"status": "ok"}},
            [_clean_slot(0, (g.STATE_BANK_KV,))],
            allow_legacy_implicit_kv_flush=True,
        )
        self.assertTrue(leg["implicit_kv_compat_used"])

        # Legacy flag must NOT bypass explicit empty banks_flushed or SSM/lattice!
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict(
                (g.STATE_BANK_KV,),
                [0],
                {0: {"banks_flushed": []}},
                [_clean_slot(0, (g.STATE_BANK_KV,))],
                allow_legacy_implicit_kv_flush=True,
            )
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict(
                (g.STATE_BANK_KV, g.STATE_BANK_SSM),
                [0],
                {0: {"status": "ok"}},
                [_clean_slot(0, (g.STATE_BANK_KV, g.STATE_BANK_SSM))],
                allow_legacy_implicit_kv_flush=True,
            )

        # Missing kv_cache in required_banks, empty/duplicate pre_slot_ids, non-mapping erase_responses, missing slot resp
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict((g.STATE_BANK_SSM,), [0], {0: {"banks_flushed": [g.STATE_BANK_SSM]}}, [_clean_slot(0, (g.STATE_BANK_SSM,))])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict((g.STATE_BANK_KV,), [], {}, [])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict((g.STATE_BANK_KV,), [0, 0], {0: {"banks_flushed": [g.STATE_BANK_KV]}}, [_clean_slot(0, (g.STATE_BANK_KV,))])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict((g.STATE_BANK_KV,), [0], [], [_clean_slot(0, (g.STATE_BANK_KV,))])  # type: ignore[arg-type]
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict((g.STATE_BANK_KV,), [0], {}, [_clean_slot(0, (g.STATE_BANK_KV,))])

        # Partial lattice erase must raise ERR_LATTICE_FLUSH_FAILED immediately on missing bank check
        with self.assertRaises(g.WarpGovernanceError) as ctx_lat_miss:
            g.verify_slot_flush_strict(
                (g.STATE_BANK_KV, g.STATE_BANK_LATTICE),
                [0],
                {0: {"banks_flushed": [g.STATE_BANK_KV]}},
                [_clean_slot(0, (g.STATE_BANK_KV, g.STATE_BANK_LATTICE))],
            )
        self.assertEqual(ctx_lat_miss.exception.code, "ERR_LATTICE_FLUSH_FAILED")

        # Post-slot structural errors: non-sequence (incl. generator), non-mapping, duplicate id, missing/extra slot id
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict(
                (g.STATE_BANK_KV,),
                [0],
                {0: {"banks_flushed": [g.STATE_BANK_KV]}},
                (s for s in [_clean_slot(0, (g.STATE_BANK_KV,))]),  # type: ignore[arg-type]
            )
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict((g.STATE_BANK_KV,), [0], {0: {"banks_flushed": [g.STATE_BANK_KV]}}, "bad")  # type: ignore[arg-type]
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict((g.STATE_BANK_KV,), [0], {0: {"banks_flushed": [g.STATE_BANK_KV]}}, ["bad"])  # type: ignore[list-item]
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict((g.STATE_BANK_KV,), [0], {0: {"banks_flushed": [g.STATE_BANK_KV]}}, [_clean_slot(0, (g.STATE_BANK_KV,)), _clean_slot(0, (g.STATE_BANK_KV,))])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_slot_flush_strict((g.STATE_BANK_KV,), [0], {0: {"banks_flushed": [g.STATE_BANK_KV]}}, [_clean_slot(1, (g.STATE_BANK_KV,))])

        # Every single post-erase residual-taint guard isolated
        def _mut_slot(**overrides: object) -> dict[str, object]:
            s = _clean_slot(0, banks)
            s.update(overrides)
            return s

        dirty_cases = [
            _mut_slot(is_processing=True),
            _mut_slot(recurrent_state_tainted=True),
            _mut_slot(ssm_state_tainted=True),
            _mut_slot(lattice_state_tainted=True),
            _mut_slot(lattice_layers_tainted=1),
            _mut_slot(n_decoded=1),
            _mut_slot(n_prompt_tokens_cache=1),
            _mut_slot(active_lora_ids=[0]),
            _mut_slot(active_lora_ids="bad"),
            _mut_slot(state_banks="bad"),
        ]
        # Missing one required bank in state_banks
        s_miss = _clean_slot(0, banks)
        del s_miss["state_banks"][g.STATE_BANK_SSM]  # type: ignore[index]
        dirty_cases.append(s_miss)
        # Mismatched bank label inside state_banks[key]
        s_mismatch = _clean_slot(0, banks)
        s_mismatch["state_banks"][g.STATE_BANK_SSM]["bank"] = g.STATE_BANK_KV  # type: ignore[index]
        dirty_cases.append(s_mismatch)
        # Dirty bank entry (is_clean == False)
        s_dirty_bank = _clean_slot(0, banks)
        s_dirty_bank["state_banks"][g.STATE_BANK_KV]["tainted"] = True  # type: ignore[index]
        dirty_cases.append(s_dirty_bank)

        for bad_slot in dirty_cases:
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_slot_flush_strict(
                    banks,
                    [0],
                    {0: {"banks_flushed": list(banks)}},
                    [bad_slot],
                )
            self.assertEqual(ctx.exception.code, "ERR_LATTICE_FLUSH_FAILED")

    def test_wdsb04_canary_isolation_strict(self) -> None:
        banks = (g.STATE_BANK_KV, g.STATE_BANK_LATTICE)
        ok = g.verify_canary_slot_isolation_strict(
            banks,
            [0],
            {0: {"banks_flushed": list(banks)}},
            [_clean_slot(0, banks)],
            {0: {"banks_flushed": list(banks)}},
            [_clean_slot(0, banks)],
        )
        self.assertTrue(ok["pre_run_clean"])
        self.assertTrue(ok["post_run_clean"])
        self.assertTrue(ok["canary_slot_flushed"])
        # Post-run taint rejected even if pre-run was clean
        dirty_post = _clean_slot(0, banks)
        dirty_post["lattice_state_tainted"] = True
        with self.assertRaises(g.WarpGovernanceError) as ctx:
            g.verify_canary_slot_isolation_strict(
                banks,
                [0],
                {0: {"banks_flushed": list(banks)}},
                [_clean_slot(0, banks)],
                {0: {"banks_flushed": list(banks)}},
                [dirty_post],
            )
        self.assertEqual(ctx.exception.code, "ERR_LATTICE_FLUSH_FAILED")


class TestMergePlanAndCertificate(unittest.TestCase):
    def test_merge_plan_guards(self) -> None:
        res = g.verify_merge_plan_strict(g.PINNED_OPEN_PRS, g.RECOMMENDED_MERGE_ORDER)
        self.assertEqual(res["total_prs"], 9)
        self.assertEqual(res["gha_workflow_files_total"], 0)

        # Empty, non-mapping, zero/dup PR, bad SHA, GHA workflow violation, bad deps
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([], [])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict(["bad"], [1])  # type: ignore[list-item]
        base_pr = {"pr": 1, "sha": "a" * 40, "gha_files": 0, "depends_on_prs": []}
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([{**base_pr, "pr": 0}], [0])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([base_pr, base_pr], [1, 1])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([{**base_pr, "sha": "not-sha"}], [1])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([{**base_pr, "sha": ("a" * 40) + "\n"}], [1])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([{**base_pr, "sha": "0" * 40}], [1])
        with self.assertRaises(g.WarpGovernanceError) as ctx:
            g.verify_merge_plan_strict([{**base_pr, "gha_files": 1}], [1])
        self.assertEqual(ctx.exception.code, "ERR_GHA_WORKFLOW_FORBIDDEN")
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([{**base_pr, "depends_on_prs": "bad"}], [1])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([base_pr, {**base_pr, "pr": 2, "depends_on_prs": {1}}], [1, 2])
        with self.assertRaises(g.WarpGovernanceError) as ctx_self:
            g.verify_merge_plan_strict([{**base_pr, "depends_on_prs": [1]}], [1])
        self.assertEqual(ctx_self.exception.code, "ERR_MERGE_ORDER_VIOLATION")
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([base_pr], [])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([base_pr], [99])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([base_pr, {**base_pr, "pr": 2}], [1, 1])
        with self.assertRaises(g.WarpGovernanceError):
            g.verify_merge_plan_strict([{**base_pr, "depends_on_prs": [99]}], [1])
        # Out-of-order prerequisite (PR 10 before PR 8)
        bad_order = list(g.RECOMMENDED_MERGE_ORDER)
        i8, i10 = bad_order.index(8), bad_order.index(10)
        bad_order[i8], bad_order[i10] = bad_order[i10], bad_order[i8]
        with self.assertRaises(g.WarpGovernanceError) as ctx:
            g.verify_merge_plan_strict(g.PINNED_OPEN_PRS, bad_order)
        self.assertEqual(ctx.exception.code, "ERR_MERGE_ORDER_VIOLATION")

    def test_self_verification_and_cli_standalone(self) -> None:
        cert = g.build_certificate(standalone=True)
        self.assertEqual(cert["open_prs_audited"], 9)
        self.assertEqual(cert["github_writes_performed"], 0)
        self.assertEqual(cert["new_gha_workflows_added"], 0)
        g.verify_no_floats(cert)
        buf_json = io.StringIO()
        with redirect_stdout(buf_json):
            rc1 = g.main(["--standalone", "--json"])
        self.assertEqual(rc1, 0)
        parsed = json.loads(buf_json.getvalue())
        self.assertEqual(parsed["canonical_sha256"], cert["canonical_sha256"])
        buf_txt = io.StringIO()
        with redirect_stdout(buf_txt):
            rc2 = g.main(["--standalone"])
        self.assertEqual(rc2, 0)
        self.assertIn("AUDIT-090 PASS", buf_txt.getvalue())

    def test_live_repo_anchor_guards_via_mock_and_real_mirror(self) -> None:
        # Exercise every fail-closed branch in verify_live_warp_drive_repo deterministically
        fake_dir = Path("/nonexistent-warp-drive")
        with mock.patch.object(g, "_git_out", return_value=(1, "")):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_live_warp_drive_repo(fake_dir)
            self.assertEqual(ctx.exception.code, "ERR_LIVE_ANCHOR_MISMATCH")

        def _seq_git(responses: list[tuple[int, str]]):
            it = iter(responses)
            return lambda _d, *_a: next(it)

        with mock.patch.object(g, "_git_out", side_effect=_seq_git([(0, g.PINNED_MAIN_SHA), (0, " M foo.py")])):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_live_warp_drive_repo(fake_dir)
            self.assertEqual(ctx.exception.code, "ERR_LIVE_REPO_DIRTY")

        with mock.patch.object(g, "_git_out", side_effect=_seq_git([(0, g.PINNED_MAIN_SHA), (0, ""), (0, "0" * 40)])):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_live_warp_drive_repo(fake_dir)
            self.assertEqual(ctx.exception.code, "ERR_LIVE_ANCHOR_MISMATCH")

        pr8 = g.PINNED_OPEN_PRS[0]
        with mock.patch.object(
            g, "_git_out", side_effect=_seq_git([(0, g.PINNED_MAIN_SHA), (0, ""), (0, pr8["sha"]), (0, "0" * 40)])
        ):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_live_warp_drive_repo(fake_dir)
            self.assertEqual(ctx.exception.code, "ERR_LIVE_ANCHOR_MISMATCH")

        twelve_files = "\n".join(f"f{i}.py" for i in range(12))
        with mock.patch.object(
            g,
            "_git_out",
            side_effect=_seq_git([(0, g.PINNED_MAIN_SHA), (0, ""), (0, pr8["sha"]), (0, pr8["merge_base"]), (1, twelve_files)]),
        ):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_live_warp_drive_repo(fake_dir)
            self.assertEqual(ctx.exception.code, "ERR_LIVE_ANCHOR_MISMATCH")

        with mock.patch.object(
            g,
            "_git_out",
            side_effect=_seq_git([(0, g.PINNED_MAIN_SHA), (0, ""), (0, pr8["sha"]), (0, pr8["merge_base"]), (0, "only_one.py")]),
        ):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_live_warp_drive_repo(fake_dir)
            self.assertEqual(ctx.exception.code, "ERR_LIVE_ANCHOR_MISMATCH")

        gha_12 = "\n".join([".github/workflows/ci.yml"] + [f"f{i}.py" for i in range(11)])
        with mock.patch.object(
            g,
            "_git_out",
            side_effect=_seq_git([(0, g.PINNED_MAIN_SHA), (0, ""), (0, pr8["sha"]), (0, pr8["merge_base"]), (0, gha_12)]),
        ):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_live_warp_drive_repo(fake_dir)
            self.assertEqual(ctx.exception.code, "ERR_GHA_WORKFLOW_FORBIDDEN")

        # Exercise ancestry fail & main-since diff fail
        good_calls: list[tuple[int, str]] = [(0, g.PINNED_MAIN_SHA), (0, "")]
        for spec in g.PINNED_OPEN_PRS:
            files = [f"pr{spec['pr']}_file_{i}.py" for i in range(spec["file_count"])]
            good_calls.extend([(0, spec["sha"]), (0, spec["merge_base"]), (0, "\n".join(files))])
        with mock.patch.object(g, "_git_out", side_effect=_seq_git(good_calls + [(1, "")])):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_live_warp_drive_repo(fake_dir)
            self.assertEqual(ctx.exception.code, "ERR_LIVE_ANCHOR_MISMATCH")

        with mock.patch.object(g, "_git_out", side_effect=_seq_git(good_calls + [(0, ""), (1, "")])):
            with self.assertRaises(g.WarpGovernanceError) as ctx:
                g.verify_live_warp_drive_repo(fake_dir)
            self.assertEqual(ctx.exception.code, "ERR_LIVE_ANCHOR_MISMATCH")

        # If sibling ../warp-drive-live mirror is present, verify live anchor matches exact pinned SHAs!
        live_mirror = Path(__file__).resolve().parent.parent / "warp-drive-live"
        if (live_mirror / ".git").exists():
            live_cert = g.build_certificate(standalone=False, live_repo_dir=live_mirror)
            anc = live_cert["live_repo_anchor"]
            self.assertEqual(anc["prs_verified"], 9)
            self.assertTrue(anc["pr8_is_ancestor_of_pr10"])
            self.assertEqual(len(anc["pairwise_overlaps"]), 1)
            self.assertEqual(anc["pairwise_overlaps"][0]["pair"], [8, 10])
            self.assertEqual(anc["pr10_main_conflict_files"], ["src/warp_modeld/__init__.py", "src/warp_modeld/errors.py"])


if __name__ == "__main__":
    unittest.main()
