#!/usr/bin/env python3
"""Tests for verify_hf_consumer_gate: all 10 rules, all 3 LPI-225 tiers, and the
two W18 regression repos (Gemma-3-27B F16-as-4.5bpw GGUF and Muse-Glimmer dyadic
custom BF16-expanding loader).

Zero bare ``assert`` statements: unittest assertion methods only.
Run: python3 -I -B scripts/test_verify_hf_consumer_gate.py
"""

from __future__ import annotations

import copy
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import verify_hf_consumer_gate as gate  # noqa: E402


def failed_rules(record: dict) -> list[str]:
    _tier, results = gate.evaluate(record)
    return sorted(name for name, (ok, _msg) in results.items() if not ok)


def tier_of(record: dict) -> str:
    tier, _results = gate.evaluate(record)
    return tier


class RuleTests(unittest.TestCase):
    """Each of R1..R10 + hygiene must fail closed on a violated clean record."""

    def setUp(self) -> None:
        self.clean = gate._clean_record()

    def test_clean_flagship_passes_all(self) -> None:
        self.assertEqual(tier_of(self.clean), "flagship")
        self.assertEqual(failed_rules(self.clean), [])

    def test_r1_false_bpw_claim_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["bpw"] = 2.0
        self.assertIn("R1", failed_rules(rec))

    def test_r1_unparseable_params_fails_closed(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["params"] = "lots"
        self.assertIn("R1", failed_rules(rec))

    def test_r2_sub16_label_on_f16_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["files"] = [{"name": "m.gguf", "size_bytes": 52741000000, "dtype": "F16"}]
        rec["repo"] = "x/Y-4.5bpw-GGUF"
        self.assertIn("R2", failed_rules(rec))

    def test_r2_missing_wide_label_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["files"] = [{"name": "m.gguf", "size_bytes": 52741000000, "dtype": "BF16"}]
        self.assertIn("R2", failed_rules(rec))

    def test_r3_download_equals_vram_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["card"] = rec["card"] + " Download size equals VRAM usage."
        self.assertIn("R3", failed_rules(rec))

    def test_r3_missing_peak_details_fails_closed(self) -> None:
        rec = copy.deepcopy(self.clean)
        del rec["claims"]["peak_hardware"]
        self.assertIn("R3", failed_rules(rec))

    def test_r4_tier_claim_without_fit_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["consumer_tiers_gb"] = [8]
        self.assertIn("R4", failed_rules(rec))

    def test_r4_tier_claim_without_peak_fails_closed(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["consumer_tiers_gb"] = [24]
        del rec["claims"]["peak_memory_gb"]
        self.assertIn("R4", failed_rules(rec))

    def test_r5_missing_research_only_prefix_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["peak_memory_gb"] = 80.37
        self.assertIn("R5", failed_rules(rec))

    def test_r5_bf16_expanding_loader_needs_prefix(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["loader_expands_bf16"] = True
        self.assertIn("R5", failed_rules(rec))

    def test_r6_custom_loader_in_dropin_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["stock_command"] = None
        rec["card"] = rec["card"] + " cathedral.py required."
        self.assertIn("R6", failed_rules(rec))

    def test_r7_custom_arch_without_evidence_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["runtime_stock"] = False
        rec["claims"]["runtime_support_url"] = None
        self.assertIn("R7", failed_rules(rec))

    def test_r7_custom_runtime_first_line_passes(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["runtime_stock"] = False
        rec["claims"]["runtime_support_url"] = None
        rec["title"] = "CUSTOM RUNTIME: Glimmer dyadic"
        self.assertNotIn("R7", failed_rules(rec))

    def test_r8_comparison_without_hash_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["comparisons"] = [{"claim": "beats Q4", "baseline_repo": "x/y"}]
        self.assertIn("R8", failed_rules(rec))

    def test_r9_quality_claim_without_seed_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["quality_claims"] = [
            {"claim": "better", "metric": "KL", "dataset": "mmlu", "n": 100, "ci": "95% CI"}
        ]
        self.assertIn("R9", failed_rules(rec))

    def test_r9_ppl_only_at_positive_kl_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["quality_claims"] = [
            {"claim": "better ppl", "metric": "PPL", "dataset": "wiki", "n": 10,
             "seed": 1, "ci": "95% CI", "kl_ratio": 0.5}
        ]
        self.assertIn("R9", failed_rules(rec))

    def test_r10_sibling_size_mismatch_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["siblings"]["files"][0]["size"] = 1
        self.assertIn("R10", failed_rules(rec))

    def test_r10_license_mismatch_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["claims"]["license"] = "mit"
        self.assertIn("R10", failed_rules(rec))

    def test_r10_header_params_mismatch_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["header_params"] = 123
        self.assertIn("R10", failed_rules(rec))

    def test_hygiene_internal_id_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["card"] = rec["card"] + " See LPI-225."
        self.assertIn("HYG", failed_rules(rec))

    def test_hygiene_home_path_fails(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["card"] = rec["card"] + " See [REDACTED_SECRET:unix_home_path]/notes."
        self.assertIn("HYG", failed_rules(rec))


class TierTests(unittest.TestCase):
    """LPI-225 3-tier policy: flagship / research-iteration / archived-research."""

    def setUp(self) -> None:
        self.clean = gate._clean_record()

    def test_default_tier_is_flagship(self) -> None:
        self.assertEqual(tier_of(self.clean), "flagship")

    def test_research_iteration_exempt_from_dropin_rules(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["tier"] = "research-iteration"
        rec["tags"] = ["research-iteration"]
        rec["card"] = "Research iteration only; not a drop-in.\n" + rec["card"]
        rec["claims"]["consumer_tiers_gb"] = [8]
        rec["claims"]["stock_command"] = None
        rec["claims"]["runtime_stock"] = False
        rec["claims"]["runtime_support_url"] = None
        self.assertEqual(tier_of(rec), "research-iteration")
        self.assertEqual(failed_rules(rec), [])

    def test_research_iteration_requires_tag(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["tier"] = "research-iteration"
        rec["tags"] = []
        rec["card"] = "Research iteration only; not a drop-in.\n" + rec["card"]
        self.assertIn("TIER-TAG", failed_rules(rec))

    def test_research_iteration_requires_note(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["tier"] = "research-iteration"
        rec["tags"] = ["research-iteration"]
        self.assertIn("TIER-NOTE", failed_rules(rec))

    def test_research_iteration_still_enforces_r1(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["tier"] = "research-iteration"
        rec["tags"] = ["research-iteration"]
        rec["card"] = "Research iteration only; not a drop-in.\n" + rec["card"]
        rec["claims"]["bpw"] = 2.0
        self.assertIn("R1", failed_rules(rec))

    def test_tier_inferred_from_tag(self) -> None:
        rec = copy.deepcopy(self.clean)
        rec["tags"] = ["research-iteration"]
        rec["card"] = "Research iteration only; not a drop-in.\n" + rec["card"]
        self.assertEqual(tier_of(rec), "research-iteration")

    def test_archived_research_passes_when_clean(self) -> None:
        rec = gate._archived_variant(self.clean, [])
        self.assertEqual(tier_of(rec), "archived-research")
        self.assertEqual(failed_rules(rec), [])

    def test_archived_research_fails_in_collection(self) -> None:
        rec = gate._archived_variant(self.clean, ["mlabs-collection"])
        self.assertIn("ARCH-COLLECTIONS", failed_rules(rec))

    def test_archived_research_requires_banner(self) -> None:
        rec = gate._archived_variant(self.clean, [])
        rec["card"] = self.clean["card"]
        self.assertIn("ARCH-BANNER", failed_rules(rec))

    def test_archived_research_requires_tag(self) -> None:
        rec = gate._archived_variant(self.clean, [])
        rec["tier"] = "archived-research"
        rec["tags"] = []
        self.assertIn("ARCH-TAG", failed_rules(rec))

    def test_archived_tier_inferred_from_tag(self) -> None:
        rec = gate._archived_variant(self.clean, [])
        del rec["tags"][:]
        rec["tags"] = ["archived-research"]
        self.assertEqual(tier_of(rec), "archived-research")


class RegressionTests(unittest.TestCase):
    """W18 regressions: both repos must FAIL as flagship, and pass as
    archived-research only while collections == []."""

    def test_gemma_fails_flagship_with_r1_r2_r10(self) -> None:
        rec = gate._gemma_record()
        self.assertEqual(tier_of(rec), "flagship")
        failed = failed_rules(rec)
        for rule in ("R1", "R2", "R10"):
            self.assertIn(rule, failed)

    def test_gemma_archived_passes_only_when_not_in_collection(self) -> None:
        rec = gate._archived_variant(gate._gemma_record(), [])
        self.assertEqual(failed_rules(rec), [])
        rec_in_col = gate._archived_variant(gate._gemma_record(), ["mlabs-picks"])
        self.assertIn("ARCH-COLLECTIONS", failed_rules(rec_in_col))

    def test_gemma_archived_still_fails_with_collection_even_if_rules_exempt(self) -> None:
        rec = gate._archived_variant(gate._gemma_record(), ["collection-x"])
        self.assertNotEqual(failed_rules(rec), [])

    def test_glimmer_fails_flagship_with_r4_r5_r6_r7(self) -> None:
        rec = gate._glimmer_record()
        self.assertEqual(tier_of(rec), "flagship")
        failed = failed_rules(rec)
        for rule in ("R4", "R5", "R6", "R7"):
            self.assertIn(rule, failed)

    def test_glimmer_archived_passes_only_when_not_in_collection(self) -> None:
        rec = gate._archived_variant(gate._glimmer_record(), [])
        self.assertEqual(failed_rules(rec), [])
        rec_in_col = gate._archived_variant(gate._glimmer_record(), ["mlabs-picks"])
        self.assertIn("ARCH-COLLECTIONS", failed_rules(rec_in_col))

    def test_glimmer_research_iteration_still_fails_r1_if_label_false(self) -> None:
        rec = gate._research_variant(gate._glimmer_record())
        rec["claims"]["bpw"] = 2.0
        self.assertIn("R1", failed_rules(rec))


class SelfTestAgreementTests(unittest.TestCase):
    """The module's built-in self-test must be fully green."""

    def test_builtin_self_test_all_ok(self) -> None:
        outcomes = gate.self_test()
        not_ok = [name for name, ok, _detail in outcomes if not ok]
        self.assertEqual(not_ok, [])
        self.assertGreaterEqual(len(outcomes), 25)


class _DeterministicResult(unittest.TestResult):
    """TestResult that records outcomes without wall-clock timing, so output is
    byte-identical across runs and interpreter flags."""

    def __init__(self) -> None:
        super().__init__()
        self.lines: list[str] = []

    def addSuccess(self, test) -> None:
        super().addSuccess(test)
        self.lines.append(f"ok {test.id()}")

    def addFailure(self, test, err) -> None:
        super().addFailure(test, err)
        self.lines.append(f"NOT OK {test.id()} (failure)")

    def addError(self, test, err) -> None:
        super().addError(test, err)
        self.lines.append(f"NOT OK {test.id()} (error)")

    def addSkip(self, test, reason) -> None:
        super().addSkip(test, reason)
        self.lines.append(f"NOT OK {test.id()} (skipped: {reason})")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules["__main__"])
    result = _DeterministicResult()
    suite.run(result)
    for line in sorted(result.lines):
        print(line)
    total = result.testsRun
    bad = len(result.failures) + len(result.errors) + len(result.skipped)
    if bad:
        print(f"TESTS FAIL ({bad}/{total} failed)")
        sys.exit(1)
    print(f"TESTS PASS ({total}/{total})")
