#!/usr/bin/env python3
"""
R5 100%-Mutation-Hardened Regression Test Suite for `tools/epistemic_web_indexer.py` (Track S141).

Covers:
  - 100% refusal-site & boundary kill coverage for `require_ok` and every refusal guard
    (`validate_privacy_guard`, `validate_node`, `parse_rational_str`, `compute_exact_bridge_score`,
     `build_web_index`, `verify_index_dict`, `verify_index_file`, `interpose_against_index`,
     `query_index`, `write_and_verify_index`, CLI `main`).
  - Exact pure-`Fraction` scoring, canonical `index_sha256` tamper rejection, and sorting bounds.
  - Synthetic offline multi-org + historical treatise + open PR + track + portal + HF build,
    `--hyperspheric-fold --json`, `--verify --json`, `--interpose`, and `--query`.

Zero external dependencies (Python 3 stdlib only), zero bare `assert`s, zero network calls,
bit-identical across all 3 `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
"""
from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import epistemic_web_indexer as ewi  # noqa: E402


def _err_pair(fn) -> tuple[str, str]:
    try:
        fn()
    except ewi.EpistemicIndexError as exc:
        return exc.code, exc.message
    return "NO_ERROR", ""


def _err_code(fn) -> str:
    return _err_pair(fn)[0]


def _sample_nodes() -> list[dict]:
    return [
        {
            "id": "repo:Foundation-0/bayt-al-hikma",
            "kind": "public_repo",
            "org": "Foundation-0",
            "title": "Foundation-0/bayt-al-hikma",
            "summary": "Classical Arabic polymath pure-Q Al-Kashi Banach contraction and chord-cancellation",
            "url": "https://github.com/Foundation-0/bayt-al-hikma",
            "operator_tags": ["arabic_morphology_mesh", "banach_cubic_contraction", "formal_statement_fidelity"],
            "obstruction_tags": ["catastrophic_cancellation_kappa", "float64_mantissa_cliff"],
        },
        {
            "id": "repo:Moissanite-Labs/holosphere",
            "kind": "public_repo",
            "org": "Moissanite-Labs",
            "title": "Moissanite-Labs/holosphere",
            "summary": "Kernel-isomorphic SU(2) hypersphere transformer sm_86 pure-Init Lean 4",
            "url": "https://github.com/Moissanite-Labs/holosphere",
            "operator_tags": ["cayley_su2_unitary", "zero_spill_sm86_ptx", "lean4_pure_init", "secded_a16_hamming"],
            "obstruction_tags": ["non_abelian_anti_homomorphism", "float64_mantissa_cliff"],
        },
        {
            "id": "pr:Foundation-0/fractals#58",
            "kind": "open_pr",
            "org": "Foundation-0",
            "title": "Foundation-0/fractals#58: Add an exponent-bracket check with no logarithms",
            "summary": "[scaling-check-no-logs] exponent-bracket check with no logarithms",
            "url": "https://github.com/Foundation-0/fractals/pull/58",
            "operator_tags": ["logfree_power_bracket", "procedural_boundary_seed"],
            "obstruction_tags": ["cs08_compute_leakage"],
        },
        {
            "id": "track:track-s90-heritage-exact-operators-lean4",
            "kind": "expedition_track",
            "org": "expedition",
            "title": "Track S90 Heritage Exact Operators Lean 4",
            "summary": "Al-Kashi contraction chord-cancellation wall pure-Q Lean 4",
            "url": "",
            "operator_tags": ["arabic_morphology_mesh", "banach_cubic_contraction", "lean4_pure_init"],
            "obstruction_tags": ["catastrophic_cancellation_kappa", "float64_mantissa_cliff"],
        },
        {
            "id": "heritage:03_mathematics/al_kashi/miftah_al_hisab",
            "kind": "historical_treatise",
            "org": "historical_corpus",
            "title": "al kashi: miftah al hisab (03 mathematics)",
            "summary": "Primary historical treatise metadata",
            "url": "https://huggingface.co/datasets/hozifa1/islamic-scientific-heritage",
            "operator_tags": ["arabic_morphology_mesh", "banach_cubic_contraction"],
            "obstruction_tags": ["float64_mantissa_cliff"],
        },
        {
            "id": "portal:P153",
            "kind": "frontier_portal",
            "org": "expedition",
            "title": "Portal 153 Fractal Neural Synthesis",
            "summary": "Procedural boundary dynamics coordinate seed",
            "url": "",
            "operator_tags": ["procedural_boundary_seed", "logfree_power_bracket", "banach_cubic_contraction"],
            "obstruction_tags": ["float64_mantissa_cliff", "cs08_compute_leakage"],
        },
        {
            "id": "hf:ahrazzle/holosphere-v3-unified-sm86-15m",
            "kind": "hf_release",
            "org": "huggingface_public",
            "title": "ahrazzle/holosphere-v3-unified-sm86-15m",
            "summary": "HoloSphere V3 sm_86 A_16 release",
            "url": "https://huggingface.co/ahrazzle/holosphere-v3-unified-sm86-15m",
            "operator_tags": ["cayley_su2_unitary", "zero_spill_sm86_ptx", "secded_a16_hamming"],
            "obstruction_tags": [],
        },
        {
            "id": "repo:aska-physical/optifab",
            "kind": "public_repo",
            "org": "aska-physical",
            "title": "aska-physical/optifab",
            "summary": "Datacenter Schur complement thermal cooling and structural optimization",
            "url": "https://github.com/aska-physical/optifab",
            "operator_tags": ["aletheia_calculus", "thermal_structural_optifab", "banach_cubic_contraction"],
            "obstruction_tags": ["catastrophic_cancellation_kappa"],
        },
        {
            "id": "repo:Proven-Commons/mcproof",
            "kind": "public_repo",
            "org": "Proven-Commons",
            "title": "Proven-Commons/mcproof",
            "summary": "Formal proof statement fidelity and Lean 4 checks",
            "url": "https://github.com/Proven-Commons/mcproof",
            "operator_tags": ["lean4_pure_init", "formal_statement_fidelity"],
            "obstruction_tags": ["prose_vs_kernel_gap"],
        },
        {
            "id": "repo:siliconcordat/weft",
            "kind": "public_repo",
            "org": "siliconcordat",
            "title": "siliconcordat/weft",
            "summary": "Deterministic weight-space compilation and 16-byte rollback",
            "url": "https://github.com/siliconcordat/weft",
            "operator_tags": ["weft_16b_rollback", "formal_statement_fidelity"],
            "obstruction_tags": ["float64_mantissa_cliff"],
        },
    ]


class TestEpistemicWebIndexerR5(unittest.TestCase):
    def test_01_privacy_guard_and_node_validation_refusals(self) -> None:
        self.assertEqual(_err_code(lambda: ewi.validate_privacy_guard("", "Foundation-0", ())), "EMPTY_NODE_ID")
        self.assertEqual(_err_code(lambda: ewi.validate_privacy_guard("x", "", ())), "EMPTY_ORG")
        for priv_org in ("[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]"):
            code, msg = _err_pair(lambda o=priv_org: ewi.validate_privacy_guard("repo:x", o, ()))
            self.assertEqual(code, "PRIVACY_VIOLATION")
            self.assertIn("private org forbidden", msg)
        code_u, msg_u = _err_pair(lambda: ewi.validate_privacy_guard("repo:unknown/x", "OtherOrg", ()))
        self.assertEqual(code_u, "PRIVACY_VIOLATION")
        self.assertIn("not in public allowlist", msg_u)
        self.assertEqual(
            _err_code(lambda: ewi.validate_privacy_guard("repo:Foundation-0/aletheia-corpus", "Foundation-0", ())),
            "PRIVACY_VIOLATION",
        )
        host_leak = "/" + "home/alice/secret"
        self.assertEqual(
            _err_code(lambda: ewi.validate_privacy_guard("repo:Foundation-0/ok", "Foundation-0", (host_leak,))),
            "PRIVACY_VIOLATION",
        )
        self.assertEqual(
            _err_code(lambda: ewi.validate_privacy_guard("repo:Foundation-0/ok", "Foundation-0", ("private-publish/x",))),
            "PRIVACY_VIOLATION",
        )
        fake_tok = "gh" + "p_" + "A" * 24
        self.assertEqual(
            _err_code(lambda: ewi.validate_privacy_guard("repo:Foundation-0/ok", "Foundation-0", (fake_tok,))),
            "PRIVACY_VIOLATION",
        )
        # Valid public node and harmless audit prose pass; real user paths fail closed.
        ewi.validate_privacy_guard("repo:Foundation-0/aletheia", "Foundation-0", ("clean public summary",))
        ewi.validate_privacy_guard("repo:Foundation-0/aletheia", "Foundation-0", ("0 `/home/` leaks", "<author-home>/"))
        self.assertEqual(ewi.scrub_host_paths(f"see {host_leak} now"), "see <local-path> now")

        # validate_node refusals
        self.assertEqual(_err_code(lambda: ewi.validate_node("not_a_dict")), "INVALID_NODE_TYPE")
        bad_node = dict(_sample_nodes()[0])
        bad_node["kind"] = "bogus_kind"
        self.assertEqual(_err_code(lambda: ewi.validate_node(bad_node)), "INVALID_NODE_KIND")
        bad_title = dict(_sample_nodes()[0], title="")
        self.assertEqual(_err_code(lambda: ewi.validate_node(bad_title)), "EMPTY_NODE_TITLE")
        bad_sum = dict(_sample_nodes()[0], summary=123)
        self.assertEqual(_err_code(lambda: ewi.validate_node(bad_sum)), "INVALID_NODE_SUMMARY")
        bad_op = dict(_sample_nodes()[0], operator_tags=["not_canonical"])
        self.assertEqual(_err_code(lambda: ewi.validate_node(bad_op)), "INVALID_OPERATOR_TAG")
        bad_obs = dict(_sample_nodes()[0], obstruction_tags=["not_canonical"])
        self.assertEqual(_err_code(lambda: ewi.validate_node(bad_obs)), "INVALID_OBSTRUCTION_TAG")

    def test_02_exact_rational_scoring_and_boundaries(self) -> None:
        self.assertEqual(ewi.parse_rational_str("3/5"), Fraction(3, 5))
        self.assertEqual(ewi.parse_rational_str("0/1"), Fraction(0, 1))
        self.assertEqual(_err_code(lambda: ewi.parse_rational_str(0.5)), "INVALID_RATIONAL")
        self.assertEqual(_err_code(lambda: ewi.parse_rational_str("3.5")), "INVALID_RATIONAL")
        self.assertEqual(_err_code(lambda: ewi.parse_rational_str("3/0")), "ZERO_DENOMINATOR")

        self.assertEqual(
            _err_code(lambda: ewi.compute_exact_bridge_score(set(), frozenset(), frozenset(), frozenset())),  # type: ignore[arg-type]
            "INVALID_TAG_SET",
        )
        self.assertEqual(
            _err_code(lambda: ewi.compute_exact_bridge_score(frozenset(), frozenset(), [], frozenset())),  # type: ignore[arg-type]
            "INVALID_TAG_SET",
        )
        # Disjoint -> exact 0/1
        self.assertEqual(
            ewi.compute_exact_bridge_score(
                frozenset({"cayley_su2_unitary"}), frozenset(),
                frozenset({"logfree_power_bracket"}), frozenset(),
            ),
            Fraction(0, 1),
        )
        # Exact operator-only overlap: 1/2 * 3/5 + 1/24 = 3/10 + 1/24 = 41/120
        sc_op = ewi.compute_exact_bridge_score(
            frozenset({"cayley_su2_unitary", "lean4_pure_init"}), frozenset(),
            frozenset({"cayley_su2_unitary"}), frozenset(),
        )
        self.assertEqual(sc_op, Fraction(41, 120))
        # Exact obstruction-only overlap: 1/1 * 2/5 + 2/24 = 2/5 + 1/12 = 29/60
        sc_obs = ewi.compute_exact_bridge_score(
            frozenset(), frozenset({"float64_mantissa_cliff"}),
            frozenset(), frozenset({"float64_mantissa_cliff"}),
        )
        self.assertEqual(sc_obs, Fraction(29, 60))

        # Bridge classes including boundary s_obs == s_op vs s_obs < s_op
        n_f0 = _sample_nodes()[1]
        n_opt = _sample_nodes()[7]
        self.assertEqual(ewi.classify_bridge(n_f0, n_opt, ["a"], ["b"]), "SHARED_OBSTRUCTION")
        self.assertEqual(ewi.classify_bridge(n_f0, n_opt, ["a", "b"], ["c"]), "CROSS_ORG_EXACT_OP")
        self.assertEqual(ewi.classify_bridge(_sample_nodes()[0], n_opt, ["a"], []), "HISTORICAL_INTERPOSITION")
        self.assertEqual(ewi.classify_bridge(_sample_nodes()[2], n_opt, ["a"], []), "OPEN_PR_BRIDGE")

    def test_03_build_verify_and_all_tamper_refusals(self) -> None:
        self.assertEqual(_err_code(lambda: ewi.build_web_index([])), "EMPTY_INPUT_NODES")
        dup = [_sample_nodes()[0], _sample_nodes()[0]]
        self.assertEqual(_err_code(lambda: ewi.build_web_index(dup)), "DUPLICATE_NODE_ID")

        doc = ewi.build_web_index(_sample_nodes(), built_utc="2026-11-26T00:00:00Z")
        ver = ewi.verify_index_dict(doc)
        self.assertTrue(ver["verified"])
        self.assertEqual(ver["node_count"], len(_sample_nodes()))
        self.assertGreater(ver["connections_verified"], 0)
        self.assertGreater(ver["total_cross_org_edges"], 0)
        self.assertGreater(ver["total_historical_edges"], 0)
        # Ensure top_connections capped at TOP_CONNECTIONS_LIMIT (6) even when node has >= 7 neighbors
        for n in doc["nodes"]:
            self.assertLessEqual(len(n["top_connections"]), ewi.TOP_CONNECTIONS_LIMIT)

        # Verify every verify_index_dict refusal site & boundary!
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict("bad")), "INVALID_INDEX_TYPE")

        def _reseal(mutated: dict) -> dict:
            mutated["index_sha256"] = ewi.compute_index_sha256(mutated)
            return mutated

        bad_schema = _reseal({**doc, "schema_version": "wrong.v0"})
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(bad_schema)), "INVALID_SCHEMA_VERSION")

        bad_sha_fmt = {**doc, "index_sha256": "short"}
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(bad_sha_fmt)), "INVALID_SHA256_FORMAT")

        bad_sha_val = {**doc, "index_sha256": "0" * 64}
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(bad_sha_val)), "SHA256_MISMATCH")

        empty_nodes = _reseal({**doc, "nodes": [], "node_count": 0})
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(empty_nodes)), "EMPTY_INDEX")

        bad_cnt = _reseal({**doc, "node_count": doc["node_count"] + 1})
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(bad_cnt)), "NODE_COUNT_MISMATCH")

        dup_nodes = _reseal({**doc, "nodes": [doc["nodes"][0], doc["nodes"][0]], "node_count": 2})
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(dup_nodes)), "DUPLICATE_NODE_ID")

        # Hit count boundaries & refusals (including bool vs int guard kill)
        n_copy_bool = json.loads(json.dumps(doc))
        n_copy_bool["nodes"][0]["web_hit_count"] = True
        n_copy_bool["nodes"][0]["cross_org_hit_count"] = 0
        n_copy_bool["nodes"][0]["historical_hit_count"] = 0
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(n_copy_bool))), "INVALID_HIT_COUNT")

        n_copy = json.loads(json.dumps(doc))
        n_copy["nodes"][0]["web_hit_count"] = -1
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(n_copy))), "INVALID_HIT_COUNT")

        n_copy2 = json.loads(json.dumps(doc))
        n_copy2["nodes"][0]["cross_org_hit_count"] = n_copy2["nodes"][0]["web_hit_count"] + 1
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(n_copy2))), "INVALID_HIT_COUNT")

        n_copy3 = json.loads(json.dumps(doc))
        n_copy3["nodes"][0]["cross_org_hit_count"] = -1
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(n_copy3))), "INVALID_HIT_COUNT")

        n_copy4 = json.loads(json.dumps(doc))
        n_copy4["nodes"][0]["historical_hit_count"] = n_copy4["nodes"][0]["web_hit_count"] + 1
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(n_copy4))), "INVALID_HIT_COUNT")

        n_copy5 = json.loads(json.dumps(doc))
        n_copy5["nodes"][0]["historical_hit_count"] = -1
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(n_copy5))), "INVALID_HIT_COUNT")

        # Connection tamper refusals
        c_over = json.loads(json.dumps(doc))
        c_over["nodes"][0]["top_connections"] = c_over["nodes"][0]["top_connections"] + [c_over["nodes"][0]["top_connections"][0]] * 7
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(c_over))), "INVALID_TOP_CONNECTIONS")

        c_non_dict = json.loads(json.dumps(doc))
        c_non_dict["nodes"][0]["top_connections"] = ["bad"]
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(c_non_dict))), "INVALID_CONNECTION")

        c_dangling = json.loads(json.dumps(doc))
        c_dangling["nodes"][0]["top_connections"][0]["target_id"] = "repo:missing/none"
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(c_dangling))), "DANGLING_TARGET")

        c_self = json.loads(json.dumps(doc))
        c_self["nodes"][0]["top_connections"][0]["target_id"] = c_self["nodes"][0]["id"]
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(c_self))), "SELF_CONNECTION")

        c_bclass = json.loads(json.dumps(doc))
        c_bclass["nodes"][0]["top_connections"][0]["bridge_class"] = "BOGUS"
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(c_bclass))), "INVALID_BRIDGE_CLASS")

        c_score = json.loads(json.dumps(doc))
        c_score["nodes"][0]["top_connections"][0]["score_q"] = "999/1"
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(c_score))), "SCORE_MISMATCH")

        c_zero = json.loads(json.dumps(doc))
        c_zero["nodes"][0]["top_connections"][0]["score_q"] = "0/1"
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(c_zero))), "SCORE_MISMATCH")

        # Unsorted connections (reverse top_connections on a node with >= 2 connections)
        c_unsort = json.loads(json.dumps(doc))
        idx_multi = next(i for i, n in enumerate(c_unsort["nodes"]) if len(n["top_connections"]) >= 2)
        c_unsort["nodes"][idx_multi]["top_connections"].reverse()
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(c_unsort))), "UNSORTED_CONNECTIONS")

        # Equal-score tie-break ordering violation (cur_key[1] <= prev_key[1])
        c_tie = json.loads(json.dumps(doc))
        first_conn = dict(c_tie["nodes"][idx_multi]["top_connections"][0])
        c_tie["nodes"][idx_multi]["top_connections"] = [first_conn, dict(first_conn)]
        self.assertEqual(_err_code(lambda: ewi.verify_index_dict(_reseal(c_tie))), "UNSORTED_CONNECTIONS")

    def test_04_interpose_query_and_hyperspheric_summary(self) -> None:
        doc = ewi.build_web_index(_sample_nodes(), built_utc="2026-11-26T00:00:00Z")
        self.assertEqual(_err_code(lambda: ewi.interpose_against_index(doc, title="", text="abc")), "EMPTY_INTERPOSE_TITLE")
        self.assertEqual(_err_code(lambda: ewi.interpose_against_index(doc, title="ok", text="  ")), "EMPTY_INTERPOSE_TEXT")
        self.assertEqual(_err_code(lambda: ewi.interpose_against_index(doc, title="ok", text="abc", top_k=0)), "INVALID_TOP_K")

        res = ewi.interpose_against_index(
            doc,
            title="Fractal Neural Synthesis",
            text=(
                "Procedural 24-byte coordinate seed near complex quadratic bifurcation boundary "
                "across magnifications 10^8 with rank collapse, float64 mantissa cliff, SU(2) Cayley "
                "and exponent-bracket scaling check with no logarithms."
            ),
            top_k=5,
        )
        self.assertIn("procedural_boundary_seed", res["extracted_operators"])
        self.assertIn("logfree_power_bracket", res["extracted_operators"])
        self.assertIn("banach_cubic_contraction", res["extracted_operators"])
        self.assertIn("float64_mantissa_cliff", res["extracted_obstructions"])
        self.assertTrue(any("bayt-al-hikma" in h["id"] or "al_kashi" in h["id"] for h in res["historical_corpus_hits"]))
        self.assertTrue(any("fractals#58" in h["id"] for h in res["open_pr_hits"]))
        self.assertTrue(any("holosphere" in h["id"] for h in res["cross_org_repo_hits"]))
        self.assertTrue(any("track-s90" in h["id"] for h in res["expedition_track_hits"]))
        self.assertGreater(len(res["obstruction_warnings"]), 0)

        # Query boundaries
        self.assertEqual(_err_code(lambda: ewi.query_index(doc, "  ")), "EMPTY_QUERY")
        self.assertEqual(_err_code(lambda: ewi.query_index(doc, "cayley_su2_unitary", top_k=0)), "INVALID_TOP_K")
        q_res = ewi.query_index(doc, "cayley_su2_unitary", top_k=1)
        self.assertEqual(len(q_res["matches"]), 1)
        self.assertGreaterEqual(q_res["total_matches"], 2)

        hs = ewi.build_hyperspheric_summary(doc)
        self.assertEqual(hs["schema_version"], ewi.SCHEMA_VERSION)
        self.assertGreater(len(hs["top_10_epistemic_hubs"]), 0)
        self.assertGreater(len(hs["top_historical_interpositions"]), 0)

    def test_05_offline_end_to_end_cli_and_io_refusals(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="ewi_test_"))
        try:
            exp = tmp / "exp"
            corpus = tmp / "corpus"
            (exp / "notes" / "epistemic_web_index_2026_11_26").mkdir(parents=True)
            (exp / "cartography").mkdir(parents=True)
            (exp / "track-s90-heritage-exact-operators-lean4").mkdir(parents=True)
            (exp / "publish" / "bayt-al-hikma").mkdir(parents=True)
            (corpus / "03_mathematics" / "al_kashi" / "miftah_al_hisab").mkdir(parents=True)
            (corpus / "01_medicine" / "ibn_sina").mkdir(parents=True)

            (exp / "notes" / "epistemic_web_index_2026_11_26" / "org_Foundation-0_public.jsonl").write_text(
                json.dumps({
                    "full_name": "Foundation-0/bayt-al-hikma", "org": "Foundation-0",
                    "name": "bayt-al-hikma", "description": "Classical Arabic polymath pure-Q Al-Kashi contraction",
                    "license": "Apache-2.0", "open_issues": 4, "stars": 0, "updated_at": "2026-11-22Z",
                }) + "\n"
                + json.dumps({
                    "full_name": "Foundation-0/fractals", "org": "Foundation-0",
                    "name": "fractals", "description": "on fractals and self-similar scaling across scales",
                    "license": "Apache-2.0", "open_issues": 25, "stars": 0, "updated_at": "2026-11-11Z",
                }) + "\n",
                encoding="utf-8",
            )
            (exp / "notes" / "epistemic_web_index_2026_11_26" / "org_Moissanite-Labs_public.jsonl").write_text(
                json.dumps({
                    "full_name": "Moissanite-Labs/holosphere", "org": "Moissanite-Labs",
                    "name": "holosphere", "description": "SU(2) hypersphere transformer sm_86 Lean 4",
                    "license": "Apache-2.0", "open_issues": 6, "stars": 0, "updated_at": "2026-11-26Z",
                }) + "\n",
                encoding="utf-8",
            )
            (exp / "publish" / "bayt-al-hikma" / "README.md").write_text(
                "# Bayt al-Hikma\nPure-Q Al-Kashi Banach contraction and chord-cancellation.\n",
                encoding="utf-8",
            )
            (exp / "track-s90-heritage-exact-operators-lean4" / "REPORT.md").write_text(
                "# Track S90 Heritage Exact Operators\nPure-Q Lean 4 Al-Kashi contraction and chord-cancellation.\n",
                encoding="utf-8",
            )
            (exp / "cartography" / "frontier_portals.md").write_text(
                "## Portal 153 — Fractal Neural Synthesis\nProcedural 24-byte coordinate seed and float64 cliff.\n",
                encoding="utf-8",
            )
            (exp / "cartography" / "VALUE_CAPTURE_LEDGER.json").write_text(
                json.dumps({
                    "hf_artifacts": {
                        "aletheia-specialists": {
                            "status": "SHIPPED_HF",
                            "url_or_ref": "https://huggingface.co/datasets/ahrazzle/aletheia-specialists-s95-datasets",
                            "notes": "Published live across 4 public HF repos: ahrazzle/aletheia-{scribe,weaver,prover}-0.5b",
                        },
                        "holosphere-v3-unified-sm86-15m": {
                            "status": "SHIPPED_HF",
                            "url_or_ref": "https://huggingface.co/ahrazzle/holosphere-v3-unified-sm86-15m",
                            "notes": "HoloSphere V3 sm_86 A_16",
                        },
                    }
                }),
                encoding="utf-8",
            )
            prs_snap = tmp / "prs.json"
            prs_snap.write_text(
                json.dumps([
                    {
                        "repo": "Foundation-0/fractals",
                        "number": 58,
                        "title": "Add an exponent-bracket check with no logarithms",
                        "head": {"ref": "scaling-check-no-logs"},
                    }
                ]),
                encoding="utf-8",
            )

            idx_json = exp / "cartography" / "EPISTEMIC_WEB_INDEX.json"
            idx_md = exp / "cartography" / "EPISTEMIC_WEB_INDEX.md"

            # Verify missing index fails closed
            self.assertEqual(_err_code(lambda: ewi.verify_index_file(idx_json)), "INDEX_NOT_FOUND")

            # CLI no action fails closed
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc_none = ewi.main(["--expedition-root", str(exp), "--corpus-root", str(corpus)])
            self.assertEqual(rc_none, 2)
            self.assertIn("NO_ACTION_SPECIFIED", err.getvalue())

            # CLI --hyperspheric-fold --json
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc_fold = ewi.main([
                    "--hyperspheric-fold", "--json", "--no-gh",
                    "--prs-json", str(prs_snap),
                    "--expedition-root", str(exp),
                    "--corpus-root", str(corpus),
                ])
            self.assertEqual(rc_fold, 0, msg=err.getvalue())
            fold_data = json.loads(out.getvalue())
            self.assertTrue(fold_data["verification"]["verified"])
            self.assertGreaterEqual(fold_data["verification"]["node_count"], 10)
            self.assertTrue(idx_md.is_file())

            # CLI --verify --json
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc_ver = ewi.main(["--verify", "--json", "--index-json", str(idx_json)])
            self.assertEqual(rc_ver, 0)
            self.assertTrue(json.loads(out.getvalue())["verified"])

            # CLI --interpose --file missing fails closed
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc_miss = ewi.main([
                    "--interpose", "--file", str(tmp / "nope.txt"), "--index-json", str(idx_json),
                ])
            self.assertEqual(rc_miss, 2)
            self.assertIn("INTERPOSE_FILE_NOT_FOUND", err.getvalue())

            # CLI --interpose --file works cleanly
            fns_file = tmp / "fns.txt"
            fns_file.write_text("Fractal Neural Synthesis procedural coordinate seed float64 quadratic no logarithms.", encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc_int = ewi.main(["--interpose", "--file", str(fns_file), "--index-json", str(idx_json), "--json"])
            self.assertEqual(rc_int, 0)
            int_data = json.loads(out.getvalue())
            self.assertIn("index_sha256", int_data)

            # CLI --query works cleanly
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc_q = ewi.main(["--query", "banach_cubic_contraction", "--index-json", str(idx_json), "--json"])
            self.assertEqual(rc_q, 0)
            self.assertGreater(json.loads(out.getvalue())["total_matches"], 0)

            # Short-write refusal & host-path-in-file refusal
            with mock.patch.object(ewi.os, "write", return_value=0):
                self.assertEqual(_err_code(lambda: ewi._atomic_write_text(tmp / "sw.txt", "hello")), "SHORT_WRITE")

            # Host-path token in JSON file rejected by verify_index_file
            leak_json = tmp / "leak.json"
            leak_json.write_text('{"x": "/' + 'home/user/bad"}\n', encoding="utf-8")
            self.assertEqual(_err_code(lambda: ewi.verify_index_file(leak_json)), "PRIVACY_VIOLATION")

            # Host-path token in rendered markdown rejected by write_and_verify_index
            with mock.patch.object(ewi, "render_index_markdown", return_value="leak /" + "home/user/x"):
                doc_live = json.loads(idx_json.read_text(encoding="utf-8"))
                self.assertEqual(
                    _err_code(lambda: ewi.write_and_verify_index(doc_live, index_json_path=idx_json, index_md_path=idx_md)),
                    "PRIVACY_VIOLATION",
                )
        finally:
            shutil.rmtree(tmp)

    def test_06_full_portal_body_and_private_line_scrubbing(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="ewi_portal_body_"))
        try:
            (tmp / "cartography").mkdir(parents=True)
            long_prefix = "Intro context sentence. " * 20  # > 480 chars, well past old 240-char stub cap
            fake_tok = "gh" + "p_" + "Z" * 24
            host_leak = "/" + "home/alice/private_dir/file.txt"
            (tmp / "cartography" / "frontier_portals.md").write_text(
                "## Portal 999 — Full Body Indexing Regression\n"
                f"{long_prefix}\n"
                "- Late operator past 2400 chars: " + ("filler " * 360) + "schur complement and cayley su(2) holonomy.\n"
                f"- Private line 1: wc-opti internal eval details\n"
                f"- Private line 2: halo-private branch secret\n"
                f"- Private line 3: chabi/vault.key\n"
                f"- Private line 4: HOLD_PRIVATE_TOS raw dump\n"
                f"- Private line 5: private-publish/secret_repo\n"
                f"- Private line 6: {fake_tok}\n"
                f"- Host path scrubbed line: see {host_leak} for pure-Init Lean 4 proof.\n",
                encoding="utf-8",
            )
            nodes = ewi._ingest_frontier_portals(tmp)
            self.assertEqual(len(nodes), 1)
            p = nodes[0]
            self.assertEqual(p["id"], "portal:P999")
            # Summary preserves full body well beyond old 240/2048 caps
            self.assertGreater(len(p["summary"]), 2500)
            self.assertIn("schur complement", p["summary"].lower())
            self.assertIn("aletheia_calculus", p["operator_tags"])
            self.assertIn("cayley_su2_unitary", p["operator_tags"])
            self.assertIn("lean4_pure_init", p["operator_tags"])
            # Private/WC/HALO/Meta/chabi/secret lines and raw host paths are completely stripped
            for forbidden in ("wc-opti", "halo-private", "chabi/", "HOLD_PRIVATE_TOS", "private-publish/", fake_tok, "/" + "home/alice"):
                self.assertNotIn(forbidden, p["summary"])
            self.assertIn("<local-path>", p["summary"])
            # Passes fail-closed privacy & node validator cleanly
            ewi.validate_node(p)
        finally:
            shutil.rmtree(tmp)

    def test_07_lpi_recent_portal_and_standalone_lean_ingestion(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="ewi_retro_lpi480_"))
        try:
            cart = tmp / "cartography"
            cart.mkdir(parents=True)
            host_leak = "/" + "home/alice/private_dir/file.txt"
            (cart / "PI_IDEAS_LEDGER.md").write_text(
                "### LPI-350 — Fiber theorem\n"
                f"- **Directive:** exact contraction and local path {host_leak}.\n"
                "- **`LPI-401` (ALIVE — Graph layer):** deterministic graph certificate and Lean 4 proof.\n",
                encoding="utf-8",
            )
            (cart / "frontier_portals.md").write_text(
                "## Portal 1 — Legacy\nCayley SU(2).\n"
                "### Portal Batch `LPI-467` (2027-01-01T00:37:47Z)\n"
                "- Navier-Stokes certificate and Schur complement.\n"
                "- **`LPI-468` (ALIVE — Recent bullet):** quaternion holonomy and float64 cliff.\n",
                encoding="utf-8",
            )
            lean_dir = tmp / "scratch" / "sprint_dec24" / "demo" / "deliverable" / "lean"
            lean_dir.mkdir(parents=True)
            (lean_dir / "Demo.lean").write_text(
                "theorem alpha : 1 + 1 = 2 := by rfl\n"
                "lemma beta : 2 + 2 = 4 := by rfl\n",
                encoding="utf-8",
            )
            lpi_nodes = ewi._ingest_pi_idea_threads(tmp)
            self.assertEqual({n["id"] for n in lpi_nodes}, {"lpi:LPI-350", "lpi:LPI-401"})
            self.assertIn("<local-path>", lpi_nodes[0]["summary"])
            portal_nodes = ewi._ingest_frontier_portals(tmp)
            self.assertTrue(any(n["id"] == "portal:P001" for n in portal_nodes))
            self.assertTrue(any(n["id"].startswith("portal:recent:LPI-467") for n in portal_nodes))
            self.assertTrue(any(n["id"].startswith("portal:recent:LPI-468") for n in portal_nodes))
            lean_nodes = ewi._ingest_standalone_lean(tmp)
            self.assertEqual(len(lean_nodes), 1)
            self.assertEqual(lean_nodes[0]["kind"], "theorem_lean")
            self.assertEqual(lean_nodes[0]["meta"]["theorem_count"], 1)
            self.assertEqual(lean_nodes[0]["meta"]["lemma_count"], 1)
            doc = ewi.build_web_index(lpi_nodes + portal_nodes + lean_nodes, built_utc="2027-01-01T00:00:00Z")
            self.assertTrue(ewi.verify_index_dict(doc)["verified"])
        finally:
            shutil.rmtree(tmp)


if __name__ == "__main__":
    unittest.main(verbosity=2)
