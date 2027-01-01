#!/usr/bin/env python3
"""
R5 100%-Mutation & 100%-AST-BoolOp Regression Test Suite for `tools/epistemic_rag_graph.py` (Track S146).

Pure Python 3 stdlib only, zero bare `assert`s, zero network calls, zero third-party imports,
bit-identical across all 3 `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
"""
from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import io
import json
from pathlib import Path
import shutil
import sqlite3
import sys
import tempfile
import types
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import epistemic_rag_graph as erg  # noqa: E402


def _err_pair(fn) -> tuple[str, str]:
    try:
        fn()
    except erg.EpistemicRagError as exc:
        return exc.code, exc.message
    return "NO_ERROR", ""


def _err_code(fn) -> str:
    return _err_pair(fn)[0]


def _sample_web_index() -> dict:
    return {
        "schema_version": "aletheia.hyperspheric_epistemic_web_index.v1",
        "index_sha256": "a" * 64,
        "nodes": [
            {
                "id": "repo:Foundation-0/bayt-al-hikma",
                "kind": "public_repo",
                "org": "Foundation-0",
                "title": "Foundation-0/bayt-al-hikma",
                "summary": "Al-Kashi Banach cubic contraction and pure-Q chord-doubling",
                "url": "https://github.com/Foundation-0/bayt-al-hikma",
                "operator_tags": ["arabic_morphology_mesh", "banach_cubic_contraction"],
                "obstruction_tags": ["catastrophic_cancellation_kappa", "float64_mantissa_cliff"],
                "web_hit_count": 10,
                "top_connections": [
                    {
                        "target_id": "repo:Moissanite-Labs/holosphere",
                        "score_q": "1/2",
                        "bridge_class": "HISTORICAL_INTERPOSITION",
                    },
                    {
                        "target_id": "repo:Foundation-0/bayt-al-hikma",
                        "score_q": "1/1",
                        "bridge_class": "CROSS_ORG_EXACT_OP",
                    },
                    {
                        "target_id": "repo:missing/nowhere",
                        "score_q": "1/3",
                        "bridge_class": "CROSS_ORG_EXACT_OP",
                    },
                ],
            },
            {
                "id": "repo:Moissanite-Labs/holosphere",
                "kind": "public_repo",
                "org": "Moissanite-Labs",
                "title": "Moissanite-Labs/holosphere",
                "summary": "SU(2) Cayley hypersphere sm_86 Woodbury S_fast Weft 16-byte rollback",
                "url": "https://github.com/Moissanite-Labs/holosphere",
                "operator_tags": ["cayley_su2_unitary", "woodbury_rank_update", "weft_16b_rollback"],
                "obstruction_tags": ["non_abelian_anti_homomorphism", "float64_mantissa_cliff"],
                "web_hit_count": 12,
                "top_connections": [
                    {
                        "target_id": "repo:Foundation-0/bayt-al-hikma",
                        "score_q": "1/4",
                        "bridge_class": "CROSS_ORG_EXACT_OP",
                    },
                    {
                        "target_id": "repo:Foundation-0/bayt-al-hikma",
                        "score_q": "3/4",
                        "bridge_class": "CROSS_ORG_EXACT_OP",
                    },
                ],
            },
            {
                "id": "repo:Foundation-0/fractals",
                "kind": "public_repo",
                "org": "Foundation-0",
                "title": "Foundation-0/fractals",
                "summary": "Scale invariance and exponent-bracket checks with no logarithms",
                "url": "https://github.com/Foundation-0/fractals",
                "operator_tags": ["logfree_power_bracket", "procedural_boundary_seed"],
                "obstruction_tags": ["decoherence_without_record"],
                "web_hit_count": 6,
                "top_connections": [],
            },
            {
                "id": "pr:Foundation-0/fractals#58",
                "kind": "open_pr",
                "org": "Foundation-0",
                "title": "Foundation-0/fractals#58: Add an exponent-bracket check with no logarithms",
                "summary": "Exact integer fractions scaling-check-no-logs",
                "url": "https://github.com/Foundation-0/fractals/pull/58",
                "operator_tags": ["logfree_power_bracket"],
                "obstruction_tags": ["float64_mantissa_cliff"],
                "web_hit_count": 4,
                "top_connections": [],
            },
            {
                "id": "pr_malformed_id",
                "kind": "open_pr",
                "org": "Foundation-0",
                "title": "Unmatched PR slug format",
                "summary": "Plain summary",
                "url": "",
                "operator_tags": [],
                "obstruction_tags": [],
                "web_hit_count": 0,
                "top_connections": [],
            },
            {
                "id": "track:track-s90-heritage-exact-operators-lean4",
                "kind": "expedition_track",
                "org": "expedition",
                "title": "Track S90 Heritage Exact Operators Lean 4",
                "summary": "Al-Kashi Banach contraction chord-cancellation pure-Init Lean 4",
                "url": "",
                "operator_tags": ["banach_cubic_contraction", "lean4_pure_init"],
                "obstruction_tags": ["catastrophic_cancellation_kappa"],
                "web_hit_count": 9,
                "top_connections": [],
            },
            {
                "id": "portal:P153",
                "kind": "frontier_portal",
                "org": "expedition",
                "title": "Portal 153 Fractal Neural Synthesis",
                "summary": "Procedural coordinate seed",
                "url": "",
                "operator_tags": ["procedural_boundary_seed"],
                "obstruction_tags": ["float64_mantissa_cliff"],
                "web_hit_count": 3,
                "top_connections": [],
            },
            {
                "id": "heritage:03_mathematics/al_kashi/miftah_al_hisab",
                "kind": "historical_treatise",
                "org": "historical_corpus",
                "title": "al kashi: miftah al hisab",
                "summary": "Primary historical treatise metadata",
                "url": "https://huggingface.co/datasets/hozifa1/islamic-scientific-heritage",
                "operator_tags": ["arabic_morphology_mesh", "banach_cubic_contraction"],
                "obstruction_tags": [],
                "web_hit_count": 5,
                "top_connections": [],
            },
            {
                "id": "hf:ahrazzle/holosphere-v3-unified-sm86-15m",
                "kind": "hf_release",
                "org": "huggingface_public",
                "title": "ahrazzle/holosphere-v3-unified-sm86-15m",
                "summary": "HoloSphere V3 sm_86 A_16 release",
                "url": "https://huggingface.co/ahrazzle/holosphere-v3-unified-sm86-15m",
                "operator_tags": ["cayley_su2_unitary"],
                "obstruction_tags": [],
                "web_hit_count": 2,
                "top_connections": [],
            },
        ],
    }


def _make_fake_torch_transformers(*, has_pad: bool, has_eos: bool):
    class _FakeTensor:
        def __init__(self, data):
            self.data = data

        @property
        def shape(self):
            if self.data and isinstance(self.data[0], list):
                return (len(self.data), len(self.data[0]))
            return (len(self.data),)

        def unsqueeze(self, _axis):
            return self

        def float(self):
            return self

        def __mul__(self, other):
            return self

        def sum(self, dim=1):
            if dim == 1 and self.data and isinstance(self.data[0], list) and isinstance(self.data[0][0], list):
                return _FakeTensor([[sum(row[c] for row in seq) for c in range(len(seq[0]))] for seq in self.data])
            return _FakeTensor([[1.0] for _ in self.data])

        def clamp(self, min=1e-9):
            return self

        def __truediv__(self, other):
            return self

        def tolist(self):
            return self.data

    class _NoGrad:
        def __enter__(self):
            return None

        def __exit__(self, *args):
            return False

    fake_torch = types.SimpleNamespace(
        no_grad=lambda: _NoGrad(),
        nn=types.SimpleNamespace(
            functional=types.SimpleNamespace(normalize=lambda x, p=2, dim=1: x),
        ),
    )

    class _FakeTok:
        def __init__(self):
            self.pad_token = "<pad>" if has_pad else None
            self.eos_token = "</s>" if has_eos else None

        def __call__(self, batch, **_kw):
            return {"input_ids": batch, "attention_mask": _FakeTensor([[1.0] for _ in batch])}

    class _FakeMdl:
        def eval(self):
            return self

        def __call__(self, **enc):
            n = len(enc["input_ids"])
            return types.SimpleNamespace(
                last_hidden_state=_FakeTensor([[[0.6, 0.8, 0.0, 0.0]] for _ in range(n)])
            )

    created_toks: list[Any] = []

    def _make_tok(_m):
        t = _FakeTok()
        created_toks.append(t)
        return t

    fake_tf = types.SimpleNamespace(
        AutoTokenizer=types.SimpleNamespace(from_pretrained=_make_tok),
        AutoModel=types.SimpleNamespace(from_pretrained=lambda _m: _FakeMdl()),
    )
    return fake_torch, fake_tf, created_toks


class TestEpistemicRagGraphR5(unittest.TestCase):
    def test_01_privacy_node_edge_and_rational_refusals(self) -> None:
        self.assertEqual(_err_code(lambda: erg.validate_privacy_guard("", "Foundation-0", ())), "EMPTY_NODE_ID")
        self.assertEqual(_err_code(lambda: erg.validate_privacy_guard(123, "Foundation-0", ())), "EMPTY_NODE_ID")  # type: ignore[arg-type]
        self.assertEqual(_err_code(lambda: erg.validate_privacy_guard("x", "", ())), "EMPTY_ORG")
        self.assertEqual(_err_code(lambda: erg.validate_privacy_guard("x", 123, ())), "EMPTY_ORG")  # type: ignore[arg-type]

        for priv_org in ("[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]", "[REDACTED_SECRET:private_org_ref]"):
            code, msg = _err_pair(lambda o=priv_org: erg.validate_privacy_guard("repo:x", o, ()))
            self.assertEqual(code, "PRIVACY_VIOLATION")
            self.assertIn("private org forbidden", msg)

        code_u, msg_u = _err_pair(lambda: erg.validate_privacy_guard("repo:x", "UnknownOrg", ()))
        self.assertEqual(code_u, "PRIVACY_VIOLATION")
        self.assertIn("not in public allowlist", msg_u)

        self.assertEqual(
            _err_code(lambda: erg.validate_privacy_guard("repo:Foundation-0/aletheia-corpus", "Foundation-0", ())),
            "PRIVACY_VIOLATION",
        )
        host_leak = "/" + "home/alice/secret"
        self.assertEqual(
            _err_code(lambda: erg.validate_privacy_guard("repo:Foundation-0/ok", "Foundation-0", (host_leak,))),
            "PRIVACY_VIOLATION",
        )
        self.assertEqual(
            _err_code(lambda: erg.validate_privacy_guard("repo:Foundation-0/ok", "Foundation-0", ("private-publish/a",))),
            "PRIVACY_VIOLATION",
        )
        fake_tok = "gh" + "p_" + "B" * 24
        self.assertEqual(
            _err_code(lambda: erg.validate_privacy_guard("repo:Foundation-0/ok", "Foundation-0", (fake_tok,))),
            "PRIVACY_VIOLATION",
        )
        erg.validate_privacy_guard("repo:Foundation-0/ok", "Foundation-0", ("clean public summary",))
        self.assertEqual(erg.scrub_host_paths(f"see {host_leak} now"), "see <local-path> now")

        # Rational parsing
        self.assertEqual(erg.parse_rational_str("3/5"), Fraction(3, 5))
        self.assertEqual(_err_code(lambda: erg.parse_rational_str(0.5)), "INVALID_RATIONAL")
        self.assertEqual(_err_code(lambda: erg.parse_rational_str("3.5")), "INVALID_RATIONAL")
        self.assertEqual(_err_code(lambda: erg.parse_rational_str("3/0")), "ZERO_DENOMINATOR")

        # Node validation (including bool/unhashable conjunct kills)
        base_node = {
            "id": "repo:Foundation-0/ok",
            "node_type": "repo",
            "org": "Foundation-0",
            "title": "Ok Repo",
            "summary": "Clean",
            "url": "",
            "operator_tags": ["cayley_su2_unitary"],
            "obstruction_tags": ["float64_mantissa_cliff"],
        }
        self.assertEqual(_err_code(lambda: erg.validate_rag_node("bad")), "INVALID_NODE_TYPE")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "node_type": "bogus"})), "INVALID_NODE_TYPE")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "title": ""})), "EMPTY_NODE_TITLE")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "title": 42})), "EMPTY_NODE_TITLE")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "summary": 42})), "INVALID_NODE_SUMMARY")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "operator_tags": ("cayley_su2_unitary",)})), "INVALID_OPERATOR_TAG")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "operator_tags": ["bogus"]})), "INVALID_OPERATOR_TAG")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "operator_tags": [[]]})), "INVALID_OPERATOR_TAG")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "obstruction_tags": ("float64_mantissa_cliff",)})), "INVALID_OBSTRUCTION_TAG")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "obstruction_tags": ["bogus"]})), "INVALID_OBSTRUCTION_TAG")
        self.assertEqual(_err_code(lambda: erg.validate_rag_node({**base_node, "obstruction_tags": [[]]})), "INVALID_OBSTRUCTION_TAG")

        # Edge validation
        valid_ids = frozenset(("a", "b"))
        base_edge = {"src": "a", "dst": "b", "edge_type": "PROVES_OPERATOR", "weight_num": 1, "weight_den": 2}
        erg.validate_rag_edge(base_edge, valid_ids)
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge("bad", valid_ids)), "INVALID_EDGE_TYPE")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "edge_type": "BOGUS"}, valid_ids)), "INVALID_EDGE_TYPE")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "src": []}, valid_ids)), "DANGLING_EDGE_SRC")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "src": "z"}, valid_ids)), "DANGLING_EDGE_SRC")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "dst": []}, valid_ids)), "DANGLING_EDGE_DST")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "dst": "z"}, valid_ids)), "DANGLING_EDGE_DST")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "dst": "a"}, valid_ids)), "SELF_EDGE")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "weight_num": 0}, valid_ids)), "INVALID_EDGE_WEIGHT")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "weight_num": True}, valid_ids)), "INVALID_EDGE_WEIGHT")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "weight_den": 0}, valid_ids)), "INVALID_EDGE_WEIGHT")
        self.assertEqual(_err_code(lambda: erg.validate_rag_edge({**base_edge, "weight_den": True}, valid_ids)), "INVALID_EDGE_WEIGHT")

    def test_02_law5_anti_smuggle_gate_and_negation(self) -> None:
        cand_cert = {
            "id": "repo:Moissanite-Labs/holosphere",
            "operator_tags": ["cayley_su2_unitary"],
            "obstruction_tags": ["float64_mantissa_cliff"],
            "is_verified_cert": 1,
        }
        cand_stub = {**cand_cert, "is_verified_cert": 0}

        # Guard refusals
        self.assertEqual(
            _err_code(lambda: erg.classify_law5_gate("x", set(), frozenset(), cand_cert, fts_rank=1, dense_sim_q=Fraction(0), ppr_q=Fraction(0))),  # type: ignore[arg-type]
            "INVALID_TAG_SET",
        )
        self.assertEqual(
            _err_code(lambda: erg.classify_law5_gate("x", frozenset(), set(), cand_cert, fts_rank=1, dense_sim_q=Fraction(0), ppr_q=Fraction(0))),  # type: ignore[arg-type]
            "INVALID_TAG_SET",
        )
        self.assertEqual(
            _err_code(lambda: erg.classify_law5_gate("x", frozenset(), frozenset(), "bad", fts_rank=1, dense_sim_q=Fraction(0), ppr_q=Fraction(0))),  # type: ignore[arg-type]
            "INVALID_CANDIDATE",
        )

        # Positive numerology & algebraic conflict vs negated warnings
        r_num, hc_num, _ = erg.detect_smuggle_signals("Pyramid perimeter equals pi to 6 decimals")
        self.assertTrue(hc_num)
        self.assertIn("BASE10_NUMEROLOGY", r_num)

        r_num_neg, hc_num_neg, _ = erg.detect_smuggle_signals("Rejecting pyramid base-10 pi numerology claims")
        self.assertFalse(hc_num_neg)
        self.assertEqual(r_num_neg, [])

        r_alg, hc_alg, _ = erg.detect_smuggle_signals("Struct default values constrain arbitrary inputs universally")
        self.assertTrue(hc_alg)
        self.assertIn("CONFLICT_UNCONSTRAINED_LEAN_STUB", r_alg)

        r_alg_neg, hc_alg_neg, _ = erg.detect_smuggle_signals("Struct default values do not constrain arbitrary t")
        self.assertFalse(hc_alg_neg)
        self.assertEqual(r_alg_neg, [])

        # Vague metaphor WITHOUT vs WITH formal evidence
        r_vag, hc_vag, hf_vag = erg.detect_smuggle_signals("Cosmic harmony and mystical fractal resonance")
        self.assertFalse(hc_vag)
        self.assertFalse(hf_vag)
        self.assertIn("VAGUE_METAPHOR_PROSE", r_vag)
        lbl_v, rsn_v = erg.classify_law5_gate(
            "Cosmic harmony and mystical fractal resonance", frozenset({"cayley_su2_unitary"}), frozenset(), cand_cert,
            fts_rank=1, dense_sim_q=Fraction(9, 10), ppr_q=Fraction(1, 2),
        )
        self.assertEqual(lbl_v, "REJECTED_LEXICAL_SMUGGLE")
        self.assertEqual(rsn_v, ["VAGUE_METAPHOR_PROSE"])

        r_vag_ok, _, hf_ok = erg.detect_smuggle_signals("Cosmic harmony theorem proving gcd(m,n)=1")
        self.assertTrue(hf_ok)
        self.assertEqual(r_vag_ok, [])

        # Algebraic conflict overrides shared operators
        lbl_cf, _ = erg.classify_law5_gate(
            "SU(2) quaternion multiplication is an abelian group pq = qp",
            frozenset({"cayley_su2_unitary"}), frozenset(), cand_cert,
            fts_rank=1, dense_sim_q=Fraction(9, 10), ppr_q=Fraction(1, 2),
        )
        self.assertEqual(lbl_cf, "REJECTED_LEXICAL_SMUGGLE")

        # Shared op only vs shared obs only vs stub
        lbl_op, _ = erg.classify_law5_gate(
            "rational cayley identity", frozenset({"cayley_su2_unitary"}), frozenset(), cand_cert,
            fts_rank=1, dense_sim_q=Fraction(0), ppr_q=Fraction(0),
        )
        self.assertEqual(lbl_op, "EXACT_OPERATOR_VERIFIED")
        lbl_obs, _ = erg.classify_law5_gate(
            "float64 mantissa cliff", frozenset(), frozenset({"float64_mantissa_cliff"}), cand_cert,
            fts_rank=1, dense_sim_q=Fraction(0), ppr_q=Fraction(0),
        )
        self.assertEqual(lbl_obs, "EXACT_OPERATOR_VERIFIED")
        lbl_stub, _ = erg.classify_law5_gate(
            "rational cayley identity", frozenset({"cayley_su2_unitary"}), frozenset(), cand_stub,
            fts_rank=1, dense_sim_q=Fraction(0), ppr_q=Fraction(0),
        )
        self.assertEqual(lbl_stub, "CANDIDATE_NEEDS_OPERATOR_PROOF")

        # Zero shared ops/obs: formal + dense>=2/5, formal + ppr>=1/50, non-formal + dense>=2/5, lexical-only, neither
        lbl_fd, _ = erg.classify_law5_gate(
            "exact theorem ratio", frozenset(), frozenset(), cand_cert,
            fts_rank=None, dense_sim_q=Fraction(2, 5), ppr_q=Fraction(0),
        )
        self.assertEqual(lbl_fd, "CANDIDATE_NEEDS_OPERATOR_PROOF")
        lbl_fp, _ = erg.classify_law5_gate(
            "exact theorem ratio", frozenset(), frozenset(), cand_cert,
            fts_rank=None, dense_sim_q=Fraction(0), ppr_q=Fraction(1, 50),
        )
        self.assertEqual(lbl_fp, "CANDIDATE_NEEDS_OPERATOR_PROOF")
        lbl_nfd, _ = erg.classify_law5_gate(
            "quiet garden breeze", frozenset(), frozenset(), cand_cert,
            fts_rank=None, dense_sim_q=Fraction(9, 10), ppr_q=Fraction(1, 2),
        )
        self.assertEqual(lbl_nfd, "REJECTED_LEXICAL_SMUGGLE")
        lbl_lex, rsn_lex = erg.classify_law5_gate(
            "exact theorem ratio", frozenset(), frozenset(), cand_cert,
            fts_rank=2, dense_sim_q=Fraction(1, 10), ppr_q=Fraction(0),
        )
        self.assertEqual(lbl_lex, "REJECTED_LEXICAL_SMUGGLE")
        self.assertEqual(rsn_lex, ["LEXICAL_OVERLAP_WITHOUT_OPERATOR"])
        lbl_none, rsn_none = erg.classify_law5_gate(
            "exact theorem ratio", frozenset(), frozenset(), cand_cert,
            fts_rank=None, dense_sim_q=Fraction(1, 10), ppr_q=Fraction(0),
        )
        self.assertEqual(lbl_none, "REJECTED_LEXICAL_SMUGGLE")
        self.assertEqual(rsn_none, ["NO_SHARED_EXACT_OPERATOR"])

    def test_03_vectors_rrf_ppr_and_fts_tokenization(self) -> None:
        self.assertEqual(_err_code(lambda: erg.quantize_unit_vector_i16([])), "EMPTY_EMBEDDING")
        self.assertEqual(_err_code(lambda: erg.quantize_unit_vector_i16([0.0, 0.0])), "ZERO_EMBEDDING")
        self.assertEqual(erg.quantize_unit_vector_i16([3.0, -3.0]), (32767, -32767))

        self.assertEqual(_err_code(lambda: erg.pack_i16_vector(())), "EMPTY_EMBEDDING")
        blob = erg.pack_i16_vector((16384, 0))
        self.assertEqual(erg.unpack_i16_vector(blob, 2), (16384, 0))
        self.assertEqual(_err_code(lambda: erg.unpack_i16_vector(blob, 0)), "INVALID_DIM")
        self.assertEqual(_err_code(lambda: erg.unpack_i16_vector(blob, True)), "INVALID_DIM")  # type: ignore[arg-type]
        self.assertEqual(_err_code(lambda: erg.unpack_i16_vector("abcd", 2)), "CORRUPT_EMBEDDING")  # type: ignore[arg-type]
        self.assertEqual(_err_code(lambda: erg.unpack_i16_vector(b"\x00", 2)), "CORRUPT_EMBEDDING")

        self.assertEqual(_err_code(lambda: erg.cosine_i16_exact((), ())), "DIM_MISMATCH")
        self.assertEqual(_err_code(lambda: erg.cosine_i16_exact((1,), (1, 2))), "DIM_MISMATCH")
        self.assertEqual(erg.cosine_i16_exact((16384, 0), (16384, 0)), Fraction(1, 1))
        self.assertEqual(erg.cosine_i16_exact((30000,), (30000,)), Fraction(1, 1))
        self.assertEqual(erg.cosine_i16_exact((30000,), (-30000,)), Fraction(-1, 1))

        self.assertEqual(_err_code(lambda: erg.fuse_rrf_exact({}, {}, k_rrf=0)), "INVALID_RRF_K")
        self.assertEqual(_err_code(lambda: erg.fuse_rrf_exact({}, {}, k_rrf=True)), "INVALID_RRF_K")  # type: ignore[arg-type]
        rrf = erg.fuse_rrf_exact({"fts": ["a", "b"], "zero": ["b"]}, {"fts": 2, "zero": 0}, k_rrf=10)
        self.assertEqual(rrf, [("a", Fraction(2, 11)), ("b", Fraction(1, 6))])

        # 2-hop PPR guards + hop1_limit pruning keeping op:* and obs:* hubs
        self.assertEqual(_err_code(lambda: erg.compute_ppr_2hop({}, {}, top_k=0)), "INVALID_TOP_K")
        self.assertEqual(_err_code(lambda: erg.compute_ppr_2hop({}, {}, top_k=True)), "INVALID_TOP_K")  # type: ignore[arg-type]
        self.assertEqual(erg.compute_ppr_2hop({}, {}), [])
        self.assertEqual(_err_code(lambda: erg.compute_ppr_2hop({}, {"a": Fraction(0, 1)})), "INVALID_SEED_WEIGHTS")

        adj = {
            "seed": [("n1", 3, 1), ("op:x", 2, 1), ("obs:y", 1, 1)],
            "n1": [("t_n1", 1, 1)],
            "op:x": [("t_op", 1, 1)],
            "obs:y": [("t_obs", 1, 1)],
        }
        ppr = dict(erg.compute_ppr_2hop(adj, {"seed": Fraction(1, 1)}, top_k=20, hop1_limit=1))
        self.assertIn("t_n1", ppr)
        self.assertIn("t_op", ppr)
        self.assertIn("t_obs", ppr)

        # FTS5 query sanitizer (kills 1-char, stopword, dedup conjuncts)
        expr = erg._build_fts_match_expr("a AND or NOT near cayley cayley su2")
        self.assertEqual(expr, '"cayley" OR "su2"')
        self.assertEqual(erg._build_fts_match_expr("a !"), "")

    def test_04_graph_build_sqlite_verify_and_tamper_refusals(self) -> None:
        self.assertEqual(_err_code(lambda: erg.build_rag_graph_data("bad")), "INVALID_INDEX_TYPE")  # type: ignore[arg-type]
        self.assertEqual(_err_code(lambda: erg.build_rag_graph_data({"nodes": []})), "EMPTY_INPUT_NODES")
        self.assertEqual(_err_code(lambda: erg.build_rag_graph_data({"nodes": "bad"})), "EMPTY_INPUT_NODES")
        self.assertEqual(
            _err_code(lambda: erg.build_rag_graph_data({"nodes": [{"kind": "public_repo"}], "index_sha256": None})),
            "INVALID_SOURCE_SHA256",
        )
        self.assertEqual(
            _err_code(lambda: erg.build_rag_graph_data({"nodes": [{"kind": "public_repo"}], "index_sha256": "short"})),
            "INVALID_SOURCE_SHA256",
        )
        self.assertEqual(
            _err_code(lambda: erg.build_rag_graph_data({"nodes": [{"kind": "bogus"}], "index_sha256": "a" * 64})),
            "INVALID_NODE_KIND",
        )
        # Non-positive edge weight in top_connections rejected fail-closed
        bad_w_doc = _sample_web_index()
        bad_w_doc["nodes"][0]["top_connections"][0]["score_q"] = "0/1"
        self.assertEqual(_err_code(lambda: erg.build_rag_graph_data(bad_w_doc)), "INVALID_EDGE_WEIGHT")

        # Valid build with explicit built_utc and default built_utc + higher-weight edge upgrade
        g_auto = erg.build_rag_graph_data(_sample_web_index())
        self.assertTrue(g_auto["built_utc"].endswith("Z"))
        g = erg.build_rag_graph_data(_sample_web_index(), built_utc="2026-11-26T00:00:00Z")
        self.assertEqual(g["built_utc"], "2026-11-26T00:00:00Z")
        hb_edge = next(
            e for e in g["edges"]
            if e["src"] == "repo:Moissanite-Labs/holosphere"
            and e["dst"] == "repo:Foundation-0/bayt-al-hikma"
            and e["edge_type"] == "SHARES_EXACT_INVARIANT"
        )
        self.assertEqual((hb_edge["weight_num"], hb_edge["weight_den"]), (3, 4))

        tmp = Path(tempfile.mkdtemp(prefix="erg_test_"))
        try:
            db = tmp / "rag.sqlite"
            self.assertEqual(_err_code(lambda: erg.verify_rag_sqlite(db)), "DB_NOT_FOUND")
            self.assertEqual(_err_code(lambda: erg.query_rag_sqlite(db, "cayley")), "DB_NOT_FOUND")

            vecs = {n["id"]: (16384, 0, 0, 0) for n in g["nodes"]}
            vecs["repo:Moissanite-Labs/holosphere"] = (0, 16384, 0, 0)
            erg.write_rag_sqlite(g, db, dense_model="multilingual-e5-small", dense_dim=4, dense_vectors=vecs)
            ver = erg.verify_rag_sqlite(db)
            self.assertTrue(ver["verified"])
            self.assertEqual(ver["dense_vector_count"], len(g["nodes"]))

            # Query guards & all 4 modes + taxonomy inclusion toggle
            self.assertEqual(_err_code(lambda: erg.query_rag_sqlite(db, "   ")), "EMPTY_QUERY")
            self.assertEqual(_err_code(lambda: erg.query_rag_sqlite(db, 123)), "EMPTY_QUERY")  # type: ignore[arg-type]
            self.assertEqual(_err_code(lambda: erg.query_rag_sqlite(db, "cayley", mode="bogus")), "INVALID_MODE")
            self.assertEqual(_err_code(lambda: erg.query_rag_sqlite(db, "cayley", top_k=0)), "INVALID_TOP_K")
            self.assertEqual(_err_code(lambda: erg.query_rag_sqlite(db, "cayley", top_k=True)), "INVALID_TOP_K")  # type: ignore[arg-type]

            q_bm25 = erg.query_rag_sqlite(db, "holosphere cayley", mode="bm25", top_k=5, verify_operators=False)
            self.assertFalse(q_bm25["dense_active"])
            self.assertGreater(len(q_bm25["hits"]), 0)

            q_dense = erg.query_rag_sqlite(db, "cayley su2", mode="dense", top_k=5, query_vec=(0, 16384, 0, 0), verify_operators=False)
            self.assertTrue(q_dense["dense_active"])
            self.assertEqual(q_dense["hits"][0]["id"], "repo:Moissanite-Labs/holosphere")

            q_stage1 = erg.query_rag_sqlite(db, "cayley su2", mode="stage1", top_k=5, query_vec=(0, 16384, 0, 0), verify_operators=True)
            self.assertFalse(q_stage1["dense_active"])
            self.assertGreater(len(q_stage1["verified_hits"]), 0)

            q_hybrid_novec = erg.query_rag_sqlite(
                db, "cayley su2", mode="hybrid", top_k=5,
                query_vec=None, verify_operators=True,
            )
            self.assertFalse(q_hybrid_novec["dense_active"])

            q_hybrid = erg.query_rag_sqlite(
                db, "cayley su2", mode="hybrid", top_k=10,
                query_vec=(0, 16384, 0, 0), verify_operators=True, exclude_taxonomy_nodes=False,
            )
            self.assertTrue(q_hybrid["dense_active"])
            self.assertTrue(any(h["node_type"] == "exact_operator" for h in q_hybrid["verified_hits"]))

            # Rejected hits top_k cap boundary & non-empty check
            q_rej = erg.query_rag_sqlite(
                db, "SU(2) quaternion multiplication is an abelian group pq = qp", mode="stage1", top_k=1, verify_operators=True
            )
            self.assertEqual(len(q_rej["rejected_smuggles"]), 1)
            self.assertEqual(len(q_rej["verified_hits"]), 0)

            # write_rag_sqlite atomic rollback cleanup on write/replace error
            with mock.patch.object(erg.os, "replace", side_effect=OSError("disk full")):
                with self.assertRaises(OSError):
                    erg.write_rag_sqlite(g, tmp / "fail.sqlite")
            self.assertEqual(list(tmp.glob(".fail.sqlite*.tmp")), [])

            # Tamper every verify_rag_sqlite guard on copies
            def _tamper(sql_stmt: str, params=()) -> Path:
                cp = tmp / f"t_{abs(hash(sql_stmt + str(params)))}.sqlite"
                shutil.copy2(db, cp)
                c = sqlite3.connect(str(cp))
                c.execute(sql_stmt, params)
                c.commit()
                c.close()
                return cp

            self.assertEqual(
                _err_code(lambda: erg.verify_rag_sqlite(_tamper("UPDATE meta SET value='bad' WHERE key='schema_version'"))),
                "INVALID_SCHEMA_VERSION",
            )
            self.assertEqual(
                _err_code(lambda: erg.verify_rag_sqlite(_tamper("UPDATE meta SET value='short' WHERE key='source_index_sha256'"))),
                "INVALID_SOURCE_SHA256",
            )
            self.assertEqual(
                _err_code(lambda: erg.verify_rag_sqlite(_tamper("UPDATE meta SET value='short' WHERE key='graph_sha256'"))),
                "INVALID_GRAPH_SHA256",
            )
            self.assertEqual(
                _err_code(lambda: erg.verify_rag_sqlite(_tamper("DELETE FROM nodes"))),
                "EMPTY_GRAPH",
            )
            self.assertEqual(
                _err_code(lambda: erg.verify_rag_sqlite(_tamper("DELETE FROM fts_chunks WHERE rowid=1"))),
                "FTS_COUNT_MISMATCH",
            )
            self.assertEqual(
                _err_code(lambda: erg.verify_rag_sqlite(_tamper("UPDATE meta SET value=? WHERE key='graph_sha256'", ("0" * 64,)))),
                "GRAPH_SHA256_MISMATCH",
            )
            self.assertEqual(
                _err_code(lambda: erg.verify_rag_sqlite(_tamper("INSERT INTO dense_embeddings VALUES ('ghost','m',4,?)", (erg.pack_i16_vector((1, 0, 0, 0)),)))),
                "DANGLING_EMBEDDING",
            )
            self.assertEqual(
                _err_code(lambda: erg.verify_rag_sqlite(_tamper("UPDATE dense_embeddings SET dim=3 WHERE rowid=1"))),
                "INVALID_DIM",
            )
            self.assertEqual(
                _err_code(lambda: erg.verify_rag_sqlite(_tamper("UPDATE dense_embeddings SET vec_i16=? WHERE rowid=1", (erg.pack_i16_vector((0, 0, 0, 0)),)))),
                "ZERO_EMBEDDING",
            )
        finally:
            shutil.rmtree(tmp)

    def test_05_dense_mock_and_end_to_end_cli(self) -> None:
        self.assertEqual(_err_code(lambda: erg.encode_texts_local(["hi"], "bogus")), "INVALID_DENSE_BACKEND")

        # Exercise pad_token fallback & preservation via mock
        for has_pad, has_eos, backend, expected_pad in (
            (False, True, "qwen2.5-0.5b", "</s>"),
            (False, False, "smollm2-360m", None),
            (True, True, "multilingual-e5-small", "<pad>"),
        ):
            ft, ftf, toks = _make_fake_torch_transformers(has_pad=has_pad, has_eos=has_eos)
            with mock.patch.object(erg.importlib, "import_module", side_effect=lambda name: ft if name == "torch" else ftf):
                dim, vecs = erg.encode_texts_local(["hello"], backend, is_query=True)
                self.assertEqual(dim, 4)
                self.assertEqual(len(vecs), 1)
                self.assertEqual(toks[-1].pad_token, expected_pad)

        tmp = Path(tempfile.mkdtemp(prefix="erg_cli_"))
        try:
            idx = tmp / "idx.json"
            db = tmp / "rag.sqlite"

            # No action specified
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc0 = erg.main(["--db-path", str(db)])
            self.assertEqual(rc0, 2)
            self.assertIn("NO_ACTION_SPECIFIED", err.getvalue())

            # Build missing index
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc1 = erg.main(["--build", "--index-json", str(idx), "--db-path", str(db)])
            self.assertEqual(rc1, 2)
            self.assertIn("INDEX_NOT_FOUND", err.getvalue())

            idx.write_text(json.dumps(_sample_web_index()), encoding="utf-8")

            # Build with mocked dense backend
            ft, ftf, _toks = _make_fake_torch_transformers(has_pad=True, has_eos=True)
            with mock.patch.object(erg.importlib, "import_module", side_effect=lambda name: ft if name == "torch" else ftf):
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    rc2 = erg.main(["--build", "--dense-backend", "multilingual-e5-small", "--index-json", str(idx), "--db-path", str(db), "--json"])
                self.assertEqual(rc2, 0, msg=err.getvalue())
                self.assertTrue(json.loads(out.getvalue())["verified"])

            # Verify CLI
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc3 = erg.main(["--verify", "--db-path", str(db), "--json"])
            self.assertEqual(rc3, 0)
            self.assertTrue(json.loads(out.getvalue())["verified"])

            # Query CLI (stage1 pure-stdlib + mocked dense hybrid + --verify-operators)
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc4 = erg.main(["--query", "cayley su2", "--verify-operators", "--db-path", str(db), "--json"])
            self.assertEqual(rc4, 0)
            self.assertTrue(json.loads(out.getvalue())["verify_operators"])

            with mock.patch.object(erg.importlib, "import_module", side_effect=lambda name: ft if name == "torch" else ftf):
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    rc5 = erg.main(["--query", "cayley su2", "--dense-backend", "multilingual-e5-small", "--db-path", str(db), "--json"])
                self.assertEqual(rc5, 0)
                self.assertEqual(json.loads(out.getvalue())["mode"], "hybrid")

            # Interpose missing file fails closed
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc6 = erg.main(["--interpose", str(tmp / "missing.md"), "--db-path", str(db)])
            self.assertEqual(rc6, 2)
            self.assertIn("INTERPOSE_FILE_NOT_FOUND", err.getvalue())

            # Interpose existing file & inline --title/--text
            pfile = tmp / "portal.md"
            pfile.write_text("Al-Kashi chord-doubling rationalized contraction", encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc7 = erg.main(["--interpose", str(pfile), "--db-path", str(db), "--json"])
            self.assertEqual(rc7, 0)
            self.assertTrue(json.loads(out.getvalue())["verify_operators"])

            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                rc8 = erg.main(["--interpose", "--title", "FNS", "--text", "no logarithms exponent-bracket", "--db-path", str(db), "--json"])
            self.assertEqual(rc8, 0)
            self.assertGreater(len(json.loads(out.getvalue())["hits"]), 0)
        finally:
            shutil.rmtree(tmp)

    def test_06_theorem_lean_mapping_and_harmless_home_prose(self) -> None:
        erg.validate_privacy_guard(
            "repo:Foundation-0/ok",
            "Foundation-0",
            ("0 `/home/` leaks", "<author-home>/"),
        )
        doc = _sample_web_index()
        doc["nodes"].append({
            "id": "lean:scratch/sprint_dec24/demo/Demo.lean",
            "kind": "theorem_lean",
            "org": "expedition",
            "title": "Demo standalone theorem module",
            "summary": "Two formal proof declarations with exact rational invariant.",
            "url": "",
            "operator_tags": ["lean4_pure_init", "formal_statement_fidelity"],
            "obstruction_tags": [],
            "web_hit_count": 0,
            "top_connections": [],
        })
        graph = erg.build_rag_graph_data(doc, built_utc="2027-01-01T00:00:00Z")
        node = next(n for n in graph["nodes"] if n["id"] == "lean:scratch/sprint_dec24/demo/Demo.lean")
        self.assertEqual(node["node_type"], "theorem_lean")
        self.assertEqual(erg.KIND_TO_NODE_TYPE["theorem_lean"], "theorem_lean")


if __name__ == "__main__":
    unittest.main(verbosity=2)
