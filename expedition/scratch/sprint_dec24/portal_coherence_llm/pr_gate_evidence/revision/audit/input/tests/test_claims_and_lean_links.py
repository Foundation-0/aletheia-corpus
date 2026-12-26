"""End-to-end claim verification & machine audit of CLAIM_THEOREM_MAP.yaml against Foundation Lean 4 proofs."""

from __future__ import annotations

import importlib
import json
import math
from pathlib import Path
import re

import pytest
import torch
import torch.nn.functional as F
import yaml

from coherence_llm.memory import FoldKVCache, FoldKVConfig, apply_rope, rope_cos_sin

REPO_ROOT = Path(__file__).resolve().parents[1]
CLAIM_MAP_PATH = REPO_ROOT / "CLAIM_THEOREM_MAP.yaml"
BLESSED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _import_symbol(dotted: str):
    mod_name, attr = dotted.rsplit(".", 1)
    mod = importlib.import_module(mod_name)
    assert hasattr(mod, attr), f"Missing exported symbol {dotted}"
    return getattr(mod, attr)


def _strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def test_fold_kv_archived_needle_retrieval_beats_window_only() -> None:
    """Core virtual-memory claim: archived needle block is unfolded via 4-bit clean IR radar whereas window_only drops it."""
    torch.manual_seed(31)
    head_dim = 32
    block_size = 8
    # Frequencies spanning fast UV to slow IR
    inv_freq = 1.0 / (10000.0 ** (torch.arange(0, head_dim, 2, dtype=torch.float32) / head_dim))

    # Build a synthetic key/value stream: 2 sinks + 6 blocks (48 tokens) + 8-token hot window = 58 tokens
    # Plant a strong IR-aligned needle key & distinctive value inside archived block 0 (tokens 2..9)
    n_tok = 58
    pos = torch.arange(0, n_tok, dtype=torch.float32)
    cos, sin = rope_cos_sin(inv_freq, pos)

    k_pre = 0.05 * torch.randn(1, 1, n_tok, head_dim)
    v_stream = 0.05 * torch.randn(1, 1, n_tok, head_dim)

    # Identify pure IR coordinates (slowest rotary pair, last dims of each half)
    cache_fold = FoldKVCache(
        num_layers=1,
        head_dim=head_dim,
        config=FoldKVConfig(block_size=block_size, sink_tokens=2, window_size=8, k_unfold=2, cold_bits=3),
        inv_freq=inv_freq,
    )
    ir_idx = torch.nonzero(cache_fold.ir_mask, as_tuple=False).squeeze(-1)
    assert ir_idx.numel() >= 4

    needle_k = torch.zeros(head_dim)
    needle_k[ir_idx[-2:]] = 3.0
    needle_v = torch.zeros(head_dim)
    needle_v[0] = 10.0

    # Plant needle across block 0 (positions 2..9) so it gets archived past the hot window
    k_pre[0, 0, 2:10, :] = needle_k
    v_stream[0, 0, 2:10, :] = needle_v

    k_lab = apply_rope(k_pre, cos.view(1, 1, n_tok, head_dim), sin.view(1, 1, n_tok, head_dim))
    cache_fold.update(k_lab, v_stream, 0)
    layer_fold = cache_fold.get_layer(0)
    assert layer_fold.num_archived_blocks >= 5

    # Compare against window_only baseline (k_unfold = 0)
    cache_win = FoldKVCache(
        num_layers=1,
        head_dim=head_dim,
        config=FoldKVConfig(block_size=block_size, sink_tokens=2, window_size=8, k_unfold=0, cold_bits=3),
        inv_freq=inv_freq,
    )
    cache_win.update(k_lab, v_stream, 0)
    layer_win = cache_win.get_layer(0)

    # Query at final position aligned with the needle IR signature
    q_pre = torch.zeros(1, 1, 1, head_dim)
    q_pre[0, 0, 0, ir_idx[-2:]] = 3.0
    q_lab = apply_rope(q_pre, cos[-1:].view(1, 1, 1, head_dim), sin[-1:].view(1, 1, 1, head_dim))

    scaling = 1.0 / math.sqrt(head_dim)

    def _run_attention(layer) -> torch.Tensor:
        k_sw, v_sw = layer.get_hot_sw_kv()
        sc_sw = torch.matmul(q_lab, k_sw.transpose(-2, -1)) * scaling
        top_blk = layer.select_blocks(q_lab, scaling=scaling)
        if top_blk.shape[-1] == 0:
            return torch.matmul(F.softmax(sc_sw, dim=-1), v_sw)
        k_unf, v_unf = layer.unfold_blocks(top_blk, device=q_lab.device, dtype=q_lab.dtype)
        sc_unf = torch.einsum("bhld,bhlud->bhlu", q_lab, k_unf) * scaling
        probs = F.softmax(torch.cat([sc_sw, sc_unf], dim=-1), dim=-1)
        out_sw = torch.matmul(probs[..., : k_sw.shape[2]], v_sw)
        out_unf = torch.einsum("bhlu,bhlud->bhld", probs[..., k_sw.shape[2] :], v_unf)
        return out_sw + out_unf

    out_fold = _run_attention(layer_fold).reshape(-1)
    out_win = _run_attention(layer_win).reshape(-1)

    cos_fold = float(F.cosine_similarity(out_fold.unsqueeze(0), needle_v.unsqueeze(0)).item())
    cos_win = float(F.cosine_similarity(out_win.unsqueeze(0), needle_v.unsqueeze(0)).item())
    assert cos_fold > 0.90, f"FoldKVCache failed to recover archived needle: cos={cos_fold}"
    assert cos_win < 0.25, f"Window-only unexpectedly recovered evicted needle: cos={cos_win}"

    # Verify Lean Theorem 2(c) Dirichlet-kernel Nyquist attenuation identity numerically
    B = 8
    c = torch.tensor([1.3, -0.7], dtype=torch.float64)
    for omega in (0.0, 0.05, math.pi / 4, 2.0 * math.pi / B):
        angles = torch.arange(B, dtype=torch.float64) * omega
        rot_x = torch.cos(angles) * c[0] - torch.sin(angles) * c[1]
        rot_y = torch.sin(angles) * c[0] + torch.cos(angles) * c[1]
        blk_norm_sq = float((rot_x.mean() ** 2 + rot_y.mean() ** 2).item())
        lhs = (B**2) * (math.sin(omega / 2.0) ** 2) * blk_norm_sq
        rhs = (math.sin(B * omega / 2.0) ** 2) * float((c[0] ** 2 + c[1] ** 2).item())
        assert abs(lhs - rhs) < 1e-12
        if abs(omega - 2.0 * math.pi / B) < 1e-12:
            assert blk_norm_sq < 1e-12  # Exact Nyquist destructive cancellation


def test_claim_theorem_map_symbols_receipts_and_tests_exist() -> None:
    """Every mechanism in CLAIM_THEOREM_MAP.yaml must resolve to live Python symbols, valid Gate JSONs, and real tests."""
    assert CLAIM_MAP_PATH.exists(), f"Missing {CLAIM_MAP_PATH}"
    data = yaml.safe_load(CLAIM_MAP_PATH.read_text())
    mechanisms = data["mechanisms"]
    assert len(mechanisms) >= 14

    for mech in mechanisms:
        mid = mech["id"]
        assert mech.get("symbols"), f"Mechanism {mid} has no symbols"
        for sym in mech["symbols"]:
            _import_symbol(sym)

        assert mech.get("empirical_receipts"), f"Mechanism {mid} has no empirical receipts"
        for rel_json in mech["empirical_receipts"]:
            jpath = REPO_ROOT / rel_json
            assert jpath.exists(), f"Missing Gate JSON {rel_json} for {mid}"
            parsed = json.loads(jpath.read_text())
            assert isinstance(parsed, dict) and len(parsed) > 0

        assert mech.get("tests"), f"Mechanism {mid} has no linked tests"
        for test_ref in mech["tests"]:
            rel_py, fn_name = test_ref.split("::")
            py_path = REPO_ROOT / rel_py
            assert py_path.exists(), f"Missing test file {rel_py} for {mid}"
            src = py_path.read_text()
            assert f"def {fn_name}(" in src, f"Missing test function {fn_name} in {rel_py} for {mid}"


def test_claim_theorem_map_lean_proofs_and_foundation_registry() -> None:
    """When sibling Foundation repo is present, verify every linked Lean theorem has 0 sorry and is kernel-registered."""
    data = yaml.safe_load(CLAIM_MAP_PATH.read_text())
    foundation_dir = (REPO_ROOT / data["foundation_repo"]).resolve()
    registry_path = (REPO_ROOT / data["foundation_registry"]).resolve()

    if not foundation_dir.exists() or not registry_path.exists():
        pytest.skip("Sibling Foundation repository not present in standalone checkout.")

    reg = yaml.safe_load(registry_path.read_text())
    nodes_by_decl = {n["decl"]: n for n in reg["nodes"]}

    checked_theorems = 0
    for mech in data["mechanisms"]:
        for thm in mech["formal_backing"]["theorems"]:
            decl = thm["decl"]
            rel_lean = thm["file"]
            expected_kind = thm["kind"]
            short_name = decl.rsplit(".", 1)[-1]

            lean_path = foundation_dir / rel_lean
            assert lean_path.exists(), f"Missing Lean file {lean_path} for {decl}"
            code = _strip_lean_comments(lean_path.read_text())
            assert re.search(rf"\b(theorem|def|noncomputable def)\s+{re.escape(short_name)}\b", code), (
                f"Declaration {short_name} not found in {rel_lean}"
            )
            assert not re.search(r"\bsorry\b", code), f"Found sorry in linked Lean file {rel_lean}"

            assert decl in nodes_by_decl, (
                f"Theorem {decl} not found in Foundation generated/registry.yaml "
                f"(run `lake --no-cache exe gen_views` in foundation/)"
            )
            node = nodes_by_decl[decl]
            assert node["sorry"] is False, f"Registry marks {decl} as sorry=True"
            assert node["kind"] == expected_kind, (
                f"Registry kind mismatch for {decl}: expected {expected_kind}, got {node['kind']}"
            )
            axioms = set(node.get("axiom_basis", []))
            assert axioms.issubset(BLESSED_AXIOMS), (
                f"Unblessed axioms for {decl}: {axioms - BLESSED_AXIOMS}"
            )
            checked_theorems += 1

    assert checked_theorems >= 25
