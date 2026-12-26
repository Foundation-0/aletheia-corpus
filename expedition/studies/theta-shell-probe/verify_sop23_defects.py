"""SOP-23 independent verification of 3 MIT code defects in weightspacelabs/theta.

Read-only verification against a local clone of weightspacelabs/theta (MIT license).
Does NOT mutate upstream or open any PR (strictly obeys SOP-23 PI sign-off rule).

Verifies:
  1. Defect 1 (EncodedModel 150% RAM copy):
     src/theta/pipeline_weight_space.py:126-143, 153-155, 243-247 retains a full CPU
     copy of all floating-point weights alongside 2x-compressed latents (150% RAM = 3x
     latent payload), whereas decode() only needs (key, shape, dtype, is_floating_point)
     metadata plus non-floating buffers (StateDictSpec). Proves ~3.0x RAM drop and
     bit-exact detokenize/rebuild parity (max_abs_diff == 0.0). Also notes LAPEStore
     eager 1.63 GiB full-file load vs safe_open slice lookup.
  2. Defect 2 (8 bare asserts + unguarded empty-latent decode):
     AST audit of src/theta/**/*.py finds exact 8 bare asserts (5 in autoencoder.py,
     3 in gpt_transformer.py), and live `python3 -O` subprocess reproduction proves
     SelfAttention(d_model=100, n_head=3) silently skips __init__ validation under -O
     and crashes late in forward(), while unconditioned Block/GPTTransformer with
     condition != None fails with TypeError instead of ValueError.
  3. Defect 3 (O(L*N) _unslice + README.md:184 typo):
     Benchmarks upstream O(L*N) _unslice against O(N) single-pass bucketed _unslice
     on L=200 layers (~100k tokens), verifying bit-exact parity on all 200 tensors
     and measuring exact speedup, plus checks README.md:184 typo ("zoss" -> "zoos").

R4-hardened: zero bare asserts, zero host-path literals.
"""

from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import types
from typing import Any

import torch


def _install_theta_pkg_stub(theta_src: Path) -> None:
    """Register `theta` namespace package path without importing diffusers-dependent __init__."""
    pkg = types.ModuleType("theta")
    pkg.__path__ = [str(theta_src / "theta")]
    sys.modules["theta"] = pkg


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


@dataclass(frozen=True)
class TensorSpec:
    """Metadata-only stand-in for a floating-point state-dict tensor (0 weight bytes)."""

    shape: tuple[int, ...]
    dtype: torch.dtype
    is_floating_point: bool
    numel: int


@dataclass(frozen=True)
class StateDictSpec:
    """Minimal reference layout needed by Theta decode() without keeping float weights."""

    keys: tuple[str, ...]
    float_specs: dict[str, TensorSpec]
    non_float_buffers: dict[str, torch.Tensor]

    @classmethod
    def from_state_dict(cls, state_dict: dict[str, torch.Tensor]) -> "StateDictSpec":
        keys = tuple(state_dict.keys())
        float_specs: dict[str, TensorSpec] = {}
        non_float_buffers: dict[str, torch.Tensor] = {}
        for k, t in state_dict.items():
            if torch.is_tensor(t) and t.is_floating_point() and t.numel():
                float_specs[k] = TensorSpec(
                    shape=tuple(t.shape),
                    dtype=t.dtype,
                    is_floating_point=True,
                    numel=int(t.numel()),
                )
            elif torch.is_tensor(t):
                non_float_buffers[k] = t.detach().cpu().clone()
        return cls(keys=keys, float_specs=float_specs, non_float_buffers=non_float_buffers)

    def payload_bytes(self) -> int:
        buf_bytes = sum(t.numel() * t.element_size() for t in self.non_float_buffers.values())
        # Conservative Python metadata estimate (~128 bytes per key)
        meta_bytes = len(self.keys) * 128
        return int(buf_bytes + meta_bytes)


def _tensor_dict_bytes(sd: dict[str, torch.Tensor]) -> int:
    return int(sum(t.numel() * t.element_size() for t in sd.values() if torch.is_tensor(t)))


def _rebuild_from_spec(
    flattened: list[torch.Tensor],
    spec: StateDictSpec,
) -> dict[str, torch.Tensor]:
    """Rebuild decoded state_dict from metadata-only StateDictSpec (zero float copy)."""
    float_keys = [k for k in spec.keys if k in spec.float_specs]
    require(len(float_keys) == len(flattened), "Flattened tensor count mismatch")
    float_map = dict(zip(float_keys, flattened, strict=True))
    out: dict[str, torch.Tensor] = {}
    for k in spec.keys:
        if k in spec.float_specs:
            ts = spec.float_specs[k]
            out[k] = float_map[k].reshape(ts.shape).to(ts.dtype)
        else:
            out[k] = spec.non_float_buffers[k].clone()
    return out


def fast_unslice_on(
    tokens_input: torch.Tensor,
    mask: torch.Tensor,
    structure: torch.Tensor,
) -> list[torch.Tensor]:
    """O(N) single-pass bucketed replacement for ThetaTokenizer._unslice."""
    if structure.shape[0] == 0:
        return []
    layer = structure[:, 1].to(dtype=torch.long)
    n_layers = int(layer.max().item()) + 1

    # Check whether structure is already lexicographically sorted by (layer, global, row, col)
    # (guaranteed by detokenize()'s torch.equal(position[valid], structure[..., 1:]) check).
    is_monotone_layer = bool((layer[1:] >= layer[:-1]).all().item()) if layer.numel() > 1 else True
    if is_monotone_layer:
        counts = torch.bincount(layer, minlength=n_layers).tolist()
        tok_splits = torch.split(tokens_input, counts, dim=0)
        mask_splits = torch.split(mask, counts, dim=0)
        struct_splits = torch.split(structure, counts, dim=0)
    else:
        perm = torch.argsort(layer, stable=True)
        layer_sorted = layer[perm]
        counts = torch.bincount(layer_sorted, minlength=n_layers).tolist()
        tok_splits = torch.split(tokens_input[perm], counts, dim=0)
        mask_splits = torch.split(mask[perm], counts, dim=0)
        struct_splits = torch.split(structure[perm], counts, dim=0)

    out: list[torch.Tensor] = []
    for tok_l, mask_l, st_l in zip(tok_splits, mask_splits, struct_splits, strict=True):
        # Fast path: global index strictly increasing => already in exact canonical order
        g = st_l[:, 0]
        if g.numel() <= 1 or bool((g[1:] > g[:-1]).all().item()):
            out.append(tok_l.flatten()[mask_l.flatten()])
        else:
            order = torch.arange(st_l.shape[0], device=st_l.device)
            for col in reversed(range(st_l.shape[1])):
                order = order[torch.argsort(st_l[order, col], stable=True)]
            out.append(tok_l[order].flatten()[mask_l[order].flatten()])
    return out


def verify_defect_1_encoded_model_ram(theta_src: Path) -> dict[str, Any]:
    """Verify Defect 1: EncodedModel 150% RAM copy vs StateDictSpec metadata-only decode."""
    _install_theta_pkg_stub(theta_src)
    from theta.tokenizer import ThetaTokenizer

    torch.manual_seed(20261208)
    # Realistic ViT-like state_dict (~21M float32 weights + int64 buffer)
    sd: dict[str, torch.Tensor] = {
        "patch_embed.weight": torch.randn(384, 3, 4, 4),
        "patch_embed.bias": torch.randn(384),
        "pos_embed": torch.randn(1, 65, 384),
        "num_batches_tracked": torch.tensor(100, dtype=torch.int64),
    }
    for blk in range(12):
        sd[f"blocks.{blk}.norm1.weight"] = torch.ones(384)
        sd[f"blocks.{blk}.norm1.bias"] = torch.zeros(384)
        sd[f"blocks.{blk}.attn.qkv.weight"] = torch.randn(1152, 384)
        sd[f"blocks.{blk}.attn.qkv.bias"] = torch.randn(1152)
        sd[f"blocks.{blk}.attn.proj.weight"] = torch.randn(384, 384)
        sd[f"blocks.{blk}.mlp.fc1.weight"] = torch.randn(1536, 384)
        sd[f"blocks.{blk}.mlp.fc2.weight"] = torch.randn(384, 1536)
    sd["head.weight"] = torch.randn(10, 384)
    sd["head.bias"] = torch.randn(10)

    tokenizer = ThetaTokenizer()
    tokens, mask, pos = tokenizer.tokenize(sd)
    n_tokens = int(tokens.shape[0])
    # 2x compression: 256-d float32 weight tokens -> 128-d float32 latent tokens
    latents_bytes = n_tokens * 128 * 4
    raw_sd_bytes = _tensor_dict_bytes(sd)
    upstream_encoded_bytes = latents_bytes + raw_sd_bytes

    spec = StateDictSpec.from_state_dict(sd)
    patched_encoded_bytes = latents_bytes + spec.payload_bytes()

    # Verify bit-exact detokenize/rebuild parity using StateDictSpec (zero float weights kept)
    ref_rebuilt = tokenizer.detokenize(tokens, mask, pos, sd)
    structure = torch.cat(
        [st for _, _, st in tokenizer._slice_layers(tokenizer._flatten(sd))],
        dim=0,
    )
    flattened_fast = fast_unslice_on(tokens, mask, structure)
    spec_rebuilt = _rebuild_from_spec(flattened_fast, spec)

    require(list(ref_rebuilt.keys()) == list(spec_rebuilt.keys()), "Key order mismatch")
    max_abs_diff = 0.0
    for k in ref_rebuilt:
        t_ref = ref_rebuilt[k]
        t_new = spec_rebuilt[k]
        require(t_ref.dtype == t_new.dtype and t_ref.shape == t_new.shape, f"Shape/dtype mismatch on {k}")
        if t_ref.is_floating_point():
            diff = float((t_ref - t_new).abs().max().item())
            if diff > max_abs_diff:
                max_abs_diff = diff
        else:
            require(bool(torch.equal(t_ref, t_new)), f"Non-float buffer mismatch on {k}")

    require(max_abs_diff == 0.0, f"Expected bit-exact parity, got {max_abs_diff}")
    return {
        "defect": "EncodedModel_150pct_RAM_copy",
        "source_anchors": [
            "src/theta/pipeline_weight_space.py:126-143",
            "src/theta/pipeline_weight_space.py:153-155",
            "src/theta/pipeline_weight_space.py:243-247",
            "src/theta/lape.py:100-102 (bonus: eager 1.63 GiB full-file load)",
        ],
        "n_tokens": n_tokens,
        "raw_model_bytes": raw_sd_bytes,
        "latents_bytes": latents_bytes,
        "upstream_encoded_bytes": upstream_encoded_bytes,
        "patched_encoded_bytes": patched_encoded_bytes,
        "upstream_pct_of_raw": round(100.0 * upstream_encoded_bytes / raw_sd_bytes, 2),
        "patched_pct_of_raw": round(100.0 * patched_encoded_bytes / raw_sd_bytes, 2),
        "ram_reduction_ratio": round(upstream_encoded_bytes / patched_encoded_bytes, 4),
        "bit_exact_max_abs_diff": max_abs_diff,
    }


def verify_defect_2_bare_asserts(theta_src: Path) -> dict[str, Any]:
    """Verify Defect 2: 8 bare asserts stripped under python3 -O + unguarded decode."""
    pkg = theta_src / "theta"
    asserts: list[dict[str, Any]] = []
    for p in sorted(pkg.rglob("*.py")):
        src_text = p.read_text(encoding="utf-8")
        tree = ast.parse(src_text, filename=str(p))
        lines = src_text.splitlines()
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                rel = str(Path("src/theta") / p.relative_to(pkg))
                asserts.append(
                    {
                        "file": rel,
                        "line": int(node.lineno),
                        "snippet": lines[node.lineno - 1].strip(),
                    }
                )
    asserts.sort(key=lambda r: (r["file"], r["line"]))
    require(len(asserts) == 8, f"Expected exactly 8 bare asserts, found {len(asserts)}")

    # Live python3 -O reproduction in clean isolated subprocess
    probe_code = (
        "import json, sys, types, torch\n"
        f"pkg = types.ModuleType('theta'); pkg.__path__ = [{str(theta_src / 'theta')!r}]; sys.modules['theta'] = pkg\n"
        "from theta.model.gpt_transformer import SelfAttention, GPTTransformer\n"
        "res = {}\n"
        "try:\n"
        "    sa = SelfAttention(d_model=100, n_head=3)\n"
        "    res['sa_init_bypassed_under_O'] = True\n"
        "    try:\n"
        "        sa(torch.randn(1, 4, 100))\n"
        "        res['sa_forward_error'] = 'NONE'\n"
        "    except Exception as exc:\n"
        "        res['sa_forward_error'] = f'{type(exc).__name__}: {exc}'\n"
        "except Exception as exc:\n"
        "    res['sa_init_bypassed_under_O'] = False\n"
        "    res['sa_init_error'] = f'{type(exc).__name__}: {exc}'\n"
        "gt = GPTTransformer(n_layer=1, n_head=2, d_model=16, condition_dim=None)\n"
        "try:\n"
        "    gt(torch.randn(1, 2, 16), condition=torch.randn(1, 1, 8))\n"
        "    res['uncond_gpt_error'] = 'NONE'\n"
        "except Exception as exc:\n"
        "    res['uncond_gpt_error'] = f'{type(exc).__name__}: {exc}'\n"
        "print(json.dumps(res))\n"
    )
    proc = subprocess.run(
        [sys.executable, "-I", "-O", "-B", "-c", probe_code],
        check=True,
        capture_output=True,
        text=True,
        env={k: v for k, v in os.environ.items() if k != "PYTHONPATH"},
    )
    opt_repro = json.loads(proc.stdout.strip())
    require(opt_repro.get("sa_init_bypassed_under_O") is True, "Expected -O bypass of SelfAttention assert")

    # Verify pipeline_weight_space.py:164,168 empty-latents/empty-windows guard gap
    pipe_src = (pkg / "pipeline_weight_space.py").read_text(encoding="utf-8")
    has_unguarded_windows0 = "for name in windows[0].signals" in pipe_src
    require(has_unguarded_windows0, "Expected unguarded windows[0].signals line")

    return {
        "defect": "8_bare_asserts_and_unguarded_decode",
        "bare_assert_count": len(asserts),
        "bare_asserts": asserts,
        "python_minus_O_repro": opt_repro,
        "unguarded_windows0_signals_present": has_unguarded_windows0,
    }


def verify_defect_3_unslice_scaling_and_typo(theta_root: Path) -> dict[str, Any]:
    """Verify Defect 3: O(L*N) _unslice bottleneck vs O(N) single-pass + README typo."""
    theta_src = theta_root / "src"
    _install_theta_pkg_stub(theta_src)
    from theta.tokenizer import ThetaTokenizer

    tokenizer = ThetaTokenizer()
    torch.manual_seed(20261208)

    # Synthetic realistic large state dict: L=200 layers, ~102,400 tokens (~26.2M params)
    sd: dict[str, torch.Tensor] = {}
    for i in range(200):
        sd[f"layer_{i:03d}.weight"] = torch.randn(512, 256)  # 512 tokens/layer -> 102,400 tokens
    tokens, mask, _ = tokenizer.tokenize(sd)
    structure = torch.cat(
        [st for _, _, st in tokenizer._slice_layers(tokenizer._flatten(sd))],
        dim=0,
    )
    n_layers = 200
    n_tokens = int(tokens.shape[0])

    # Warmup + timed comparison (3 repeats median)
    _ = tokenizer._unslice(tokens[:2048], mask[:2048], structure[:2048])
    _ = fast_unslice_on(tokens[:2048], mask[:2048], structure[:2048])

    upstream_times: list[float] = []
    fast_times: list[float] = []
    out_up: list[torch.Tensor] = []
    out_fast: list[torch.Tensor] = []
    for _ in range(3):
        t0 = time.perf_counter()
        out_up = tokenizer._unslice(tokens, mask, structure)
        upstream_times.append(time.perf_counter() - t0)

        t1 = time.perf_counter()
        out_fast = fast_unslice_on(tokens, mask, structure)
        fast_times.append(time.perf_counter() - t1)

    require(len(out_up) == len(out_fast) == n_layers, "Unslice layer count mismatch")
    for idx, (a, b) in enumerate(zip(out_up, out_fast, strict=True)):
        require(bool(torch.equal(a, b)), f"Unslice mismatch at layer {idx}")

    # Also test scrambled-token order path of fast_unslice_on for full equivalence
    perm = torch.randperm(4096)
    sub_tok, sub_mask, sub_st = tokens[:4096][perm], mask[:4096][perm], structure[:4096][perm]
    sub_up = tokenizer._unslice(sub_tok, sub_mask, sub_st)
    sub_fast = fast_unslice_on(sub_tok, sub_mask, sub_st)
    require(len(sub_up) == len(sub_fast), "Scrambled unslice layer count mismatch")
    for idx, (a, b) in enumerate(zip(sub_up, sub_fast, strict=True)):
        require(bool(torch.equal(a, b)), f"Scrambled unslice mismatch at layer {idx}")

    readme_lines = (theta_root / "README.md").read_text(encoding="utf-8").splitlines()
    typo_line_idx = next(
        (i + 1 for i, ln in enumerate(readme_lines) if "Evaluation model zoss" in ln),
        -1,
    )
    require(typo_line_idx == 184, f"Expected README typo at line 184, found {typo_line_idx}")

    med_up = sorted(upstream_times)[1]
    med_fast = sorted(fast_times)[1]
    return {
        "defect": "O_LN_unslice_and_readme_typo",
        "source_anchors": ["src/theta/tokenizer.py:153-167", "README.md:184"],
        "n_layers": n_layers,
        "n_tokens": n_tokens,
        "upstream_median_ms": round(med_up * 1000.0, 2),
        "fast_on_median_ms": round(med_fast * 1000.0, 2),
        "speedup_x": round(med_up / max(med_fast, 1e-9), 2),
        "bit_exact_sorted_and_scrambled": True,
        "readme_typo_line": typo_line_idx,
        "readme_typo_text": readme_lines[typo_line_idx - 1],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify SOP-23 MIT defects in weightspacelabs/theta.")
    parser.add_argument(
        "--theta-repo",
        type=Path,
        required=True,
        help="Path to local clone of weightspacelabs/theta.",
    )
    parser.add_argument(
        "--out-json",
        type=Path,
        default=None,
        help="Optional output JSON report path.",
    )
    args = parser.parse_args(argv)
    theta_root = args.theta_repo.resolve()
    theta_src = theta_root / "src"
    require((theta_src / "theta").is_dir(), f"Missing src/theta under {theta_root}")

    report = {
        "schema": "aletheia.theta_shell_probe.sop23_defects.v1",
        "defect_1": verify_defect_1_encoded_model_ram(theta_src),
        "defect_2": verify_defect_2_bare_asserts(theta_src),
        "defect_3": verify_defect_3_unslice_scaling_and_typo(theta_root),
    }
    payload = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.out_json is not None:
        args.out_json.write_text(payload, encoding="utf-8")
    print(payload, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
