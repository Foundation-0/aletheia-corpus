"""Native PEFT LoRA support, PhaseLoRA 1-bit E8 STE training, and KV-Invariant Skill LoRA helpers.

Key features:
1. Exact O(r * d) unmerged PEFT effective ||W_O + sum_a s_a B_a A_a||_2 column-norm extraction
   (zero full-matrix materialization, hot-swap adapter aware).
2. STEPhaseAttnCache: Zero-monkey-patch differentiable Straight-Through Estimator (STE) cache
   for self-distilled PhaseLoRA training through Pre-RoPE Gauge + RH128 + E8-256 / VQ4D / llama.cpp E8.
3. KV-Invariant Skill LoRA certification for Shared-Carrier Hippocampal Swarm Memory handoff.
"""

from __future__ import annotations

import math
from typing import Any

import torch
import torch.nn as nn

from phase_attn.gauge import rope_rewind, rope_unwind
from phase_attn.lattices import LatticeSpec, get_codebook, make_randomized_hadamard

try:
    from transformers.cache_utils import Cache as _HFCacheBase
except Exception:  # pragma: no cover
    class _HFCacheBase:  # type: ignore[no-redef]
        pass


KV_INVARIANT_TARGET_MODULES: tuple[str, ...] = (
    "q_proj",
    "o_proj",
    "gate_proj",
    "up_proj",
    "down_proj",
)

PHASE_LORA_TARGET_MODULES: tuple[str, ...] = (
    "q_proj",
    "k_proj",
    "v_proj",
    "o_proj",
)


def unwrap_backbone(model: Any) -> Any:
    """Return the inner transformer backbone (`model.model`) for both plain HF models and PEFT PeftModels."""
    cur = model
    if hasattr(cur, "get_base_model"):
        try:
            cur = cur.get_base_model()
        except Exception:
            pass
    if hasattr(cur, "base_model") and hasattr(cur.base_model, "model"):
        cur = cur.base_model.model
    if hasattr(cur, "model") and hasattr(cur.model, "layers"):
        return cur.model
    if hasattr(cur, "layers"):
        return cur
    raise AttributeError(f"Could not locate transformer backbone layers on {type(model).__name__}")


def effective_linear_column_norms(module: nn.Module) -> torch.Tensor:
    """Compute exact column L2 norms ||W_eff[:, c]||_2 for nn.Linear or unmerged PEFT LoraLayer.

    Uses the exact O(r * D_out * D_in) algebraic identity without materializing W_0 + B @ A:
        ||W_0[:, c] + (B @ A)[:, c]||_2^2
            = ||W_0[:, c]||_2^2 + 2 * ((B^T W_0) * A).sum(0) + (A * ((B^T B) @ A)).sum(0)
    """
    is_peft_lora = hasattr(module, "base_layer") and hasattr(module, "lora_A") and hasattr(module, "lora_B")
    if not is_peft_lora:
        w = module.weight.detach().float()
        return w.pow(2).sum(dim=0).sqrt()

    base_w = module.base_layer.weight.detach().float()  # [D_out, D_in]
    base_n2 = base_w.pow(2).sum(dim=0)

    # If adapters are disabled or already merged into base_layer.weight, base_w IS W_eff.
    if getattr(module, "disable_adapters", False) or getattr(module, "merged", False):
        return base_n2.sqrt()

    active = getattr(module, "active_adapters", None)
    if active is None:
        act_one = getattr(module, "active_adapter", None)
        active = [act_one] if isinstance(act_one, str) else list(act_one or [])
    elif isinstance(active, str):
        active = [active]

    merged_adapters = set(getattr(module, "merged_adapters", []) or [])
    lora_a_dict = module.lora_A
    lora_b_dict = module.lora_B
    scaling_dict = getattr(module, "scaling", {})

    b_parts: list[torch.Tensor] = []
    a_parts: list[torch.Tensor] = []
    for name in active:
        if name in merged_adapters:
            continue
        if name not in lora_a_dict or name not in lora_b_dict:
            continue
        a_w = lora_a_dict[name].weight.detach().float()  # [r, D_in]
        b_w = lora_b_dict[name].weight.detach().float()  # [D_out, r]
        scale = float(scaling_dict.get(name, 1.0))
        if scale == 0.0:
            continue
        b_parts.append(b_w)
        a_parts.append(a_w * scale)

    if not b_parts:
        return base_n2.sqrt()

    b_cat = torch.cat(b_parts, dim=1)  # [D_out, R]
    a_cat = torch.cat(a_parts, dim=0)  # [R, D_in]
    btw = b_cat.T @ base_w             # [R, D_in]
    btb = b_cat.T @ b_cat              # [R, R]
    cross = 2.0 * (btw * a_cat).sum(dim=0)
    delta_n2 = (a_cat * (btb @ a_cat)).sum(dim=0)
    return (base_n2 + cross + delta_n2).clamp(min=0.0).sqrt()


def is_kv_invariant_lora(model: Any) -> tuple[bool, list[str]]:
    """Verify that active LoRA adapters do NOT mutate k_proj or v_proj (safe for zero-re-prefill handoff).

    Returns (is_invariant, violating_module_names).
    """
    violations: list[str] = []
    for full_name, mod in model.named_modules():
        if not (hasattr(mod, "base_layer") and hasattr(mod, "lora_A") and hasattr(mod, "lora_B")):
            continue
        leaf = full_name.rsplit(".", 1)[-1]
        if leaf not in ("k_proj", "v_proj"):
            continue
        if getattr(mod, "disable_adapters", False):
            continue
        active = getattr(mod, "active_adapters", [])
        if isinstance(active, str):
            active = [active]
        for a_name in active:
            if a_name in mod.lora_A and a_name in mod.lora_B:
                scale = float(getattr(mod, "scaling", {}).get(a_name, 1.0))
                if scale != 0.0 and mod.lora_B[a_name].weight.detach().abs().max().item() > 0.0:
                    violations.append(f"{full_name}[{a_name}]")
    return (len(violations) == 0), violations


def ste_lattice_quantize(x: torch.Tensor, spec: LatticeSpec) -> tuple[torch.Tensor, torch.Tensor]:
    """Differentiable Straight-Through Estimator (STE) spherical lattice quantization.

    Args:
        x: [..., D] float32 tensor where D is divisible by spec.block_dim.
        spec: LatticeSpec (e.g. e8_256, vq4d_256, vq4d_64).

    Returns:
        (x_ste, align_mse): x_ste has exact forward quantized value and identity backward gradient;
        align_mse is the normalized lattice alignment MSE ||x_norm - q_norm||_2^2.
    """
    rms = x.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp(min=1e-6)
    xn = x / rms
    orig_shape = xn.shape
    blocks = xn.reshape(-1, spec.block_dim)
    cb = spec.codebook.to(device=x.device, dtype=torch.float32)
    cn2 = spec.norm2.to(device=x.device, dtype=torch.float32)
    with torch.no_grad():
        idx = (2.0 * (blocks @ cb.T) - cn2[None, :]).argmax(dim=-1)
        q_norm = cb[idx].reshape(orig_shape)
    align_mse = (xn - q_norm.detach()).pow(2).mean()
    x_q = q_norm * rms
    x_ste = x + (x_q - x).detach()
    return x_ste, align_mse


def ste_llamacpp_e8_quantize(x: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    """Differentiable STE matching native llama.cpp GGML_TYPE_PHASE_E8 (1.125 bpe, 240-root E8).

    Matches ggml_quants.c quantize_row_phase_e8_ref 1:1:
      - Block-128 exact Sylvester Hadamard (unrandomized sign-1)
      - Exact O(8) Conway-Sloane nearest 240-root E8 shell (112 D8 + 128 even-parity spinor)
      - Optimal LSQ block-128 FP16 scale
    """
    orig_shape = x.shape
    d = orig_shape[-1]
    if d % 128 != 0:
        raise ValueError(f"llamacpp_phase_e8 requires dim divisible by 128, got {d}")

    # Pure Sylvester Hadamard H_128 (matches llama.cpp phase_e8!)
    h128 = _sylvester_hadamard_128(x.device)
    x_blk = x.reshape(-1, 128)
    xh = x_blk @ h128  # [M, 128]
    g = xh.reshape(-1, 16, 8)  # 16 8D vectors per block-128

    with torch.no_grad():
        # D8 best: top-2 magnitude indices, sign(v_i), sign(v_j)
        abs_g = g.abs()
        top2 = abs_g.topk(2, dim=-1).indices  # [M, 16, 2]
        d8 = torch.zeros_like(g)
        s0 = torch.where(g.gather(-1, top2[..., 0:1]) >= 0, 1.0, -1.0)
        s1 = torch.where(g.gather(-1, top2[..., 1:2]) >= 0, 1.0, -1.0)
        d8.scatter_(-1, top2[..., 0:1], s0 * (1.0 / math.sqrt(2.0)))
        d8.scatter_(-1, top2[..., 1:2], s1 * (1.0 / math.sqrt(2.0)))
        dot_d8 = (g * d8).sum(dim=-1, keepdim=True)

        # Even-parity half-integer spinor best: sign(g) * 1/sqrt(8), flip min |g| if odd negs
        sgn = torch.where(g >= 0, 1.0, -1.0)
        odd = ((sgn < 0).sum(dim=-1, keepdim=True) % 2) == 1
        min_idx = abs_g.argmin(dim=-1, keepdim=True)
        flip = torch.ones_like(sgn)
        flip.scatter_(-1, min_idx, -1.0)
        sgn_even = torch.where(odd, sgn * flip, sgn)
        sp = sgn_even * (1.0 / math.sqrt(8.0))
        dot_sp = (g * sp).sum(dim=-1, keepdim=True)

        unit_e8 = torch.where(dot_d8 >= dot_sp, d8, sp)  # [M, 16, 8], unit norm per 8D vector
        # Optimal LSQ block-128 scale (sum_16 dot(g, u) / 16)
        u_flat = unit_e8.reshape(-1, 128)
        scale = (xh * u_flat).sum(dim=-1, keepdim=True) / 16.0
        scale = scale.to(torch.float16).float()
        q_h = u_flat * scale
        q_blk = q_h @ h128  # H_128 is symmetric orthogonal!
        q_out = q_blk.reshape(orig_shape)

    # Normalized alignment MSE in Hadamard domain
    rms = xh.pow(2).mean(dim=-1, keepdim=True).sqrt().clamp(min=1e-6)
    align_mse = ((xh / rms) - (q_h.detach() / rms)).pow(2).mean()
    x_ste = x + (q_out - x).detach()
    return x_ste, align_mse


_H128_CACHE: dict[torch.device, torch.Tensor] = {}


def _sylvester_hadamard_128(device: torch.device) -> torch.Tensor:
    if device in _H128_CACHE:
        return _H128_CACHE[device]
    h = torch.tensor([[1.0]], dtype=torch.float32, device=device)
    while h.shape[0] < 128:
        h = torch.cat([torch.cat([h, h], dim=1), torch.cat([h, -h], dim=1)], dim=0)
    h = h / math.sqrt(128.0)
    _H128_CACHE[device] = h
    return h


class _STELayerSlot:
    is_sliding: bool = False
    is_linear: bool = False
    is_dummy: bool = False
    is_compileable: bool = False

    def __init__(self, parent: "STEPhaseAttnCache", layer_idx: int) -> None:
        self.parent = parent
        self.layer_idx = layer_idx
        self.seq_len = 0

    def get_seq_length(self) -> int:
        return self.seq_len

    def get_max_cache_shape(self) -> int | None:
        return None

    def get_mask_sizes(self, cache_position: torch.Tensor | int) -> tuple[int, int]:
        q_len = int(cache_position) if isinstance(cache_position, int) else int(cache_position.shape[0])
        return self.seq_len + q_len, 0

    @property
    def is_initialized(self) -> bool:
        return self.seq_len > 0

    def update(
        self,
        key_states: torch.Tensor,
        value_states: torch.Tensor,
        cache_kwargs: dict[str, Any] | None = None,
        **_extra: Any,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        return self.parent.update(key_states, value_states, self.layer_idx, cache_kwargs=cache_kwargs)


class STEPhaseAttnCache(_HFCacheBase):
    """Differentiable Straight-Through Estimator (STE) cache for PhaseLoRA training.

    Drop directly into `model(input_ids, use_cache=True, past_key_values=ste_cache)` during training
    with zero monkey-patching of HuggingFace attention layers.
    """

    is_compileable = False

    def __init__(
        self,
        num_layers: int,
        inv_freq: torch.Tensor,
        wo_norms: list[torch.Tensor],
        key_mode: str = "e8_256",
        value_mode: str = "e8_256",
        sink_tokens: int = 4,
        rope_style: str = "split_half",
        waterfill_alpha: float = 0.25,
    ) -> None:
        self.num_layers = num_layers
        self.inv_freq = inv_freq.detach().float()
        self.wo_norms = [w.detach().float() for w in wo_norms]
        self.key_mode = key_mode
        self.value_mode = value_mode
        self.sink_tokens = sink_tokens
        self.rope_style = rope_style
        self.waterfill_alpha = waterfill_alpha
        self.k_spec = None if key_mode == "llamacpp_phase_e8" else get_codebook(key_mode)
        self.v_spec = None if value_mode == "llamacpp_phase_e8" else get_codebook(value_mode)
        self.align_losses: list[torch.Tensor] = []
        self.layers = [_STELayerSlot(self, i) for i in range(num_layers)]
        self._layers = self.layers

    @classmethod
    def from_model(
        cls,
        model: Any,
        key_mode: str = "e8_256",
        value_mode: str = "e8_256",
        sink_tokens: int = 4,
        rope_style: str = "split_half",
    ) -> "STEPhaseAttnCache":
        from phase_attn.gauge import extract_wo_column_norms

        backbone = unwrap_backbone(model)
        inv_freq = backbone.rotary_emb.inv_freq.detach().float()
        wo_norms = extract_wo_column_norms(model)
        return cls(
            num_layers=len(backbone.layers),
            inv_freq=inv_freq,
            wo_norms=wo_norms,
            key_mode=key_mode,
            value_mode=value_mode,
            sink_tokens=sink_tokens,
            rope_style=rope_style,
        )

    def get_seq_length(self, layer_idx: int = 0) -> int:
        return self._layers[layer_idx].seq_len if layer_idx < len(self._layers) else 0

    def get_max_cache_shape(self) -> int | None:
        return None

    def get_mask_sizes(self, cache_position: torch.Tensor | int, layer_idx: int) -> tuple[int, int]:
        q_len = int(cache_position) if isinstance(cache_position, int) else int(cache_position.shape[0])
        return self.get_seq_length(layer_idx) + q_len, 0

    @property
    def is_initialized(self) -> bool:
        return bool(self._layers and self._layers[0].seq_len > 0)

    def __len__(self) -> int:
        return len(self._layers)

    def mean_align_loss(self) -> torch.Tensor:
        if not self.align_losses:
            return torch.tensor(0.0)
        return torch.stack(self.align_losses).mean()

    def update(
        self,
        key_states: torch.Tensor,
        value_states: torch.Tensor,
        layer_idx: int,
        cache_kwargs: dict[str, Any] | None = None,
        **_extra: Any,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        t = key_states.shape[2]
        self._layers[layer_idx].seq_len += t
        if t <= self.sink_tokens:
            return key_states, value_states

        orig_dtype = key_states.dtype
        dev = key_states.device
        hd = key_states.shape[-1]

        k_sink, k_body = key_states[:, :, : self.sink_tokens, :], key_states[:, :, self.sink_tokens :, :]
        v_sink, v_body = value_states[:, :, : self.sink_tokens, :], value_states[:, :, self.sink_tokens :, :]

        # --- Keys ---
        if self.key_mode == "llamacpp_phase_e8":
            # Matches native llama.cpp phase_e8 directly on Post-RoPE block-128 keys
            k_q, lk = ste_llamacpp_e8_quantize(k_body.float())
            k_out = torch.cat([k_sink, k_q.to(orig_dtype)], dim=2)
        else:
            pos = torch.arange(self.sink_tokens, t, device=dev)
            k_pre = rope_unwind(k_body.float(), self.inv_freq, pos, style=self.rope_style)
            mu_k = k_pre.mean(dim=2, keepdim=True)
            dk = k_pre - mu_k
            w_k = dk.detach().pow(2).mean(dim=2, keepdim=True).sqrt().clamp(min=1e-4).pow(-self.waterfill_alpha)
            rh = make_randomized_hadamard(hd).to(device=dev, dtype=torch.float32)
            uk = (dk * w_k) @ rh
            uk_ste, lk = ste_lattice_quantize(uk, self.k_spec)
            k_pre_q = mu_k + (uk_ste @ rh.T) / w_k.clamp(min=1e-4)
            k_post_q = rope_rewind(k_pre_q, self.inv_freq, pos, style=self.rope_style)
            k_out = torch.cat([k_sink, k_post_q.to(orig_dtype)], dim=2)

        # --- Values ---
        if self.value_mode == "llamacpp_phase_e8":
            v_q, lv = ste_llamacpp_e8_quantize(v_body.float())
            v_out = torch.cat([v_sink, v_q.to(orig_dtype)], dim=2)
        else:
            mu_v = v_body.float().mean(dim=2, keepdim=True)
            wo = self.wo_norms[layer_idx].to(device=dev, dtype=torch.float32).view(1, 1, 1, -1).clamp(min=1e-4)
            rh = make_randomized_hadamard(hd).to(device=dev, dtype=torch.float32)
            uv = ((v_body.float() - mu_v) * wo) @ rh
            uv_ste, lv = ste_lattice_quantize(uv, self.v_spec)
            v_q = mu_v + (uv_ste @ rh.T) / wo
            v_out = torch.cat([v_sink, v_q.to(orig_dtype)], dim=2)

        self.align_losses.append(0.5 * (lk + lv))
        return k_out, v_out
