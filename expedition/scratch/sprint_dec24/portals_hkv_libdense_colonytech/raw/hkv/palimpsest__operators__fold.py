"""Trained depth-fold: R19-style shared blocks + per-depth LoRA adapters (§8).

The 10x disk target requires ~2.5x weight reduction beyond int4. Naive
substitution failed (transfer 1.59 — median adjacent-transfer rel err worse
than zero-predictor). The fold must be earned by training: shared blocks
absorb the common structure across layers, per-depth LoRA adapters compensate
for the differences.

Architecture:
  - FoldConfig maps original layer indices to shared block indices
  - FoldedBlock holds shared attention + MLP weights plus per-depth
    LoRA adapters (rank-r B @ A matrices) for each module
  - At depth d mapping to block b: W_effective = W_shared + B_d @ A_d
  - Training aligns folded hidden states to teacher hidden states
    (block-level reconstruction, the Stage B harness adapted)

The naive fold (no adapters) is included as a sanity check — it should
reproduce the failed transfer number.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

import torch
import torch.nn as nn
import torch.nn.functional as F
from transformers.models.qwen2.modeling_qwen2 import (
    Qwen2RMSNorm,
    apply_rotary_pos_emb,
    repeat_kv,
)

from palimpsest.common import set_seed
from palimpsest.operators.fitting import normalized_error


@dataclass
class FoldConfig:
    """Mapping from original layers to shared blocks.

    fold_map: list where fold_map[layer_index] = block_index
    e.g. [0,0,0,1,1,2,2,2,...] means layers 0,1,2 share block 0, etc.
    """
    n_layers: int
    n_blocks: int
    fold_map: list[int]
    lora_rank: int = 8
    lora_alpha: float = 16.0

    @classmethod
    def uniform(cls, n_layers: int, n_blocks: int, lora_rank: int = 8) -> "FoldConfig":
        """Evenly distribute layers across blocks."""
        fold_map = [min(i * n_blocks // n_layers, n_blocks - 1) for i in range(n_layers)]
        return cls(n_layers=n_layers, n_blocks=n_blocks, fold_map=fold_map, lora_rank=lora_rank)

    def depths_for_block(self, block: int) -> list[int]:
        """Original layer indices that map to this block."""
        return [d for d, b in enumerate(self.fold_map) if b == block]


class FoldedLoRA(nn.Module):
    """Per-depth LoRA adapter: W_eff = W_base + B @ A (rank-r).

    B is initialized to zeros, A to small random — so at init W_eff == W_base
    (the shared block weights). Training moves B and A to compensate for
    the differences between original layers that share a block.
    """

    def __init__(self, in_features: int, out_features: int, rank: int, alpha: float):
        super().__init__()
        self.rank = rank
        self.alpha = alpha
        self.scaling = alpha / rank
        self.B = nn.Parameter(torch.zeros(out_features, rank))
        self.A = nn.Parameter(torch.randn(rank, in_features) * 0.02)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        """Apply LoRA delta: x @ A.T @ B.T * scaling."""
        return (x @ self.A.t() @ self.B.t()) * self.scaling

    def delta_weight(self) -> torch.Tensor:
        """Return the rank-r weight delta B @ A (out_features, in_features)."""
        return self.B @ self.A * self.scaling


class FoldedBlock(nn.Module):
    """Shared transformer block with per-depth LoRA adapters.

    Holds one set of attention + MLP weights (shared across all depths
    that map to this block) plus per-depth LoRA adapters for each module.
    Shapes and norms mirror Qwen2 exactly (biased q/k/v, bias-free o/MLP,
    RMSNorm) so a block can represent the mean of its source layers at init.
    """

    def __init__(
        self,
        hidden_size: int,
        n_q: int,
        n_kv: int,
        d_h: int,
        intermediate_size: int,
        depths: list[int],
        lora_rank: int,
        lora_alpha: float,
        norm_eps: float = 1e-6,
    ):
        super().__init__()
        self.hidden_size = hidden_size
        self.n_q = n_q
        self.n_kv = n_kv
        self.d_h = d_h
        self.intermediate_size = intermediate_size
        self.depths = depths

        # Shared attention weights (q/k/v biased, o bias-free — as Qwen2)
        self.q_proj = nn.Linear(hidden_size, n_q * d_h, bias=True)
        self.k_proj = nn.Linear(hidden_size, n_kv * d_h, bias=True)
        self.v_proj = nn.Linear(hidden_size, n_kv * d_h, bias=True)
        self.o_proj = nn.Linear(n_q * d_h, hidden_size, bias=False)

        # Shared MLP weights
        self.gate_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.up_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.down_proj = nn.Linear(intermediate_size, hidden_size, bias=False)

        # Per-depth LoRA adapters for each module
        self.lora_q = nn.ModuleList([
            FoldedLoRA(hidden_size, n_q * d_h, lora_rank, lora_alpha) for _ in depths
        ])
        self.lora_k = nn.ModuleList([
            FoldedLoRA(hidden_size, n_kv * d_h, lora_rank, lora_alpha) for _ in depths
        ])
        self.lora_v = nn.ModuleList([
            FoldedLoRA(hidden_size, n_kv * d_h, lora_rank, lora_alpha) for _ in depths
        ])
        self.lora_o = nn.ModuleList([
            FoldedLoRA(n_q * d_h, hidden_size, lora_rank, lora_alpha) for _ in depths
        ])
        self.lora_gate = nn.ModuleList([
            FoldedLoRA(hidden_size, intermediate_size, lora_rank, lora_alpha) for _ in depths
        ])
        self.lora_up = nn.ModuleList([
            FoldedLoRA(hidden_size, intermediate_size, lora_rank, lora_alpha) for _ in depths
        ])
        self.lora_down = nn.ModuleList([
            FoldedLoRA(intermediate_size, hidden_size, lora_rank, lora_alpha) for _ in depths
        ])

        self.input_layernorm = Qwen2RMSNorm(hidden_size, eps=norm_eps)
        self.post_attention_layernorm = Qwen2RMSNorm(hidden_size, eps=norm_eps)

    def depth_index(self, depth: int) -> int:
        """Map original depth to per-depth adapter index."""
        return self.depths.index(depth)

    def q_proj_effective(self, x: torch.Tensor, depth: int) -> torch.Tensor:
        """Shared q_proj + per-depth LoRA delta."""
        idx = self.depth_index(depth)
        return self.q_proj(x) + self.lora_q[idx](x)

    def k_proj_effective(self, x: torch.Tensor, depth: int) -> torch.Tensor:
        idx = self.depth_index(depth)
        return self.k_proj(x) + self.lora_k[idx](x)

    def v_proj_effective(self, x: torch.Tensor, depth: int) -> torch.Tensor:
        idx = self.depth_index(depth)
        return self.v_proj(x) + self.lora_v[idx](x)

    def o_proj_effective(self, x: torch.Tensor, depth: int) -> torch.Tensor:
        idx = self.depth_index(depth)
        return self.o_proj(x) + self.lora_o[idx](x)

    def gate_proj_effective(self, x: torch.Tensor, depth: int) -> torch.Tensor:
        idx = self.depth_index(depth)
        return self.gate_proj(x) + self.lora_gate[idx](x)

    def up_proj_effective(self, x: torch.Tensor, depth: int) -> torch.Tensor:
        idx = self.depth_index(depth)
        return self.up_proj(x) + self.lora_up[idx](x)

    def down_proj_effective(self, x: torch.Tensor, depth: int) -> torch.Tensor:
        idx = self.depth_index(depth)
        return self.down_proj(x) + self.lora_down[idx](x)


class FoldedModel(nn.Module):
    """A model where multiple original layers share blocks with LoRA adapters.

    The shared block weights are initialized from the source model's weights
    (averaged across the layers that map to each block). The per-depth LoRA
    adapters start at zero (so W_eff == W_shared at init) and are trained
    to recover the per-layer differences.

    The token embedding and rotary embedding are tied to the teacher (shared
    module objects, not new parameters — excluded from fold-savings
    accounting). The embedding is deliberately kept out of the module tree
    so save_fold does not serialize the teacher's embedding table into the
    fold checkpoint; the rotary embedding holds no persistent state, so
    registering it is harmless.
    """

    def __init__(self, source_model, config: FoldConfig):
        super().__init__()
        self.config = config
        cfg = source_model.config
        self.hidden_size = cfg.hidden_size
        self.n_q = cfg.num_attention_heads
        self.n_kv = cfg.num_key_value_heads
        self.d_h = cfg.hidden_size // self.n_q
        self.n_rep = self.n_q // self.n_kv
        self.attn_scaling = self.d_h ** -0.5
        self.intermediate_size = cfg.intermediate_size
        self.n_layers = config.n_layers
        norm_eps = getattr(cfg, "rms_norm_eps", 1e-6)

        # Tied teacher embedding — shared object, NOT a new parameter (see
        # class docstring). Device moves with the teacher.
        self.__dict__["embed_tokens"] = source_model.model.embed_tokens
        # Tied teacher rotary embedding (non-persistent buffers only).
        self.rotary_emb = source_model.model.rotary_emb

        # Create shared blocks
        self.blocks = nn.ModuleList()
        for b in range(config.n_blocks):
            depths = config.depths_for_block(b)
            block = FoldedBlock(
                self.hidden_size, self.n_q, self.n_kv, self.d_h,
                self.intermediate_size, depths,
                config.lora_rank, config.lora_alpha, norm_eps,
            )
            # Initialize shared weights from the source model (mean of mapped layers)
            self._init_block_from_source(block, source_model, depths)
            self.blocks.append(block)

        self.layernorm_f = Qwen2RMSNorm(self.hidden_size, eps=norm_eps)
        # Copy final layernorm
        self.layernorm_f.load_state_dict(source_model.model.norm.state_dict())

    def _init_block_from_source(self, block: FoldedBlock, source_model, depths: list[int]):
        """Initialize shared weights as the mean of source layers' weights."""
        attn_names = ("q_proj", "k_proj", "v_proj", "o_proj")
        for name in ["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"]:
            srcs = [
                getattr(
                    source_model.model.layers[d].self_attn if name in attn_names else source_model.model.layers[d].mlp,
                    name,
                )
                for d in depths
            ]
            dst = getattr(block, name)
            dst.weight.data = torch.stack([s.weight.data for s in srcs]).mean(dim=0).clone()
            if dst.bias is not None:
                dst.bias.data = torch.stack([s.bias.data for s in srcs]).mean(dim=0).clone()

        # Init layernorms from first depth
        block.input_layernorm.load_state_dict(source_model.model.layers[depths[0]].input_layernorm.state_dict())
        block.post_attention_layernorm.load_state_dict(source_model.model.layers[depths[0]].post_attention_layernorm.state_dict())

    def block_for_depth(self, depth: int) -> FoldedBlock:
        return self.blocks[self.config.fold_map[depth]]

    def embed_ids(self, input_ids: torch.Tensor) -> torch.Tensor:
        """Embed raw token ids (T,) or (B,T) via the tied teacher embedding."""
        if input_ids.dim() == 1:
            input_ids = input_ids.unsqueeze(0)
        return self.embed_tokens(input_ids)

    def position_embeddings(self, hidden_states: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        """(cos, sin) from the tied teacher rotary embedding."""
        position_ids = torch.arange(hidden_states.shape[1], device=hidden_states.device).unsqueeze(0)
        return self.rotary_emb(hidden_states, position_ids)

    def depth_step(self, depth: int, hidden_states: torch.Tensor,
                   position_embeddings: tuple[torch.Tensor, torch.Tensor]) -> torch.Tensor:
        """One transformer layer at `depth`: shared block weights + per-depth
        LoRA, with real Qwen2 causal attention (GQA KV expansion + RoPE)."""
        block = self.block_for_depth(depth)
        cos, sin = position_embeddings
        B, T, _ = hidden_states.shape

        # Attention
        h_in = block.input_layernorm(hidden_states)
        q = block.q_proj_effective(h_in, depth).view(B, T, self.n_q, self.d_h).transpose(1, 2)
        k = block.k_proj_effective(h_in, depth).view(B, T, self.n_kv, self.d_h).transpose(1, 2)
        v = block.v_proj_effective(h_in, depth).view(B, T, self.n_kv, self.d_h).transpose(1, 2)
        q, k = apply_rotary_pos_emb(q, k, cos, sin)
        k = repeat_kv(k, self.n_rep)
        v = repeat_kv(v, self.n_rep)
        attn = torch.matmul(q, k.transpose(2, 3)) * self.attn_scaling
        causal = torch.triu(
            torch.full((T, T), float("-inf"), device=hidden_states.device, dtype=hidden_states.dtype),
            diagonal=1,
        )
        attn = F.softmax(attn + causal, dim=-1, dtype=torch.float32).to(q.dtype)
        o = torch.matmul(attn, v).transpose(1, 2).reshape(B, T, self.n_q * self.d_h)
        hidden_states = hidden_states + block.o_proj_effective(o, depth)

        # MLP
        h_mid = block.post_attention_layernorm(hidden_states)
        mlp_out = F.silu(block.gate_proj_effective(h_mid, depth)) * block.up_proj_effective(h_mid, depth)
        mlp_out = block.down_proj_effective(mlp_out, depth)
        hidden_states = hidden_states + mlp_out
        return hidden_states

    def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
        """Forward raw token ids through all depths; returns final-norm hidden states."""
        hidden_states = self.embed_ids(input_ids)
        position_embeddings = self.position_embeddings(hidden_states)
        for depth in range(self.n_layers):
            hidden_states = self.depth_step(depth, hidden_states, position_embeddings)
        return self.layernorm_f(hidden_states)

    @torch.no_grad()
    def q_head_outputs(self, input_ids: torch.Tensor) -> dict[int, torch.Tensor]:
        """Per-depth q-projection outputs as (n_q, T, d_h) — rank-analysis input."""
        hidden_states = self.embed_ids(input_ids)
        position_embeddings = self.position_embeddings(hidden_states)
        outputs = {}
        for depth in range(self.n_layers):
            block = self.block_for_depth(depth)
            h_in = block.input_layernorm(hidden_states)
            q = block.q_proj_effective(h_in, depth)
            B, T, _ = q.shape
            outputs[depth] = q.view(B, T, self.n_q, self.d_h).transpose(1, 2)[0]
            hidden_states = self.depth_step(depth, hidden_states, position_embeddings)
        return outputs


def naive_fold_transfer(source_model, config: FoldConfig, *, sequences: list[torch.Tensor]) -> float:
    """Measure naive fold transfer error (sanity check).

    Replaces each layer's weights with the shared block weights (no LoRA)
    and measures the relative error on hidden states. Should reproduce
    the failed transfer number (~1.59 median).
    """
    device = next(source_model.parameters()).device
    folded = FoldedModel(source_model, config).to(device)
    # Zero all LoRA adapters to simulate naive fold
    for block in folded.blocks:
        for lora_list in [block.lora_q, block.lora_k, block.lora_v, block.lora_o,
                          block.lora_gate, block.lora_up, block.lora_down]:
            for lora in lora_list:
                lora.B.data.zero_()
                lora.A.data.zero_()

    errors = []
    with torch.no_grad():
        for seq in sequences:
            seq = seq.to(device)
            # Teacher hidden states
            teacher_states = _capture_layer_states(source_model, seq)
            # Folded hidden states
            folded_states = _capture_folded_states(folded, seq)
            for layer in range(config.n_layers):
                err = normalized_error(
                    folded_states[layer].unsqueeze(0),
                    teacher_states[layer].unsqueeze(0),
                    torch.ones(1, seq.shape[-1], device=device),
                )
                errors.append(float(err.mean()))
    return sum(errors) / len(errors)


def train_fold(
    source_model,
    config: FoldConfig,
    calibration_sequences: list[torch.Tensor],
    *,
    steps: int = 1000,
    lr: float = 1e-4,
    log_interval: int = 100,
    device: torch.device | None = None,
) -> FoldedModel:
    """Train the shared blocks + per-depth LoRA adapters to recover teacher quality.

    Uses block-level reconstruction: for each layer, the folded model's hidden
    state is pushed to match the teacher's hidden state at that layer — plus
    the post-norm FINAL state, which the lm_head reads (fold v1 aligned the
    28 layer inputs only; the unaligned final state carried 48% error and
    NLL stayed catastrophic despite a 0.0019 training loss).
    """
    device = device or next(source_model.parameters()).device
    folded = FoldedModel(source_model, config).to(device)
    source_model = source_model.to(device)

    # Train the shared block weights + LoRA adapters (block norms and
    # layernorm_f included)
    trainable_params = list(folded.blocks.parameters()) + list(folded.layernorm_f.parameters())
    optimizer = torch.optim.AdamW(trainable_params, lr=lr)

    set_seed(42)

    for step in range(1, steps + 1):
        seq = calibration_sequences[step % len(calibration_sequences)].to(device)

        # Capture teacher hidden states (detached)
        with torch.no_grad():
            teacher_states = _capture_layer_states(source_model, seq)

        # Forward through folded model, capturing per-layer states
        optimizer.zero_grad(set_to_none=True)
        folded_states = _capture_folded_states_grad(folded, seq)

        # Block-level reconstruction loss over all 29 states: 28 per-layer
        # inputs + the post-norm final state (the one the lm_head reads).
        total_loss = torch.tensor(0.0, device=device)
        for layer in range(len(teacher_states)):
            t_state = teacher_states[layer].to(device)
            f_state = folded_states[layer]
            # Normalized MSE (blueprint B.4)
            diff = (f_state - t_state)
            loss = (diff.pow(2).sum() / (t_state.pow(2).sum() + 1e-6))
            total_loss = total_loss + loss

        total_loss = total_loss / len(teacher_states)
        total_loss.backward()
        torch.nn.utils.clip_grad_norm_(foldable_params(folded), 1.0)
        optimizer.step()

        if step % log_interval == 0 or step == 1:
            print(
                f"fold step {step:5d}/{steps}  loss {float(total_loss.detach()):.4f}",
                flush=True,
            )

    return folded


def foldable_params(model: FoldedModel) -> list[torch.nn.Parameter]:
    """Return all trainable parameters of the folded model."""
    return list(model.blocks.parameters()) + list(model.layernorm_f.parameters())


@torch.no_grad()
def _capture_layer_states(model, seq: torch.Tensor) -> list[torch.Tensor]:
    """Capture per-layer INPUT hidden states plus the final post-norm state.

    Runs the full teacher once with output_hidden_states=True — version-drift
    proof (no bare layer calls). Entries 0..27 are the inputs of layers 0..27
    (index 0 is the embedding output); entry 28 is the post-norm final state
    (what the lm_head actually sees — it MUST be in the training loss: fold v1
    aligned inputs only and the unaligned final state carried 48% error).
    """
    if seq.dim() == 1:
        seq = seq.unsqueeze(0)
    outputs = model(seq, output_hidden_states=True)
    hidden_states = outputs.hidden_states
    assert len(hidden_states) == model.config.num_hidden_layers + 1
    return [h[0].clone() for h in hidden_states]


def _depth_states(folded: FoldedModel, seq: torch.Tensor) -> list[torch.Tensor]:
    """Per-depth input hidden states plus the final post-norm state of the
    folded model (batch-1 sequences; grad mode is the caller's — used by both
    capture paths). Entry 28 = layernorm_f applied, matching the teacher's
    post-norm final state."""
    hidden = folded.embed_ids(seq)
    position_embeddings = folded.position_embeddings(hidden)
    states = []
    for depth in range(folded.n_layers):
        states.append(hidden[0])
        hidden = folded.depth_step(depth, hidden, position_embeddings)
    states.append(folded.layernorm_f(hidden)[0])
    return states


@torch.no_grad()
def _capture_folded_states(folded: FoldedModel, seq: torch.Tensor) -> list[torch.Tensor]:
    """Capture per-layer hidden states from the folded model (no grad)."""
    return _depth_states(folded, seq)


def _capture_folded_states_grad(folded: FoldedModel, seq: torch.Tensor) -> list[torch.Tensor]:
    """Capture per-layer hidden states from the folded model (with grad)."""
    return _depth_states(folded, seq)


def save_fold(model: FoldedModel, config: FoldConfig, path: Path):
    """Save the folded model state."""
    path.mkdir(parents=True, exist_ok=True)
    torch.save({
        "config": config,
        "state_dict": model.state_dict(),
    }, path / "folded.pt")


def load_fold(path: Path, source_model) -> FoldedModel:
    """Load a folded model from disk."""
    # weights_only=False: the checkpoint embeds the FoldConfig dataclass;
    # trusted local artifact only — never load untrusted folds this way.
    ckpt = torch.load(path / "folded.pt", weights_only=False)
    config = ckpt["config"]
    model = FoldedModel(source_model, config)
    model.load_state_dict(ckpt["state_dict"])
    return model
