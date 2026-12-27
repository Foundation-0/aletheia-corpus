from typing import Iterable
import math
import torch
import torch.nn as nn
import torch.nn.functional as F
from vllm.attention import Attention
from vllm.config import VllmConfig
from vllm.model_executor.layers.logits_processor import LogitsProcessor
from vllm.model_executor.layers.vocab_parallel_embedding import VocabParallelEmbedding
from vllm.model_executor.model_loader.weight_utils import default_weight_loader


def _sinkhorn_knopp(logits: torch.Tensor, iters: int = 20) -> torch.Tensor:
    M = torch.exp(logits.float() - logits.float().amax(dim=-1, keepdim=True))
    for _ in range(iters):
        M = M / (M.sum(dim=-1, keepdim=True) + 1e-8)
        M = M / (M.sum(dim=-2, keepdim=True) + 1e-8)
    return M


class RMSNorm(nn.Module):
    def __init__(self, dim: int, eps: float = 1e-6):
        super().__init__()
        self.eps = eps
        self.weight = nn.Parameter(torch.ones(dim))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        xf = x.float()
        normed = xf * torch.rsqrt(xf.pow(2).mean(-1, keepdim=True) + self.eps)
        return (normed * self.weight.float()).to(dtype=x.dtype)


class RotaryCache(nn.Module):
    def __init__(self, head_dim: int, max_seq_len: int, theta: float):
        super().__init__()
        inv_freq = 1.0 / (theta ** (torch.arange(0, head_dim, 2).float() / head_dim))
        self.register_buffer("inv_freq", inv_freq, persistent=False)
        self._build_cache(max_seq_len)

    def _build_cache(self, seq_len: int) -> None:
        t = torch.arange(seq_len, device=self.inv_freq.device, dtype=self.inv_freq.dtype)
        freqs = torch.outer(t, self.inv_freq)
        emb = torch.cat((freqs, freqs), dim=-1)
        self.register_buffer("cos_cached", emb.cos(), persistent=False)
        self.register_buffer("sin_cached", emb.sin(), persistent=False)
        self.max_cached = seq_len

    def forward(self, positions: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        max_pos = int(positions.max().item()) + 1 if positions.numel() > 0 else 1
        if max_pos > self.max_cached:
            self._build_cache(max_pos)
        return self.cos_cached[positions], self.sin_cached[positions]


def _rotate_half(x: torch.Tensor) -> torch.Tensor:
    half = x.shape[-1] // 2
    return torch.cat((-x[..., half:], x[..., :half]), dim=-1)


def _apply_rope(q: torch.Tensor, k: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    cos = cos.unsqueeze(1).to(dtype=q.dtype)
    sin = sin.unsqueeze(1).to(dtype=q.dtype)
    return (q * cos) + (_rotate_half(q) * sin), (k * cos) + (_rotate_half(k) * sin)


class BlockAttnRes(nn.Module):
    def __init__(self, dim: int):
        super().__init__()
        self.key_norm = RMSNorm(dim)
        self.query = nn.Parameter(torch.zeros(dim))

    def forward(self, blocks: list[torch.Tensor], partial: torch.Tensor | None) -> torch.Tensor:
        sources = blocks if partial is None else blocks + [partial]
        if len(sources) == 1:
            return sources[0]
        V = torch.stack(sources, dim=0)
        K = self.key_norm(V)
        logits = torch.einsum("d,mtd->mt", self.query.float(), K.float())
        alpha = logits.softmax(dim=0)
        return torch.einsum("mt,mtd->td", alpha, V.float()).to(dtype=V.dtype)


class ManifoldHyperConnection(nn.Module):
    def __init__(self, d_model: int, n_streams: int, sinkhorn_iters: int = 20):
        super().__init__()
        self.n_streams = n_streams
        self.sinkhorn_iters = sinkhorn_iters
        self.norm = RMSNorm(n_streams * d_model)
        self.phi = nn.Linear(n_streams * d_model, 2 * n_streams + n_streams * n_streams, bias=False)
        self.alpha_pre = nn.Parameter(torch.tensor(0.01))
        self.alpha_post = nn.Parameter(torch.tensor(0.01))
        self.alpha_res = nn.Parameter(torch.tensor(0.01))
        self.b_pre = nn.Parameter(torch.full((n_streams,), -math.log(max(1, n_streams - 1))))
        self.b_post = nn.Parameter(torch.zeros(n_streams))
        self.b_res = nn.Parameter(torch.eye(n_streams) * 4.0)

    def forward(self, streams: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        T, N, D = streams.shape
        flat = self.norm(streams.reshape(T, N * D))
        proj = self.phi(flat).float()
        p_pre, p_post, p_res = torch.split(proj, [N, N, N * N], dim=-1)
        h_pre = torch.sigmoid(self.alpha_pre.float() * p_pre + self.b_pre.float())
        h_pre = h_pre / (h_pre.sum(dim=-1, keepdim=True) + 1e-6)
        h_post = 2.0 * torch.sigmoid(self.alpha_post.float() * p_post + self.b_post.float())
        h_res = _sinkhorn_knopp(
            self.alpha_res.float() * p_res.view(T, N, N) + self.b_res.float(),
            iters=self.sinkhorn_iters,
        )
        x_in = torch.einsum("tn,tnd->td", h_pre, streams.float()).to(dtype=streams.dtype)
        return x_in, h_post, h_res

    def merge(self, streams: torch.Tensor, y: torch.Tensor, h_post: torch.Tensor, h_res: torch.Tensor) -> torch.Tensor:
        mixed = torch.einsum("tnm,tmd->tnd", h_res, streams.float())
        added = torch.einsum("tn,td->tnd", h_post, y.float())
        return (mixed + added).to(dtype=streams.dtype)


class SuperintelligenceAttention(nn.Module):
    def __init__(self, config, layer_idx: int, local: bool, cache_config, quant_config, prefix: str):
        super().__init__()
        self.d_model = config.hidden_size
        self.n_heads = config.num_attention_heads
        self.n_kv_heads = config.num_key_value_heads
        self.head_dim = self.d_model // self.n_heads
        self.use_value_residual = bool(getattr(config, "value_residual", True)) and layer_idx > 0
        self.use_gate = bool(getattr(config, "gated_attention", True))
        self.elementwise_gate = int(getattr(config, "mhc_streams", 1)) > 1

        self.q_proj = nn.Linear(self.d_model, self.n_heads * self.head_dim, bias=False)
        self.k_proj = nn.Linear(self.d_model, self.n_kv_heads * self.head_dim, bias=False)
        self.v_proj = nn.Linear(self.d_model, self.n_kv_heads * self.head_dim, bias=False)
        self.o_proj = nn.Linear(self.n_heads * self.head_dim, self.d_model, bias=False)
        if self.use_gate:
            gate_dim = self.n_heads * self.head_dim if self.elementwise_gate else self.n_heads
            self.g_proj = nn.Linear(self.d_model, gate_dim, bias=False)
        else:
            self.g_proj = None
        self.q_norm = RMSNorm(self.head_dim) if bool(getattr(config, "qk_norm", True)) else None
        self.k_norm = RMSNorm(self.head_dim) if bool(getattr(config, "qk_norm", True)) else None
        if self.use_value_residual:
            self.v_res_logit = nn.Parameter(torch.tensor(-2.0))

        sw = int(getattr(config, "sliding_window", 0))
        per_layer_sw = sw if (local and sw > 0) else None
        self.attn = Attention(
            self.n_heads,
            self.head_dim,
            scale=self.head_dim ** -0.5,
            num_kv_heads=self.n_kv_heads,
            cache_config=cache_config,
            quant_config=quant_config,
            per_layer_sliding_window=per_layer_sw,
            prefix=f"{prefix}.attn",
        )

    def forward(
        self,
        x: torch.Tensor,
        cos: torch.Tensor,
        sin: torch.Tensor,
        v0: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        T = x.shape[0]
        q = self.q_proj(x).view(T, self.n_heads, self.head_dim)
        k = self.k_proj(x).view(T, self.n_kv_heads, self.head_dim)
        v = self.v_proj(x).view(T, self.n_kv_heads, self.head_dim)

        if self.q_norm is not None:
            q = self.q_norm(q)
            k = self.k_norm(k)

        q, k = _apply_rope(q, k, cos, sin)

        if v0 is None:
            v0_out = v
        else:
            v0_out = v0
            if self.use_value_residual:
                lam = torch.sigmoid(self.v_res_logit).to(dtype=v.dtype)
                v = (1.0 - lam) * v + lam * v0

        out = self.attn(
            q.reshape(T, self.n_heads * self.head_dim),
            k.reshape(T, self.n_kv_heads * self.head_dim),
            v.reshape(T, self.n_kv_heads * self.head_dim),
        )
        if self.g_proj is not None:
            gate = torch.sigmoid(self.g_proj(x))
            if self.elementwise_gate:
                out = out.reshape(T, self.n_heads * self.head_dim) * gate
            else:
                out = (out.reshape(T, self.n_heads, self.head_dim) * gate.unsqueeze(-1)).reshape(T, self.n_heads * self.head_dim)
        else:
            out = out.reshape(T, self.n_heads * self.head_dim)
        return self.o_proj(out), v0_out


class SuperintelligenceMLP(nn.Module):
    def __init__(self, config):
        super().__init__()
        self.gate_proj = nn.Linear(config.hidden_size, config.intermediate_size, bias=False)
        self.up_proj = nn.Linear(config.hidden_size, config.intermediate_size, bias=False)
        self.down_proj = nn.Linear(config.intermediate_size, config.hidden_size, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.down_proj(F.silu(self.gate_proj(x)) * self.up_proj(x))


class SuperintelligenceBlock(nn.Module):
    def __init__(self, config, layer_idx: int, cache_config, quant_config, prefix: str):
        super().__init__()
        sw = int(getattr(config, "sliding_window", 0))
        ge = int(getattr(config, "global_attention_every", 4))
        self.local = sw > 0 and ge > 1 and ((layer_idx + 1) % ge != 0) and (layer_idx != config.num_hidden_layers - 1)
        self.use_mhc = int(getattr(config, "mhc_streams", 1)) > 1
        self.use_attn_res = (not self.use_mhc) and int(getattr(config, "attn_res_blocks", 0)) > 0
        sandwich = bool(getattr(config, "sandwich_norm", True))

        self.attn_norm = RMSNorm(config.hidden_size)
        self.attn = SuperintelligenceAttention(config, layer_idx, self.local, cache_config, quant_config, f"{prefix}.attn")
        self.post_attn_norm = RMSNorm(config.hidden_size) if sandwich else nn.Identity()
        self.mlp_norm = RMSNorm(config.hidden_size)
        self.mlp = SuperintelligenceMLP(config)
        self.post_mlp_norm = RMSNorm(config.hidden_size) if sandwich else nn.Identity()
        if self.use_mhc:
            n_streams = int(getattr(config, "mhc_streams", 4))
            sk_iters = int(getattr(config, "mhc_sinkhorn_iters", 20))
            self.mhc_attn = ManifoldHyperConnection(config.hidden_size, n_streams, sk_iters)
            self.mhc_mlp = ManifoldHyperConnection(config.hidden_size, n_streams, sk_iters)
        elif self.use_attn_res:
            self.attn_res_a = BlockAttnRes(config.hidden_size)
            self.attn_res_m = BlockAttnRes(config.hidden_size)

    def forward(
        self,
        x: torch.Tensor | None,
        cos: torch.Tensor,
        sin: torch.Tensor,
        v0: torch.Tensor | None = None,
        blocks: list[torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        if self.use_mhc:
            attn_in, h_post_a, h_res_a = self.mhc_attn(x)
            attn_out, v0_out = self.attn(self.attn_norm(attn_in), cos, sin, v0=v0)
            x = self.mhc_attn.merge(x, self.post_attn_norm(attn_out), h_post_a, h_res_a)
            mlp_in, h_post_m, h_res_m = self.mhc_mlp(x)
            x = self.mhc_mlp.merge(x, self.post_mlp_norm(self.mlp(self.mlp_norm(mlp_in))), h_post_m, h_res_m)
            return x, v0_out
        if self.use_attn_res and blocks is not None:
            attn_in = self.attn_res_a(blocks, x)
            attn_out, v0_out = self.attn(self.attn_norm(attn_in), cos, sin, v0=v0)
            delta_a = self.post_attn_norm(attn_out)
            partial = delta_a if x is None else (x + delta_a)
            mlp_in = self.attn_res_m(blocks, partial)
            partial = partial + self.post_mlp_norm(self.mlp(self.mlp_norm(mlp_in)))
            return partial, v0_out
        attn_out, v0_out = self.attn(self.attn_norm(x), cos, sin, v0=v0)
        x = x + self.post_attn_norm(attn_out)
        x = x + self.post_mlp_norm(self.mlp(self.mlp_norm(x)))
        return x, v0_out


class SuperintelligenceForCausalLM(nn.Module):
    def __init__(self, *, vllm_config: VllmConfig, prefix: str = ""):
        super().__init__()
        config = vllm_config.model_config.hf_config
        cache_config = vllm_config.cache_config
        quant_config = vllm_config.quant_config
        self.config = config
        self.mhc_streams = max(1, int(getattr(config, "mhc_streams", 1)))
        self.attn_res_blocks = 0 if self.mhc_streams > 1 else max(0, int(getattr(config, "attn_res_blocks", 0)))
        head_dim = config.hidden_size // config.num_attention_heads

        self.tok_emb = VocabParallelEmbedding(config.vocab_size, config.hidden_size)
        self.rope_global = RotaryCache(head_dim, config.max_position_embeddings, float(getattr(config, "rope_theta", 100_000.0)))
        self.rope_local = RotaryCache(head_dim, config.max_position_embeddings, float(getattr(config, "rope_local_theta", 10_000.0)))
        self.layers = nn.ModuleList([
            SuperintelligenceBlock(config, i, cache_config, quant_config, f"{prefix}.layers.{i}")
            for i in range(config.num_hidden_layers)
        ])
        self.final_attn_res = BlockAttnRes(config.hidden_size) if self.attn_res_blocks > 0 else None
        self.norm = RMSNorm(config.hidden_size)
        if bool(getattr(config, "tie_word_embeddings", True)):
            self.lm_head = self.tok_emb
        else:
            self.lm_head = VocabParallelEmbedding(config.vocab_size, config.hidden_size)
        softcap = float(getattr(config, "final_logit_softcapping", 30.0))
        self.logits_processor = LogitsProcessor(config.vocab_size, soft_cap=softcap if softcap > 0 else None)

    def get_input_embeddings(self, input_ids: torch.Tensor) -> torch.Tensor:
        return self.tok_emb(input_ids)

    def forward(
        self,
        input_ids: torch.Tensor,
        positions: torch.Tensor,
        intermediate_tensors=None,
        inputs_embeds: torch.Tensor | None = None,
    ) -> torch.Tensor:
        x = inputs_embeds if inputs_embeds is not None else self.get_input_embeddings(input_ids)
        cos_g, sin_g = self.rope_global(positions)
        cos_l, sin_l = self.rope_local(positions)
        v0 = None
        if self.mhc_streams > 1:
            x = x.unsqueeze(1).expand(-1, self.mhc_streams, -1).contiguous()
            for layer in self.layers:
                cos, sin = (cos_l, sin_l) if layer.local else (cos_g, sin_g)
                x, v0 = layer(x, cos, sin, v0=v0)
            x = x.mean(dim=1)
        elif self.attn_res_blocks > 0:
            block_size = max(1, math.ceil(len(self.layers) / self.attn_res_blocks))
            blocks = [x]
            partial = None
            for i, layer in enumerate(self.layers):
                cos, sin = (cos_l, sin_l) if layer.local else (cos_g, sin_g)
                partial, v0 = layer(partial, cos, sin, v0=v0, blocks=blocks)
                if (i + 1) % block_size == 0 and (i + 1) < len(self.layers):
                    blocks.append(partial)
                    partial = None
            x = self.final_attn_res(blocks, partial)
        else:
            for layer in self.layers:
                cos, sin = (cos_l, sin_l) if layer.local else (cos_g, sin_g)
                x, v0 = layer(x, cos, sin, v0=v0)
        return self.norm(x)

    def compute_logits(self, hidden_states: torch.Tensor, sampling_metadata=None) -> torch.Tensor:
        if sampling_metadata is None:
            return self.logits_processor(self.lm_head, hidden_states)
        return self.logits_processor(self.lm_head, hidden_states, sampling_metadata)

    def load_weights(self, weights: Iterable[tuple[str, torch.Tensor]]) -> set[str]:
        params_dict = dict(self.named_parameters())
        loaded: set[str] = set()
        tie_emb = bool(getattr(self.config, "tie_word_embeddings", True))
        for raw_name, tensor in weights:
            name = raw_name[len("inner.") :] if raw_name.startswith("inner.") else raw_name
            if name.startswith("mtp."):
                continue
            if tie_emb and name == "lm_head.weight":
                continue
            if name.endswith(".attn.v_lambda") and name not in params_dict:
                alt = name[: -len(".attn.v_lambda")] + ".attn.v_res_logit"
                if alt in params_dict:
                    name = alt
            if name not in params_dict:
                continue
            param = params_dict[name]
            loader = getattr(param, "weight_loader", default_weight_loader)
            loader(param, tensor)
            loaded.add(name)
        return loaded
