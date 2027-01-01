"""Recurrent depth adaptation for Hugging Face causal language models."""

from __future__ import annotations

import torch
from torch import Tensor, nn
from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask


def _layout(depth: int, passes: int) -> dict:
    if depth < 4 or depth % 2:
        raise ValueError("Expected an even number of decoder layers, at least four")
    if type(passes) is not int or passes < 1:
        raise ValueError("passes must be a positive integer")
    start, mid = depth // 4, depth // 2
    end = depth - start
    return {
        "arch": "loopres",
        "passes": passes,
        "prelude": [0, start],
        "core": [start, end],
        "core_blocks": [[start, mid], [mid, end]],
        "coda": [end, depth],
        "previous_step": 1,
    }


class _Read(nn.Module):
    """Mix a short list of (hidden state, source key) pairs at each token."""

    def __init__(self, width: int, eps: float, passes: int | None = None):
        super().__init__()
        self.eps = eps
        self.content_norm = nn.Parameter(torch.ones(width, dtype=torch.float32))

        def queries():
            if passes is None:  # A single read between the core and coda.
                return nn.Parameter(torch.zeros_like(self.content_norm))
            return nn.ParameterList(
                nn.Parameter(torch.zeros_like(self.content_norm)) for _ in range(passes)
            )

        self.loop_key = queries()
        self.content_key = queries()

    def forward(self, sources: list[tuple[Tensor, Tensor]], step: int | None = None) -> Tensor:
        position = self.loop_key if step is None else self.loop_key[step]
        content = self.content_key if step is None else self.content_key[step]
        states, keys = zip(*sources)
        dtype = states[0].dtype
        with torch.autocast(device_type=states[0].device.type, enabled=False):
            bias = torch.stack(keys).float() @ position.float()
            direction = self.content_norm.float() * content.float()
            # Stack only the per-token scores. A stack of full activations can
            # otherwise dominate memory for long sequences.
            scores = []
            for state in states:
                x = state.to(dtype).float()
                inv_rms = torch.rsqrt(x.square().mean(-1) + self.eps)
                scores.append((x @ direction) * inv_rms)
            weights = (torch.stack(scores, dim=-1) + bias).softmax(-1)
            mixed = sum(
                x.to(dtype).float() * w.unsqueeze(-1)
                for x, w in zip(states, weights.unbind(-1))
            )
        return mixed.to(dtype)


class _Side(nn.Module):
    """All trainable parameters introduced by the conversion."""

    def __init__(self, layout: dict, width: int, eps: float, seed: int):
        super().__init__()
        passes = layout["passes"]
        self.layer = nn.ModuleDict({
            str(i): nn.ModuleDict({
                branch: _Read(width, eps, passes) for branch in ("attn", "mlp")
            })
            for i in range(*layout["core"])
        })
        self.output = _Read(width, eps)
        generator = torch.Generator(device="cpu").manual_seed(seed)

        def key():
            return nn.Parameter(torch.randn(width, device="cpu", dtype=torch.float32, generator=generator))

        def per_block():
            return nn.ModuleList(
                nn.ParameterList(key() for _ in layout["core_blocks"]) for _ in range(passes)
            )

        self.prelude_key = key()
        self.block_key = per_block()
        self.update_key = per_block()


def _attention_inputs(decoder, embeddings: Tensor) -> list[dict]:
    """Reuse positions, RoPE and causal masks across all visits to a layer."""
    config = decoder.config
    positions = torch.arange(embeddings.shape[1], device=embeddings.device).unsqueeze(0)
    types = getattr(config, "layer_types", None)
    if types is None:
        kind = "sliding_attention" if getattr(config, "sliding_window", None) else "full_attention"
        types = [kind] * len(decoder.layers)
    by_type = {}
    for kind in set(types):
        make_mask = (create_sliding_window_causal_mask if kind == "sliding_attention"
                     else create_causal_mask)
        mask = make_mask(
            config=config, inputs_embeds=embeddings, attention_mask=None,
            position_ids=positions, past_key_values=None,
        )
        rope_args = (kind,) if config.model_type == "olmo3" else ()
        by_type[kind] = dict(
            attention_mask=mask,
            position_ids=positions,
            position_embeddings=decoder.rotary_emb(embeddings, positions, *rope_args),
            use_cache=False,
        )
    return [by_type[kind] for kind in types]


class ReDAPTModel(nn.Module):
    """Run the shared middle layers of a causal LM for multiple passes.

    Inputs are unpadded batches of token IDs. Each call evaluates the full
    prefix, with a fresh causal attention computation at every visit.
    """

    def __init__(self, base_model: nn.Module, passes: int = 3, *, init_seed: int = 42):
        super().__init__()
        self.base_model = base_model
        decoder = self._decoder
        config = decoder.config
        if config.model_type not in {"qwen3", "qwen3_moe", "olmo3", "ministral3"}:
            raise ValueError(f"Unsupported text model type {config.model_type!r}")
        self.passes = passes
        self.layout = _layout(len(decoder.layers), passes)
        self.side = _Side(self.layout, config.hidden_size, config.rms_norm_eps, init_seed)
        self.side.to(device=decoder.embed_tokens.weight.device)

    @property
    def _decoder(self):
        native = self.base_model.model
        return getattr(native, "language_model", native)

    def _block(self, step, block, sources, attention_inputs):
        """Accumulate only the attention and feed-forward updates in a block."""
        update = None
        key = self.side.update_key[step][block]
        post_norm = self._decoder.config.model_type == "olmo3"
        for i in range(*self.layout["core_blocks"][block]):
            layer = self._decoder.layers[i]
            readers = self.side.layer[str(i)]
            available = sources if update is None else sources + [(update, key)]
            x = readers["attn"](available, step)
            if not post_norm:
                x = layer.input_layernorm(x)
            attention = layer.self_attn(hidden_states=x, **attention_inputs[i])[0]
            if post_norm:
                attention = layer.post_attention_layernorm(attention)
            update = attention if update is None else update + attention

            x = readers["mlp"](sources + [(update, key)], step)
            if post_norm:
                increment = layer.post_feedforward_layernorm(layer.mlp(x))
            else:
                increment = layer.mlp(layer.post_attention_layernorm(x))
            update = update + increment
        return update, self.side.block_key[step][block]

    def hidden_states(self, input_ids: Tensor) -> Tensor:
        """Return normalized decoder states with shape [batch, length, hidden]."""
        if input_ids.ndim != 2 or input_ids.numel() == 0:
            raise ValueError("input_ids must be a nonempty [batch, length] tensor")
        decoder = self._decoder
        hidden = decoder.embed_tokens(input_ids)
        context = _attention_inputs(decoder, hidden)
        for i in range(*self.layout["prelude"]):
            hidden = decoder.layers[i](hidden, **context[i])

        prelude = (hidden, self.side.prelude_key)
        previous = []
        for step in range(self.passes):
            sources = [prelude, *previous]
            for block in range(len(self.layout["core_blocks"])):
                sources.append(self._block(step, block, sources, context))
            previous = sources[-len(self.layout["core_blocks"]):]

        hidden = self.side.output(sources)
        for i in range(*self.layout["coda"]):
            hidden = decoder.layers[i](hidden, **context[i])
        return decoder.norm(hidden)

    def project(self, hidden: Tensor) -> Tensor:
        """Apply the original language modeling head to any subset of positions."""
        return self.base_model.lm_head(hidden)

    def forward(self, input_ids: Tensor) -> Tensor:
        """Return next-token logits of shape [batch, length, vocabulary]."""
        return self.project(self.hidden_states(input_ids))
