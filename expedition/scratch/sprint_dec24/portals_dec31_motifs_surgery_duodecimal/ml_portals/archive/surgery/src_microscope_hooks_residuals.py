"""PyTorch transformer layer resolution, residual capture, and runtime hook auditing."""

from __future__ import annotations

from typing import Any, Sequence

import numpy as np

DEFAULT_SPACED_LAYERS: tuple[int, ...] = (0, 4, 8, 12, 16, 20, 24, 28)


def strided_indices(length: int, count: int) -> list[int]:
    """Return `count` evenly spaced token indices covering `[0, length - 1]`."""
    if length < 1:
        raise ValueError(f"Sequence length must be >= 1, got {length}.")
    if count < 1:
        raise ValueError(f"Sample count must be >= 1, got {count}.")
    return np.linspace(0, length - 1, int(count)).round().astype(int).tolist()


def resolve_transformer_layers(model: Any) -> Any:
    """Resolve the ordered decoder layer list across Qwen3.5, Clef, and minimal test models."""
    candidates = (
        ("language_model", "model", "language_model", "layers"),
        ("language_model", "model", "layers"),
        ("language_model", "layers"),
        ("model", "language_model", "layers"),
        ("model", "layers"),
        ("layers",),
    )
    for chain in candidates:
        cur = model
        for attr in chain:
            cur = getattr(cur, attr, None)
            if cur is None:
                break
        if cur is not None:
            return cur
    raise AttributeError(f"Could not locate transformer layer list on {type(model).__name__}.")


def resolve_text_backbone(model: Any) -> Any:
    """Return the underlying text backbone suitable for direct forward passes."""
    base = model.get_base_model() if hasattr(model, "get_base_model") else model
    inner = getattr(base, "model", base)
    if hasattr(inner, "language_model"):
        return inner.language_model
    return inner


def count_registered_hooks(model: Any) -> int:
    """Count all forward and pre-forward hooks attached anywhere inside a PyTorch module."""
    total = 0
    for module in model.modules():
        total += len(getattr(module, "_forward_hooks", {}))
        total += len(getattr(module, "_forward_pre_hooks", {}))
    return total


def _extract_tensor(output: Any) -> Any:
    return output[0] if isinstance(output, tuple) else output


def extract_residual_activations(
    model: Any,
    token_id_lists: Sequence[Sequence[int]],
    *,
    layers: Sequence[int] = DEFAULT_SPACED_LAYERS,
    tokens_per_layer: int = 16,
    pad_token_id: int = 0,
    batch_size: int = 16,
    device: Any | None = None,
) -> Any:
    """Capture residual stream tensors `[N, len(layers), tokens_per_layer, d]` without gradients.

    Each layer index `l` captures the output of decoder block `l` (matching `hidden_states[l + 1]`).
    """
    import torch

    if not token_id_lists:
        raise ValueError("token_id_lists must be non-empty.")
    layer_list = [int(l) for l in layers]
    if not layer_list:
        raise ValueError("layers must be non-empty.")

    backbone = resolve_text_backbone(model)
    blocks = resolve_transformer_layers(model)
    for l_idx in layer_list:
        if l_idx < 0 or l_idx >= len(blocks):
            raise IndexError(f"Layer index {l_idx} out of range for {len(blocks)} blocks.")

    if device is None:
        try:
            device = next(model.parameters()).device
        except StopIteration:
            device = torch.device("cpu")

    n_items = len(token_id_lists)
    captured: dict[int, torch.Tensor] = {}
    handles = []

    def _make_hook(layer_i: int):
        def _hook(_mod: Any, _inp: Any, out: Any) -> None:
            captured[layer_i] = _extract_tensor(out).detach()

        return _hook

    for l_idx in layer_list:
        handles.append(blocks[l_idx].register_forward_hook(_make_hook(l_idx)))

    order = sorted(range(n_items), key=lambda idx: len(token_id_lists[idx]))
    result: torch.Tensor | None = None

    try:
        with torch.inference_mode():
            for start in range(0, n_items, max(1, int(batch_size))):
                batch_indices = order[start : start + max(1, int(batch_size))]
                max_len = max(len(token_id_lists[i]) for i in batch_indices)
                input_ids = torch.full(
                    (len(batch_indices), max_len),
                    int(pad_token_id),
                    dtype=torch.long,
                    device=device,
                )
                attention_mask = torch.zeros(
                    (len(batch_indices), max_len),
                    dtype=torch.long,
                    device=device,
                )
                for row_i, item_idx in enumerate(batch_indices):
                    seq = token_id_lists[item_idx]
                    input_ids[row_i, : len(seq)] = torch.tensor(seq, dtype=torch.long, device=device)
                    attention_mask[row_i, : len(seq)] = 1

                captured.clear()
                backbone(input_ids=input_ids, attention_mask=attention_mask, use_cache=False)

                if result is None:
                    d_model = int(captured[layer_list[0]].shape[-1])
                    result = torch.empty(
                        (n_items, len(layer_list), int(tokens_per_layer), d_model),
                        dtype=torch.float32,
                    )

                for row_i, item_idx in enumerate(batch_indices):
                    seq_len = len(token_id_lists[item_idx])
                    sel = torch.tensor(
                        strided_indices(seq_len, int(tokens_per_layer)),
                        dtype=torch.long,
                        device=device,
                    )
                    for out_li, l_idx in enumerate(layer_list):
                        result[item_idx, out_li] = captured[l_idx][row_i, sel].float().cpu()
    finally:
        for handle in handles:
            handle.remove()

    if result is None:
        raise RuntimeError("No activations were captured.")
    return result
