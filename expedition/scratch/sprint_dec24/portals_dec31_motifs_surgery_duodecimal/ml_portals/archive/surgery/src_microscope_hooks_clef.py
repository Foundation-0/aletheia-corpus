"""Placeholder template construction and Layer-1 pre-hook injection for Cloudflare/clef-flash."""

from __future__ import annotations

import json
from typing import Any, Callable, Mapping, Sequence

from microscope.hooks.residuals import DEFAULT_SPACED_LAYERS, resolve_transformer_layers

DEFAULT_INJECT_LAYER = 1
DEFAULT_INJECT_ALPHA = 1.0
VALID_INJECT_MODES: tuple[str, ...] = (
    "norm_matched_add",
    "unscaled_add",
    "norm_matched_replace",
    "unscaled_replace",
)

CLEF_SYSTEM_PROMPT = (
    "Read the complete state and schema. Decide every field jointly. Each answer "
    "must be exactly one of that field's allowed options."
)


def _placeholder_span(n_slots: int) -> str:
    return " " + " ".join(["?"] * int(n_slots)) + " "


def render_state_json(value: Any) -> str:
    """Render state payload identically to Clef's canonical JSON serializer."""
    if isinstance(value, str):
        return value
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True)


def normalize_clef_questions(questions: Mapping[str, Mapping[str, Any]]) -> dict[str, dict[str, Any]]:
    """Map plain user-facing `'binary'` question types onto Clef's native binary schema field."""
    normalized: dict[str, dict[str, Any]] = {}
    for q_id, spec in questions.items():
        q_copy = dict(spec)
        if q_copy.get("type") == "binary":
            # Cloudflare/clef-flash's joint schema head expects "noul" for yes/no fields.
            q_copy["type"] = "noul"
        normalized[str(q_id)] = q_copy
    return normalized


def build_placeholder_state(
    *,
    layers: Sequence[int] = DEFAULT_SPACED_LAYERS,
    tokens_per_layer: int = 16,
    extra_fields: Mapping[str, Any] | None = None,
) -> tuple[dict[str, Any], int]:
    """Build a JSON state dict containing placeholder '?' slots for each layer and token."""
    layer_list = [int(l) for l in layers]
    if not layer_list or int(tokens_per_layer) < 1:
        raise ValueError("layers must be non-empty and tokens_per_layer must be >= 1.")

    if len(layer_list) == 1:
        state: dict[str, Any] = {f"L{layer_list[0]:02d}": _placeholder_span(int(tokens_per_layer))}
    else:
        state = {f"L{l_idx:02d}": _placeholder_span(int(tokens_per_layer)) for l_idx in layer_list}

    expected_slots = len(layer_list) * int(tokens_per_layer)
    if extra_fields:
        wrapped = dict(extra_fields)
        wrapped["activations"] = state
        return wrapped, expected_slots
    return state, expected_slots


def find_placeholder_slots(
    tokenizer: Any,
    input_ids: Sequence[int],
    state: Mapping[str, Any],
    expected_slots: int,
    *,
    system_prompt: str = CLEF_SYSTEM_PROMPT,
    require_single_token_id: bool = True,
) -> list[int]:
    """Locate placeholder '?' token indices strictly inside the STATE block."""
    prefix_text = f"<|im_start|>system\n{system_prompt}<|im_end|>\n<|im_start|>user\nSTATE:\n"
    prefix_ids = tokenizer(prefix_text, add_special_tokens=False).input_ids
    state_ids = tokenizer(render_state_json(state), add_special_tokens=False).input_ids

    start = len(prefix_ids)
    end = min(len(input_ids), start + len(state_ids))
    slots = [
        pos
        for pos in range(start, end)
        if tokenizer.decode([int(input_ids[pos])]).strip() == "?"
    ]
    if len(slots) != int(expected_slots):
        raise ValueError(f"Expected {expected_slots} placeholder slots, found {len(slots)}.")

    if require_single_token_id:
        unique_ids = sorted({int(input_ids[pos]) for pos in slots})
        if len(unique_ids) != 1:
            raise ValueError(f"Placeholder slots mapped to multiple token IDs: {unique_ids}.")
    return slots


def default_batch_size(n_slots: int) -> int:
    """Choose a memory-safe Clef batch size given the number of injected slots."""
    if n_slots <= 32:
        return 48
    if n_slots <= 128:
        return 24
    if n_slots <= 300:
        return 12
    return 2


def inject_and_score_clef(
    clef_model: Any,
    tokenizer: Any,
    encoded_template: Any,
    slot_positions: Sequence[int],
    vectors: Sequence[Any],
    *,
    collate_fn: Callable[[list[Any], int, Any], dict[str, Any]],
    device: Any,
    alpha: float = DEFAULT_INJECT_ALPHA,
    inject_layer: int = DEFAULT_INJECT_LAYER,
    mode: str = "norm_matched_add",
    batch_size: int | None = None,
) -> list[dict[str, dict[str, float]]]:
    """Inject residual vectors at `inject_layer` via a temporary pre-hook and score Clef logits."""
    import torch

    if mode not in VALID_INJECT_MODES:
        raise ValueError(f"Unknown injection mode {mode!r}; expected one of {VALID_INJECT_MODES}.")
    if not vectors:
        return []

    blocks = resolve_transformer_layers(clef_model)
    if inject_layer < 0 or inject_layer >= len(blocks):
        raise IndexError(f"inject_layer {inject_layer} out of range for {len(blocks)} blocks.")

    pad_id = (
        int(tokenizer.pad_token_id)
        if getattr(tokenizer, "pad_token_id", None) is not None
        else int(getattr(tokenizer, "eos_token_id", 0) or 0)
    )
    bs = int(batch_size) if batch_size is not None else default_batch_size(len(slot_positions))
    pos_idx = torch.tensor(list(slot_positions), dtype=torch.long, device=device)
    outputs: list[dict[str, dict[str, float]]] = []

    with torch.inference_mode():
        for start in range(0, len(vectors), max(1, bs)):
            chunk = vectors[start : start + max(1, bs)]
            v_tensor = torch.stack(
                [torch.as_tensor(item, dtype=torch.float32) for item in chunk],
                dim=0,
            ).to(device=device, dtype=torch.float32)
            if v_tensor.shape[1] != len(slot_positions):
                raise ValueError(
                    f"Vector slot count {v_tensor.shape[1]} != template slots {len(slot_positions)}."
                )

            v_unit = v_tensor / (v_tensor.norm(dim=-1, keepdim=True) + 1e-8)
            batch = collate_fn([encoded_template] * len(chunk), pad_id, device)

            def _pre_hook(_mod: Any, args: tuple[Any, ...]) -> tuple[Any, ...]:
                hidden = args[0]
                modified = hidden.clone()
                h_slice = modified[:, pos_idx, :].float()
                h_norm = h_slice.norm(dim=-1, keepdim=True) + 1e-8
                if mode == "norm_matched_add":
                    edited = h_slice + (float(alpha) * h_norm) * v_unit
                elif mode == "unscaled_add":
                    edited = h_slice + float(alpha) * v_tensor
                elif mode == "norm_matched_replace":
                    edited = (float(alpha) * h_norm) * v_unit
                else:
                    edited = float(alpha) * v_tensor
                modified[:, pos_idx, :] = edited.to(dtype=hidden.dtype)
                return (modified,) + args[1:]

            handle = blocks[inject_layer].register_forward_pre_hook(_pre_hook)
            try:
                logits_batch = clef_model(batch)
            finally:
                handle.remove()

            for rec_logits in logits_batch:
                rec_probs: dict[str, dict[str, float]] = {}
                for question, q_logits in zip(encoded_template.questions, rec_logits):
                    probs = q_logits.float().softmax(dim=-1).tolist()
                    rec_probs[question.question_id] = dict(zip(question.option_ids, probs))
                outputs.append(rec_probs)

    return outputs
