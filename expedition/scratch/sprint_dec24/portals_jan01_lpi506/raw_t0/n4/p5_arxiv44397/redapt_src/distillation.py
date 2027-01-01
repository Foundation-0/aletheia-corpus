"""Offline direct on-policy distillation on the rollout student's support."""

import math
from collections.abc import Mapping

import torch
from torch import Tensor


def _check_inputs(logits: Tensor, alpha: float) -> None:
    if logits.ndim != 2 or not logits.is_floating_point() or logits.shape[1] == 0:
        raise ValueError("Expected floating-point logits of shape [N, V] with V > 0")
    if not math.isfinite(alpha) or alpha <= 0:
        raise ValueError("alpha must be finite and positive")


def _compute_dtype(logits: Tensor) -> torch.dtype:
    return torch.float64 if logits.dtype == torch.float64 else torch.float32


def _project(logits: Tensor, indices: Tensor) -> Tensor:
    """Collect probabilities of cached tokens and the complementary event."""
    probs = logits.softmax(dim=-1, dtype=_compute_dtype(logits))
    selected = probs.gather(1, indices)
    if indices.shape[1] == logits.shape[1]:
        return torch.cat((selected, torch.zeros_like(selected[:, :1])), dim=1)

    # Directly sum the omitted probabilities. Subtraction from one can erase
    # the tail in FP32, even for masses above the training floor.
    tail = probs.scatter(1, indices, 0.0).sum(1, keepdim=True)
    mass = torch.cat((selected, tail.clamp_min(1e-8)), dim=1)
    return mass / mass.sum(1, keepdim=True)


def _log(probs: Tensor) -> Tensor:
    return probs.clamp_min(1e-30).log()


@torch.inference_mode(False)
@torch.no_grad()
def build_cache(
    behavior_logits: Tensor,
    reference_logits: Tensor,
    teacher_logits: Tensor,
    *,
    top_k: int = 16,
    alpha: float = 2.0,
) -> dict[str, Tensor]:
    """Cache one tilted distribution per aligned prediction in three [N, V] tensors.

    The final column of each probability tensor represents all omitted tokens.
    Save log_target too, since strongly tilted probabilities can underflow.
    """
    _check_inputs(behavior_logits, alpha)
    if type(top_k) is not int or top_k < 1:
        raise ValueError("top_k must be a positive integer")
    for anchor in (reference_logits, teacher_logits):
        if (anchor.shape != behavior_logits.shape or anchor.device != behavior_logits.device
                or not anchor.is_floating_point()):
            raise ValueError("Anchor logits must be floating point and match the student shape and device")

    k = min(top_k, behavior_logits.shape[1])
    indices = behavior_logits.topk(k, dim=1).indices
    behavior = _project(behavior_logits, indices)

    def scores(anchor: Tensor) -> Tensor:
        return anchor.log_softmax(dim=1, dtype=_compute_dtype(anchor)).gather(1, indices)

    reward = scores(teacher_logits) - scores(reference_logits)
    tilted = _log(behavior[:, :k]) + reward / alpha
    # OTHER has zero reward. An empty complement has exactly zero target mass.
    tail = behavior[:, k:]
    log_target = torch.cat((tilted, tail.log()), dim=1).log_softmax(dim=1)
    target = log_target.exp()
    if k == behavior_logits.shape[1]:
        log_target[:, k:] = _log(tail)
    if not torch.isfinite(log_target).all():
        raise ValueError("Nonfinite target. Check student and anchor logits on supervised positions")
    return {"indices": indices, "behavior": behavior, "target": target, "log_target": log_target}


def opd_loss(logits: Tensor, cache: Mapping[str, Tensor], *, alpha: float = 2.0) -> Tensor:
    """Return [N] projection losses for the current student on fixed cached rows."""
    _check_inputs(logits, alpha)
    ids = cache["indices"].detach()
    if (ids.ndim != 2 or ids.dtype != torch.long or ids.shape[0] != logits.shape[0]
            or not 1 <= ids.shape[1] <= logits.shape[1] or ids.device != logits.device):
        raise ValueError("Expected cached int64 indices [N, K] on the logits device")
    expected = (logits.shape[0], ids.shape[1] + 1)
    for key in ("behavior", "target", "log_target"):
        if key == "log_target" and key not in cache:
            continue
        tensor = cache[key]
        if tensor.shape != expected or not tensor.is_floating_point() or tensor.device != logits.device:
            raise ValueError(f"Expected floating-point {key} of shape {expected} on the logits device")

    weights = cache["behavior"].detach()
    log_q = cache["log_target"].detach() if "log_target" in cache else _log(cache["target"].detach())
    log_p = _log(_project(logits, ids))
    top_mass = weights[:, :-1].sum(1).clamp_min(1e-8)
    return (weights * (log_p - log_q).square()).sum(1) * (alpha / 2) / top_mass
