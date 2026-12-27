"""Exact read v2 (blueprint §2.6 done properly).

The v0 exact read was a raw renormalized softmax over the allowed subset
(window ∪ sinks ∪ slots). Two systematic defects: leaked far-field mass is
redistributed onto the allowed set (overweighting near content), and there
is no learned sharpening. v2 adds, per head:

  - eta_h: learned score sharpening,       A = softmax(eta_h * scores | allowed)
  - mass gate mu_t = sigmoid(w_h.q_raw/sqrt(d) + b_h): a query-conditioned
    estimate of how much of the head's true mass the allowed set carries;
    the subset output is scaled by it instead of implicitly claiming mass 1.

o_head_t = mu_t * (A_t @ V). The delta tier is then fit on what remains.
"""

import math

import torch


class SharpenedRead(torch.nn.Module):
    def __init__(self, n_q: int, d_h: int, device):
        super().__init__()
        self.eta = torch.nn.Parameter(torch.ones(n_q, device=device))
        self.w_mass = torch.nn.Parameter(torch.zeros(n_q, d_h, device=device))
        # sigmoid(2) ~= 0.88 ~= typical allowed-mass fraction at init
        self.b_mass = torch.nn.Parameter(torch.full((n_q,), 2.0, device=device))
        self.d_h = d_h

    def forward(self, scores, allowed, v_full, q_raw):
        """scores: (H,T,T) raw qk/sqrt(d); allowed: (H,T,T) bool;
        v_full: (H,T,d); q_raw: (H,T,d). Returns (H,T,d)."""
        s = self.eta[:, None, None] * scores
        A = torch.softmax(s.masked_fill(~allowed, float("-inf")).float(), dim=-1)
        o_sub = A @ v_full
        mu = torch.sigmoid(
            torch.einsum("htd,hd->ht", q_raw, self.w_mass) / math.sqrt(self.d_h)
            + self.b_mass[:, None]
        )
        return mu[..., None] * o_sub


def allowed_mask(scores_shape, T, device, window, sink, slot_cols=None):
    """(H,T,T) bool: causal ∩ (window ∪ sinks ∪ per-head slot columns)."""
    H = scores_shape[0]
    t_idx = torch.arange(T, device=device)
    dist = t_idx[:, None] - t_idx[None, :]
    causal = dist >= 0
    base = (causal & (dist < window)) | (causal & (t_idx[None, :] < sink))
    out = base[None].repeat(H, 1, 1)
    if slot_cols is not None:  # (H, T) bool
        out |= slot_cols[:, None, :] & causal[None]
    return out


def teacher_slot_columns(A_true, T, window, sink, k, device):
    """Top-k far-field received-mass columns per head (teacher-labeled)."""
    t_idx = torch.arange(T, device=device)
    dist = t_idx[:, None] - t_idx[None, :]
    far_recv = (A_true * (dist > window)[None].float()).sum(dim=1)
    far_recv[:, :sink] = 0.0
    top = far_recv.topk(min(k, T), dim=-1).indices
    cols = torch.zeros(A_true.shape[0], T, dtype=torch.bool, device=device)
    cols.scatter_(1, top, True)
    return cols
