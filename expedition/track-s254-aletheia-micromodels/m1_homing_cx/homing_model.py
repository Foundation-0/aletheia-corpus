#!/usr/bin/env python3
"""M1 aletheia-homing-cx torch models + INT8 weight-only quantization (Track S254).

CXHoming: Desert-Ant Central-Complex inspired SO(2) ring-phase path integrator.
Per causal step the 64-d state is viewed as 32 block-2x2 phasor pairs and rotated
by input-driven angles (head-direction ring); a gated vector injection with
per-channel gain integrates evidence. No recurrent weight matrix -> the geometry
is a fixed rotation, all learning is in the input drive + readout, which keeps
pure-stdlib inference under the 2.0 ms cap. Outputs p_fail_or_stall logit and a
learned homing_score in [-1, +1]. GRUBaseline: parameter-budget 1-layer GRU
hidden=64 with the identical readout (fail head only). CPU-only, zero bare asserts.
"""
from __future__ import annotations

import os
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import torch
import torch.nn as nn

from homing_core import N_FEATURES, HIDDEN, N_PAIRS, READOUT, check


class CXHoming(nn.Module):
    def __init__(self) -> None:
        super().__init__()
        self.W_theta = nn.Linear(N_FEATURES, N_PAIRS)
        self.W_u = nn.Linear(N_FEATURES, HIDDEN)
        self.g_z = nn.Parameter(torch.ones(HIDDEN))
        self.b_z = nn.Parameter(torch.zeros(HIDDEN))
        self.g_v = nn.Parameter(torch.ones(HIDDEN))
        self.b_v = nn.Parameter(torch.zeros(HIDDEN))
        self.W_r = nn.Linear(2 * HIDDEN, READOUT)
        self.w_f = nn.Linear(READOUT, 1)
        self.w_s = nn.Linear(READOUT, 1)

    def forward(self, x: torch.Tensor, k: int) -> tuple:
        b = x.shape[0]
        h = x.new_zeros(b, HIDDEN)
        acc = x.new_zeros(b, HIDDEN)
        for t in range(k):
            xt = x[:, t, :]
            theta = self.W_theta(xt)
            u = self.W_u(xt)
            c, s = torch.cos(theta), torch.sin(theta)
            hv = h.view(b, N_PAIRS, 2)
            a, bb = hv[:, :, 0], hv[:, :, 1]
            hr = torch.stack((a * c - bb * s, a * s + bb * c), dim=-1).view(b, HIDDEN)
            z = torch.sigmoid(self.g_z * u + self.b_z)
            v = torch.tanh(self.g_v * u + self.b_v)
            h = (1.0 - z) * hr + z * v
            acc = acc + h
        feat = torch.cat((acc / float(k), h), dim=-1)
        e = torch.tanh(self.W_r(feat))
        logit = self.w_f(e).squeeze(-1)
        score = torch.tanh(self.w_s(e).squeeze(-1))
        return logit, score


class GRUBaseline(nn.Module):
    def __init__(self) -> None:
        super().__init__()
        self.gru = nn.GRU(N_FEATURES, HIDDEN, num_layers=1, batch_first=True)
        self.W_r = nn.Linear(2 * HIDDEN, READOUT)
        self.w_f = nn.Linear(READOUT, 1)

    def forward(self, x: torch.Tensor, k: int) -> tuple:
        out, _ = self.gru(x[:, :k, :])
        h = out[:, -1, :]
        acc = out.mean(dim=1)
        feat = torch.cat((acc, h), dim=-1)
        e = torch.tanh(self.W_r(feat))
        logit = self.w_f(e).squeeze(-1)
        return logit, None


def count_params(model: nn.Module) -> int:
    return int(sum(p.numel() for p in model.parameters()))


def quantize_state(state: dict) -> dict:
    """Per-output-row symmetric INT8 for 2D weights; 1D params stay float32."""
    q: dict = {}
    for k, v in state.items():
        t = v.detach().cpu()
        if t.dim() == 2 and t.numel() > 1:
            amax = t.abs().amax(dim=1, keepdim=True).clamp(min=1e-12)
            scale = amax / 127.0
            qi = torch.round(t / scale).clamp(-127, 127).to(torch.int8)
            q[k] = {"q": qi.tolist(), "scale": scale.squeeze(1).tolist(),
                    "shape": list(t.shape)}
        else:
            q[k] = {"f": t.reshape(-1).tolist(), "shape": list(t.shape)}
    return q


def dequantize_state(q: dict) -> dict:
    out: dict = {}
    for k, entry in q.items():
        shape = entry["shape"]
        if "q" in entry:
            scale = torch.tensor(entry["scale"], dtype=torch.float32)
            qi = torch.tensor(entry["q"], dtype=torch.float32)
            sc = scale.reshape([-1] + [1] * (len(shape) - 1))
            out[k] = (qi * sc).reshape(shape)
        else:
            out[k] = torch.tensor(entry["f"], dtype=torch.float32).reshape(shape)
    return out


def dequantize_floats(q: dict) -> dict:
    """Plain nested-float dequantization for the pure-stdlib forward pass."""
    out: dict = {}
    for k, entry in q.items():
        if "q" in entry:
            out[k] = [[int(qi) * sc for qi in row]
                      for row, sc in zip(entry["q"], entry["scale"])]
        else:
            out[k] = list(entry["f"])
    return out


def build_cx(q: dict) -> CXHoming:
    m = CXHoming()
    m.load_state_dict(dequantize_state(q))
    m.eval()
    return m


def build_gru(q: dict) -> GRUBaseline:
    m = GRUBaseline()
    m.load_state_dict(dequantize_state(q))
    m.eval()
    return m


def self_test() -> None:
    torch.manual_seed(0)
    x = torch.randn(3, 20, N_FEATURES)
    cx = CXHoming().eval()
    with torch.no_grad():
        logit, score = cx(x, 8)
    check(logit.shape == (3,) and score.shape == (3,), "CX output shape")
    check(bool((score.abs() <= 1.0).all()), "homing_score out of [-1,1]")
    q = quantize_state(cx.state_dict())
    cx2 = build_cx(q)
    with torch.no_grad():
        l2, s2 = cx2(x, 8)
    check(float((l2 - logit).abs().max()) < 0.05, "CX self-parity drift")
    gru = GRUBaseline().eval()
    with torch.no_grad():
        gl, _ = gru(x, 8)
    check(gl.shape == (3,), "GRU output shape")


if __name__ == "__main__":
    self_test()
    print("homing_model self-test PASS")
