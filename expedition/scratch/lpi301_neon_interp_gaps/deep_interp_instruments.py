"""LPI-301B deep fundamental-layer interpretability instruments (CPU, offline, read-only).

Extends LPI-300 concepts (order-exchange bracket, tangent light cone, write-erase ledger,
KV-group coupling) with:
  1. Static weight-cloud subspace geometry (W_O -> [W_gate; W_up] diag(g)) with exact Haar
     O(d) analytical & empirical nulls, Grassmannian principal-angle overlap, unembedding
     singular-basis ledger decomposition, and post-norm LayerNorm shrinkage decoupling.
  2. Surgical attention-write subspace projection (necessity + sufficiency + random-subspace
     null) inside the live forward pass.
  3. Exact 3-way Leibniz decomposition of the tangent light cone (J_total = J_res + J_V + J_QK),
     continuous RoPE frequency scaling / permutation ablations, and exact continuous
     positional-phase JVP (d block / d pos_s).
  4. Concept 5 LIVE — Interaction Plaquettes: 2D [layer, token] discrete mixed-derivative
     curvature Pi(s, t; r) = f(h + d_s + d_t) - f(h + d_s) - f(h + d_t) + f(h), with exact
     vanishing on linear maps, arbitrarily nonlinear token-decoupled maps, and causal acausal
     targets, plus BOS-anchored vs interior and 3-body relay decomposition.
  5. Streaming safetensors weight-delta spectral tomography (zero double-load).

Never mutates model parameters. Works in float32 (live models) and float64 (synthetic tests).
"""
from __future__ import annotations

import base64
import hashlib
import json
import math
from pathlib import Path
from typing import Any

import torch
import torch.nn.functional as F

EPS = 1e-12


def rms(x: torch.Tensor) -> torch.Tensor:
    return x.pow(2).sum(-1).sqrt()


def ratio(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
    return rms(a) / rms(b).clamp_min(EPS)


def same_norm_random(delta: torch.Tensor, gen: torch.Generator) -> torch.Tensor:
    r = torch.randn(delta.shape, generator=gen, dtype=delta.dtype, device=delta.device)
    return r * (rms(delta) / rms(r).clamp_min(EPS)).unsqueeze(-1)


def token_swapped(delta: torch.Tensor) -> torch.Tensor:
    """Another token's write, rescaled to this token's norm (position 0 stays put)."""
    r = delta.clone()
    if delta.shape[1] > 2:
        r[:, 1:] = torch.roll(delta[:, 1:], 1, dims=1)
    return r * (rms(delta) / rms(r).clamp_min(EPS)).unsqueeze(-1)


def quantize(x: torch.Tensor) -> tuple[torch.Tensor, float]:
    """Symmetric int8 with one scale; max abs error <= scale/2."""
    s = float(x.abs().max()) / 127.0
    if s == 0.0:
        s = 1.0
    return torch.round(x / s).clamp(-127, 127).to(torch.int8), s


def b64_quant(x: torch.Tensor) -> dict[str, Any]:
    q, s = quantize(x.detach().cpu().float())
    return {
        "shape": list(q.shape),
        "scale": s,
        "dtype": "int8",
        "b64": base64.b64encode(q.numpy().tobytes()).decode(),
    }


def exact_median(vals: list[float] | torch.Tensor) -> float:
    """Standard statistical median (exact average of two middle values for even counts)."""
    if isinstance(vals, torch.Tensor):
        arr = sorted(float(x) for x in vals.detach().cpu().reshape(-1).tolist())
    else:
        arr = sorted(float(x) for x in vals)
    n = len(arr)
    if n == 0:
        return 0.0
    m = n // 2
    return arr[m] if n % 2 == 1 else 0.5 * (arr[m - 1] + arr[m])


def radial_matched_random(delta: torch.Tensor, h: torch.Tensor, gen: torch.Generator) -> torch.Tensor:
    """Random perturbation matching BOTH ||delta||_2 AND the exact radial component along h.
    Closes the isotropic-null confound from RMSNorm radial suppression (Euler identity).
    """
    h_hat = h / rms(h).clamp_min(EPS).unsqueeze(-1)
    d_rad = (delta * h_hat).sum(-1, keepdim=True) * h_hat
    d_tan = delta - d_rad
    tan_norm = rms(d_tan).unsqueeze(-1)
    r = torch.randn(delta.shape, generator=gen, dtype=delta.dtype, device=delta.device)
    r_tan = r - (r * h_hat).sum(-1, keepdim=True) * h_hat
    r_tan = r_tan * (tan_norm / rms(r_tan).clamp_min(EPS).unsqueeze(-1))
    return d_rad + r_tan


def finite_diff_jvp_check(net: Any, i: int, h: torch.Tensor, tangent: torch.Tensor, eps: float = 2e-3) -> float:
    """Central-difference verification of exact forward-mode JVP light_cone on a live model block."""
    F_jvp = light_cone(net, i, h, tangent)
    T = h.shape[1]
    f = lambda x: net.FM(i, net.FA(i, x))
    cols = []
    for s in range(T):
        V = torch.zeros_like(h)
        V[0, s] = tangent[0, s]
        v_norm_sq = tangent[0, s].pow(2).sum().clamp_min(EPS)
        # Step scaled to unit tangent so float32 finite differences remain well-conditioned
        step = eps / float(v_norm_sq.sqrt().clamp_min(EPS))
        dy = (f(h + step * V) - f(h - step * V))[0] / (2.0 * step)
        cols.append(dy.pow(2).sum(-1) / v_norm_sq)
    F_fd = torch.stack(cols, dim=1)
    return float((F_jvp - F_fd).abs().max() / F_jvp.abs().max().clamp_min(EPS))


def bracket_extended(
    net: Any,
    i: int,
    h: torch.Tensor,
    gen: torch.Generator,
    donor_da: torch.Tensor | None = None,
    n_draws: int = 5,
) -> tuple[dict[str, torch.Tensor], torch.Tensor]:
    """Extended order-exchange bracket adding:
      - multi-draw isotropic random null (reduces single-draw denominator noise)
      - radial-angle-matched random null (controls for RMSNorm radial suppression)
      - independent cross-prompt same-position donor null (eliminates cyclic-shift overlap)
    """
    out, seq = bracket(net, i, h, gen)
    fa, fm = net.FA(i, h), net.FM(i, h)
    da = fa - h
    rm = seq - fm - da

    def react_m(d):
        return net.FM(i, h + d) - fm - d

    iso_rms = torch.stack([rms(react_m(same_norm_random(da, gen))) for _ in range(n_draws)], 0).mean(0)
    rad_rms = torch.stack([rms(react_m(radial_matched_random(da, h, gen))) for _ in range(n_draws)], 0).mean(0)
    out["mlp_vs_random_multi"] = rms(rm) / iso_rms.clamp_min(EPS)
    out["mlp_vs_radial_matched"] = rms(rm) / rad_rms.clamp_min(EPS)
    # Cosine of attention write with state h (measures radiality)
    out["da_cos_h"] = (da * h).sum(-1).abs() / (rms(da) * rms(h)).clamp_min(EPS)
    if donor_da is not None:
        # Match sequence length safely
        T = da.shape[1]
        d_use = donor_da[:, :T].clone()
        if d_use.shape[1] < T:
            pad = donor_da[:, -1:].expand(-1, T - d_use.shape[1], -1)
            d_use = torch.cat([d_use, pad], dim=1)
        d_use = d_use * (rms(da) / rms(d_use).clamp_min(EPS)).unsqueeze(-1)
        out["mlp_vs_cross_prompt_donor"] = ratio(rm, react_m(d_use))
    return out, seq


def seal_payload(d: dict[str, Any]) -> str:
    body = {k: v for k, v in d.items() if k != "sha256_body"}
    return hashlib.sha256(json.dumps(body, sort_keys=True).encode()).hexdigest()


def spearman(a: list[float], b: list[float]) -> float:
    ta = torch.tensor(a, dtype=torch.float64)
    tb = torch.tensor(b, dtype=torch.float64)
    ra = ta.argsort().argsort().double()
    rb = tb.argsort().argsort().double()
    if ra.std() == 0 or rb.std() == 0:
        return 0.0
    return float(torch.corrcoef(torch.stack([ra, rb]))[0, 1])


# ======================================================================================
# Unified read-only model wrapper (supports continuous RoPE, Leibniz split, post-norm split)
# ======================================================================================
def _rotate_half(x: torch.Tensor) -> torch.Tensor:
    half = x.shape[-1] // 2
    return torch.cat((-x[..., half:], x[..., :half]), dim=-1)


def _apply_rms_norm(x: torch.Tensor, weight: torch.Tensor, eps: float) -> torch.Tensor:
    dt = x.dtype
    xf = x.float() if dt != torch.float64 else x
    v = xf.pow(2).mean(-1, keepdim=True)
    y = xf * torch.rsqrt(v + eps)
    return (y * weight.to(y.dtype)).to(dt)


def _apply_layer_norm(x: torch.Tensor, mod: torch.nn.LayerNorm) -> torch.Tensor:
    return F.layer_norm(x, mod.normalized_shape, mod.weight, mod.bias, mod.eps)


class DeepNet:
    """Unified read-only interface for SmolLM2 (Llama), Qwen2.5, Qwen3-diffusion, me5-small."""

    def __init__(self, model: Any, kind: str):
        c = model.config
        self.kind = kind
        self.model = model
        self.L = int(c.num_hidden_layers)
        self.H = int(c.num_attention_heads)
        self.d = int(c.hidden_size)
        kv = getattr(c, "num_key_value_heads", None) or self.H
        self.kv = int(kv)
        self.head_dim = int(getattr(c, "head_dim", self.d // self.H))
        self.groups = [h // (self.H // self.kv) for h in range(self.H)] if self.kv < self.H else [h // 3 for h in range(self.H)]
        self.layers = model.encoder.layer if kind == "encoder" else model.model.layers
        self.mask: torch.Tensor | None = None
        self.pos_ids: torch.Tensor | None = None
        self.pe: tuple[torch.Tensor, torch.Tensor] | None = None
        if kind != "encoder":
            rot = model.model.rotary_emb
            self.inv_freq = rot.inv_freq.detach().clone()
            self.attn_scaling = float(getattr(rot, "attention_scaling", 1.0))
        else:
            self.inv_freq = None
            self.attn_scaling = 1.0

    def rope_cos_sin(self, pos: torch.Tensor, dtype: torch.dtype) -> tuple[torch.Tensor, torch.Tensor]:
        """Differentiable RoPE (cos, sin) for arbitrary continuous float positions [B, T]."""
        inv = self.inv_freq.to(dtype=pos.dtype, device=pos.device)
        freqs = torch.einsum("bt,k->btk", pos, inv)
        emb = torch.cat([freqs, freqs], dim=-1)
        return (emb.cos() * self.attn_scaling).to(dtype), (emb.sin() * self.attn_scaling).to(dtype)

    def begin(self, ids: torch.Tensor, zero_pos_emb: bool = False) -> torch.Tensor:
        T = ids.shape[1]
        if self.kind == "encoder":
            if zero_pos_emb:
                emb = self.model.embeddings
                w = emb.word_embeddings(ids)
                tt = emb.token_type_embeddings(torch.zeros_like(ids))
                h = emb.LayerNorm(w + tt)
            else:
                h = self.model.embeddings(input_ids=ids)
            self.mask = None
            self.pos_ids = torch.arange(T, dtype=h.dtype)[None]
        else:
            h = self.model.model.embed_tokens(ids)
            self.pos_ids = torch.arange(T, dtype=torch.float32)[None]
            self.pe = self.model.model.rotary_emb(h, torch.arange(T)[None])
            m = torch.zeros(1, 1, T, T, dtype=h.dtype)
            if self.kind == "causal":
                m = m.masked_fill(torch.triu(torch.ones(T, T, dtype=torch.bool), 1), torch.finfo(h.dtype).min)
            self.mask = m
        return h

    def FA(self, i: int, h: torch.Tensor, pe: tuple[torch.Tensor, torch.Tensor] | None = None,
           mask: torch.Tensor | None = None) -> torch.Tensor:
        b = self.layers[i]
        if self.kind == "encoder":
            return b.attention(h)[0]
        use_pe = self.pe if pe is None else pe
        use_mask = self.mask if mask is None else mask
        return h + b.self_attn(hidden_states=b.input_layernorm(h), position_embeddings=use_pe, attention_mask=use_mask)[0]

    def FM(self, i: int, h: torch.Tensor) -> torch.Tensor:
        b = self.layers[i]
        if self.kind == "encoder":
            return b.output(b.intermediate(h), h)
        return h + b.mlp(b.post_attention_layernorm(h))

    def block(self, i: int, h: torch.Tensor) -> torch.Tensor:
        return self.FM(i, self.FA(i, h))

    def FA_postnorm_split(self, i: int, h: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        """For post-norm encoder: returns (fa_total, ln1_shrink, true_attn_postln, raw_attn_preln)."""
        b = self.layers[i]
        attn = b.attention
        # Pure pre-LN additive attention output
        raw_ctx = attn.self(h)[0]
        raw_attn = attn.output.dense(raw_ctx)
        ln_mod = attn.output.LayerNorm
        h_ln = _apply_layer_norm(h, ln_mod)
        fa = _apply_layer_norm(h + raw_attn, ln_mod)
        return fa, (h_ln - h), (fa - h_ln), raw_attn

    def FM_postnorm_split(self, i: int, h: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        b = self.layers[i]
        raw_mlp = b.output.dense(b.intermediate(h))
        ln_mod = b.output.LayerNorm
        h_ln = _apply_layer_norm(h, ln_mod)
        fm = _apply_layer_norm(h + raw_mlp, ln_mod)
        return fm, (h_ln - h), (fm - h_ln), raw_mlp

    def attn_split_eval(self, i: int, h_res: torch.Tensor, h_v: torch.Tensor, h_qk: torch.Tensor,
                        pos: torch.Tensor | None = None, mask: torch.Tensor | None = None) -> torch.Tensor:
        """Differentiable split attention: h_res (skip), h_v (values), h_qk (Q,K weights).
        At h_res=h_v=h_qk=h, matches FA(i, h) exactly while allowing exact 3-way Leibniz JVP!
        """
        b = self.layers[i]
        B, T, _ = h_res.shape
        if self.kind == "encoder":
            sa = b.attention.self
            H, dh = sa.num_attention_heads, sa.attention_head_size
            q = sa.query(h_qk).view(B, T, H, dh).transpose(1, 2)
            k = sa.key(h_qk).view(B, T, H, dh).transpose(1, 2)
            v = sa.value(h_v).view(B, T, H, dh).transpose(1, 2)
            scores = torch.matmul(q, k.transpose(-1, -2)) / math.sqrt(dh)
            if mask is not None:
                scores = scores + mask
            probs = F.softmax(scores, dim=-1)
            ctx = torch.matmul(probs, v).transpose(1, 2).reshape(B, T, H * dh)
            out = b.attention.output.dense(ctx)
            return _apply_layer_norm(h_res + out, b.attention.output.LayerNorm)

        sa = b.self_attn
        ln = b.input_layernorm
        x_qk = _apply_rms_norm(h_qk, ln.weight, ln.variance_epsilon)
        x_v = _apply_rms_norm(h_v, ln.weight, ln.variance_epsilon)
        H, kv, dh = self.H, self.kv, self.head_dim
        q = sa.q_proj(x_qk).view(B, T, H, dh).transpose(1, 2)
        k = sa.k_proj(x_qk).view(B, T, kv, dh).transpose(1, 2)
        v = sa.v_proj(x_v).view(B, T, kv, dh).transpose(1, 2)
        if hasattr(sa, "q_norm") and sa.q_norm is not None:
            q = _apply_rms_norm(q, sa.q_norm.weight, sa.q_norm.variance_epsilon)
        if hasattr(sa, "k_norm") and sa.k_norm is not None:
            k = _apply_rms_norm(k, sa.k_norm.weight, sa.k_norm.variance_epsilon)
        if pos is None:
            cos, sin = self.pe
        else:
            cos, sin = self.rope_cos_sin(pos, h_res.dtype)
        cos_u, sin_u = cos.unsqueeze(1), sin.unsqueeze(1)
        q = (q * cos_u) + (_rotate_half(q) * sin_u)
        k = (k * cos_u) + (_rotate_half(k) * sin_u)
        rep = H // kv
        if rep > 1:
            k = k.repeat_interleave(rep, dim=1)
            v = v.repeat_interleave(rep, dim=1)
        scores = torch.matmul(q, k.transpose(-1, -2)) * sa.scaling
        use_mask = self.mask if mask is None else mask
        if use_mask is not None:
            scores = scores + use_mask
        probs = F.softmax(scores.float(), dim=-1).to(q.dtype)
        ctx = torch.matmul(probs, v).transpose(1, 2).reshape(B, T, H * dh)
        out = sa.o_proj(ctx)
        return h_res + out

    def heads(self, i: int, h: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        b, got = self.layers[i], {}
        core = b.attention.self if self.kind == "encoder" else b.self_attn
        out = b.attention.output.dense if self.kind == "encoder" else b.self_attn.o_proj
        hs = [
            core.register_forward_hook(lambda m, x, y: got.__setitem__("p", y[1])),
            out.register_forward_pre_hook(lambda m, x: got.__setitem__("z", x[0])),
        ]
        self.FA(i, h)
        for q in hs:
            q.remove()
        z = got["z"][0].unflatten(-1, (self.H, -1))
        w = out.weight.unflatten(-1, (self.H, -1))
        return torch.einsum("thk,dhk->htd", z, w), got["p"][0]

    def reference(self, ids: torch.Tensor) -> torch.Tensor:
        if self.kind == "encoder":
            return self.model(input_ids=ids).last_hidden_state
        if self.kind == "diffusion":
            return self.model.model(input_ids=ids, attention_mask={"full_attention": self.mask}, use_cache=False).last_hidden_state
        return self.model.model(input_ids=ids, use_cache=False).last_hidden_state

    def finish(self, h: torch.Tensor) -> torch.Tensor:
        return h if self.kind == "encoder" else self.model.model.norm(h)


# ======================================================================================
# Core LPI-300 Instruments (preserved & generalized)
# ======================================================================================
def bracket(net: Any, i: int, h: torch.Tensor, gen: torch.Generator) -> tuple[dict[str, torch.Tensor], torch.Tensor]:
    fa, fm = net.FA(i, h), net.FM(i, h)
    da, dm = fa - h, fm - h
    seq, swp = net.FM(i, fa), net.FA(i, fm)
    disp = seq - h

    def react(f, base, d):
        return f(i, h + d) - base - d

    rm, ra = seq - fm - da, swp - fa - dm
    out = dict(
        bracket=ratio(seq - swp, disp),
        parallel_error=ratio(rm, disp),
        mlp_reaction=ratio(rm, dm),
        attn_reaction=ratio(ra, da),
        mlp_vs_random=ratio(rm, react(net.FM, fm, same_norm_random(da, gen))),
        mlp_vs_swapped=ratio(rm, react(net.FM, fm, token_swapped(da))),
        attn_vs_random=ratio(ra, react(net.FA, fa, same_norm_random(dm, gen))),
        attn_vs_swapped=ratio(ra, react(net.FA, fa, token_swapped(dm))),
        identity_error=ratio((seq - swp) - (rm - ra), disp),
    )
    return out, seq


def content_tangent(h: torch.Tensor) -> torch.Tensor:
    return h - h[:, 1:].mean(1, keepdim=True)


def light_cone(net: Any, i: int, h: torch.Tensor, tangent: torch.Tensor) -> torch.Tensor:
    T = h.shape[1]
    X = h.expand(T, -1, -1).contiguous()
    V = torch.zeros_like(X)
    V[torch.arange(T), torch.arange(T)] = tangent[0]
    _, Y = torch.func.jvp(lambda x: net.FM(i, net.FA(i, x)), (X,), (V,))
    return (Y.pow(2).sum(-1) / tangent[0].pow(2).sum(-1).clamp_min(EPS)[:, None]).T


def cone_summary(F_mat: torch.Tensor) -> dict[str, float]:
    G = F_mat[1:-1, 1:-1]
    fwd = torch.tril(G, -1).sum()
    bwd = torch.triu(G, 1).sum()
    diag = G.diagonal().sum()
    tot = (fwd + bwd + diag).clamp_min(EPS)
    return dict(
        lateral_share=float((fwd + bwd) / tot),
        self_gain=float((diag / max(G.shape[0], 1)).sqrt()),
        arrow_log2=float(torch.log2((fwd + 1e-20) / (bwd + 1e-20))),
        forward=float(fwd),
        backward=float(bwd),
        diag=float(diag),
    )


def ledger(W: torch.Tensor, keep: torch.Tensor | None = None) -> dict[str, torch.Tensor]:
    W = W.double()
    if keep is not None:
        W = W[..., keep]
    N, T, _ = W.shape
    gram = torch.einsum("itd,jtd->ijt", W, W)
    energy = gram.diagonal(dim1=0, dim2=1).T.clamp_min(EPS)
    later = torch.triu(torch.ones(N, N, dtype=W.dtype), 1)
    cross = (gram * later[..., None]).sum(1)
    future = W.sum(0, keepdim=True) - W.cumsum(0)
    allpairs = torch.einsum("itd,iud->itu", W, future)
    other = (allpairs.sum(-1) - allpairs.diagonal(dim1=1, dim2=2)) / max(T - 1, 1)
    return dict(
        gram=gram,
        survival=1.0 + cross / energy,
        survival_swapped=1.0 + other / energy,
        energy=energy,
        final_energy=W.sum(0).pow(2).sum(-1),
        interference=(W[1:].sum(0).pow(2).sum(-1) / energy[1:].sum(0).clamp_min(EPS)),
    )


def coupling(O: torch.Tensor, P: torch.Tensor, groups: list[int], gen: torch.Generator, n_perm: int = 200):
    H = O.shape[0]
    U = O[:, 1:] / rms(O[:, 1:]).clamp_min(EPS)[..., None]
    C = torch.einsum("htd,gtd->hg", U, U) / U.shape[1]
    Q = P[:, 2:, 1:]
    Q = Q / Q.sum(-1, keepdim=True).clamp_min(EPS)
    S = torch.minimum(Q[:, None], Q[None]).sum(-1).mean(-1)
    g = torch.as_tensor(groups)
    off = ~torch.eye(H, dtype=torch.bool)

    def gap(M, lab):
        same = (lab[:, None] == lab[None]) & off
        return float(M[same].mean() - M[~same & off].mean())

    labs = [g[torch.randperm(H, generator=gen)] for _ in range(n_perm)]
    out = {}
    for name, M in (("write", C.abs()), ("pattern", S)):
        null = torch.tensor([gap(M, x) for x in labs])
        out[name + "_gap"] = gap(M, g)
        out[name + "_z"] = float((gap(M, g) - null.mean()) / null.std().clamp_min(EPS))
    ev = torch.linalg.eigvalsh(torch.einsum("htd,gtd->hg", O[:, 1:], O[:, 1:]).double()).clamp_min(0.0)
    out["effective_heads"] = float(ev.sum() ** 2 / ev.pow(2).sum().clamp_min(EPS))
    out["sink_mass"] = float(P[:, 1:, 0].mean())
    return out, C, S


# ======================================================================================
# STRIKE 1: Static Weight-Cloud Subspace Geometry & Unembedding Spectra
# ======================================================================================
def haar_orthogonal(d: int, gen: torch.Generator, dtype: torch.dtype = torch.float64) -> torch.Tensor:
    """Exact Haar-distributed orthogonal matrix in O(d) via Mezzadri QR sign-fixing."""
    Z = torch.randn(d, d, generator=gen, dtype=dtype)
    Q, R = torch.linalg.qr(Z)
    signs = torch.sign(R.diagonal())
    signs[signs == 0] = 1.0
    return Q * signs.unsqueeze(0)


def frobenius_static_alignment(
    A: torch.Tensor,
    B: torch.Tensor,
    Qs: list[torch.Tensor] | None = None,
    gen: torch.Generator | None = None,
    n_null: int = 16,
) -> dict[str, float]:
    """Cross-projection energy ||A B||_F vs exact Haar O(d) null E_Q[||A Q B||_F^2] = ||A||_F^2 ||B||_F^2 / d.

    A has shape [m, d] (e.g. MLP input map [W_gate; W_up] diag(g)); B has shape [d, n] (e.g. W_O).
    Uses exact Gram trace ||A Q B||_F^2 = tr(Q^T (A^T A) Q (B B^T)).
    """
    Af = A.double()
    Bf = B.double()
    d = Af.shape[1]
    GA = Af.T @ Af
    GB = Bf @ Bf.T
    frob_AB_sq = float((GA * GB).sum().clamp_min(0.0))
    frob_A_sq = float(GA.diagonal().sum().clamp_min(EPS))
    frob_B_sq = float(GB.diagonal().sum().clamp_min(EPS))
    haar_exp_sq = frob_A_sq * frob_B_sq / d
    rho = math.sqrt(frob_AB_sq / max(haar_exp_sq, EPS))

    if Qs is None:
        if gen is None:
            gen = torch.Generator().manual_seed(1337)
        Qs = [haar_orthogonal(d, gen, dtype=torch.float64) for _ in range(n_null)]
    null_rhos = []
    for Q in Qs:
        val_sq = float(((Q.T @ GA @ Q) * GB).sum().clamp_min(0.0))
        null_rhos.append(math.sqrt(val_sq / max(haar_exp_sq, EPS)))
    nt = torch.tensor(null_rhos, dtype=torch.float64)
    nm = float(nt.mean())
    ns = float(nt.std(unbiased=True)) if len(null_rhos) > 1 else 0.0
    z = (rho - nm) / max(ns, 1e-12)
    return dict(
        rho_frob=rho,
        null_mean=nm,
        null_std=ns,
        z_score=z,
        raw_norm_ratio=math.sqrt(frob_AB_sq / max(frob_A_sq * frob_B_sq, EPS)),
    )


def grassmann_subspace_overlap(
    U: torch.Tensor,
    V: torch.Tensor,
    ks: tuple[int, ...] = (8, 32, 64),
) -> dict[str, dict[str, float]]:
    """Principal-angle overlap between orthonormal column bases U, V in R^{d x kmax}.

    Exact Haar null expectation of mean(cos^2 theta_i) = ||U_k^T V_k||_F^2 / k is k / d.
    Enrichment = (d / k^2) * ||U_k^T V_k||_F^2 (equals 1.0 under isotropic Haar null).
    """
    d = U.shape[0]
    out: dict[str, dict[str, float]] = {}
    for k in ks:
        kk = min(k, U.shape[1], V.shape[1])
        M = U[:, :kk].double().T @ V[:, :kk].double()
        sv = torch.linalg.svdvals(M).clamp(0.0, 1.0)
        mean_cos2 = float(sv.pow(2).mean())
        haar_null = kk / float(d)
        out[f"k{k}"] = dict(
            k=kk,
            mean_cos2=mean_cos2,
            haar_null=haar_null,
            enrichment=mean_cos2 / max(haar_null, EPS),
            max_cos=float(sv[0]),
            mean_cos=float(sv.mean()),
        )
    return out


def weight_cloud_layer_geometry(
    W_O: torch.Tensor,
    W_in_list: list[torch.Tensor],
    ln_weight: torch.Tensor | None,
    W_down: torch.Tensor | None = None,
    Qs: list[torch.Tensor] | None = None,
    ks: tuple[int, ...] = (8, 32, 64),
) -> dict[str, Any]:
    """Full static weight-cloud analysis for one layer:
    - A_raw = stack(W_in_list) [M, d], A_ln = A_raw * diag(ln_weight)
    - Frobenius alignment with & without RMSNorm/LN gain vector g
    - Pure diagonal gain alignment diag(g) vs W_O (tests whether g alone drives gain!)
    - Grassmannian overlap of top-k left singular vectors of W_O vs top-k right singular vectors of A_ln
    - Output-to-output overlap W_down^T W_O (do attn & MLP write into shared subspaces?)
    """
    A_raw = torch.cat(W_in_list, dim=0).float()
    Wo = W_O.float()
    d = Wo.shape[0]
    g = torch.ones(d, dtype=torch.float32) if ln_weight is None else ln_weight.float().detach()
    A_ln = A_raw * g.unsqueeze(0)

    frob_ln = frobenius_static_alignment(A_ln, Wo, Qs=Qs)
    frob_raw = frobenius_static_alignment(A_raw, Wo, Qs=Qs)
    # Pure diagonal gain alignment: ||diag(g) W_O||_F / sqrt(||g||^2 ||W_O||_F^2 / d)
    GB_diag = Wo.double().pow(2).sum(1)  # row energies of W_O
    g2 = g.double().pow(2)
    diag_exp = float(g2.sum() * GB_diag.sum() / d)
    diag_rho = math.sqrt(float((g2 * GB_diag).sum()) / max(diag_exp, EPS))
    # Also diag(g) alignment with A_raw columns: ||A_raw diag(g)||_F / sqrt(||A_raw||_F^2 ||g||^2 / d)
    GA_diag = A_raw.double().pow(2).sum(0)
    diag_A_exp = float(g2.sum() * GA_diag.sum() / d)
    diag_A_rho = math.sqrt(float((g2 * GA_diag).sum()) / max(diag_A_exp, EPS))
    # g coefficient of variation & top-8 energy share
    g_cv = float(g.double().std() / g.double().abs().mean().clamp_min(EPS))
    g_top8 = float(g2.topk(min(8, d)).values.sum() / g2.sum().clamp_min(EPS))

    # SVD bases via d x d symmetric eigendecomposition (fast & exact)
    ev_o, U_o = torch.linalg.eigh((Wo.double() @ Wo.double().T))
    ev_o = ev_o.flip(0).clamp_min(0.0)
    U_o = U_o.flip(1)
    ev_a, V_a = torch.linalg.eigh((A_ln.double().T @ A_ln.double()))
    ev_a = ev_a.flip(0).clamp_min(0.0)
    V_a = V_a.flip(1)

    kmax = min(max(ks), d)
    grass = grassmann_subspace_overlap(U_o[:, :kmax], V_a[:, :kmax], ks=ks)

    # Effective ranks (participation ratio) of W_O and A_ln
    erank_wo = float(ev_o.sum().pow(2) / ev_o.pow(2).sum().clamp_min(EPS))
    erank_a = float(ev_a.sum().pow(2) / ev_a.pow(2).sum().clamp_min(EPS))

    res: dict[str, Any] = dict(
        frob_with_ln=frob_ln,
        frob_no_ln=frob_raw,
        ln_gain_on_wo_rho=diag_rho,
        ln_gain_on_mlp_rho=diag_A_rho,
        ln_weight_cv=g_cv,
        ln_weight_top8_energy=g_top8,
        grassmann=grass,
        erank_wo=erank_wo,
        erank_mlp_in=erank_a,
    )
    if W_down is not None:
        res["frob_wdown_wo"] = frobenius_static_alignment(W_down.float().T, Wo, Qs=Qs)
    return res


def unembedding_singular_basis(W_U: torch.Tensor, g_final: torch.Tensor | None = None) -> dict[str, torch.Tensor]:
    """Exact right singular basis V_U [d, d] and singular values sigma [d] of W_U [V, d]
    (and effective W_U diag(g_final)) via exact d x d Gram eigendecomposition.
    """
    Wu = W_U.double() if W_U.dtype == torch.float64 else W_U.float()
    G = (Wu.T @ Wu).double()
    ev, V = torch.linalg.eigh(G)
    ev = ev.flip(0).clamp_min(0.0)
    V = V.flip(1)  # columns are right singular vectors, descending sigma
    out = dict(V_raw=V, sigma_raw=ev.sqrt())
    if g_final is not None:
        gf = g_final.double()
        Geff = G * (gf[:, None] * gf[None, :])
        ev_e, V_e = torch.linalg.eigh(Geff)
        ev_e = ev_e.flip(0).clamp_min(0.0)
        V_e = V_e.flip(1)
        out["V_eff"] = V_e
        out["sigma_eff"] = ev_e.sqrt()
    else:
        out["V_eff"] = V
        out["sigma_eff"] = ev.sqrt()
    return out


def analyze_writes_in_unemb_basis(
    W_writes: torch.Tensor,
    ubasis: dict[str, torch.Tensor],
    top8_idx: torch.Tensor,
) -> dict[str, Any]:
    """Decompose Write-Erase Ledger & top-8 massive channels in unembedding singular basis.
    W_writes: [2L+1, T_nonbos, d].
    """
    V = ubasis["V_eff"]  # [d, d]
    sig = ubasis["sigma_eff"]  # [d]
    d = V.shape[0]
    k_band = min(64, d // 4)
    k10 = max(1, d // 10)

    # 1. Where do the top-8 massive residual coordinate axes sit in V_eff?
    # Row j of V is coordinates of standard basis vector e_j in V_eff!
    V_top8 = V[top8_idx, :]  # [8, d]
    e_top8_sq = V_top8.pow(2)  # each row sums to 1.0
    top10_share = float(e_top8_sq[:, :k10].sum() / e_top8_sq.sum())
    bot10_share = float(e_top8_sq[:, -k10:].sum() / e_top8_sq.sum())
    # Effective unembedding gain of top-8 dims vs all dims: ||W_U_eff e_j||^2 = sum_m sigma_m^2 V[j, m]^2
    col_gains = (V.pow(2) @ sig.pow(2)).sqrt()  # [d]
    top8_gain_ratio = float(col_gains[top8_idx].mean() / col_gains.mean().clamp_min(EPS))
    # Same for raw W_U
    Vr, sr = ubasis["V_raw"], ubasis["sigma_raw"]
    raw_gains = (Vr.pow(2) @ sr.pow(2)).sqrt()
    top8_raw_gain_ratio = float(raw_gains[top8_idx].mean() / raw_gains.mean().clamp_min(EPS))

    # 2. Rotate writes into V_eff basis and compute ledger survival in top/mid/bottom singular bands
    W_rot = torch.einsum("ntd,dm->ntm", W_writes.double(), V)
    bands = {
        "top_band": slice(0, k_band),
        "mid_band": slice(k_band, d - k_band),
        "bot_band": slice(d - k_band, d),
    }
    band_stats = {}
    for bname, sl in bands.items():
        Wb = W_rot[..., sl]
        L = ledger(Wb)
        surv = (L["survival"] * L["energy"]).sum(1) / L["energy"].sum(1).clamp_min(EPS)
        surv_sw = (L["survival_swapped"] * L["energy"]).sum(1) / L["energy"].sum(1).clamp_min(EPS)
        # Split into emb (0), attn (odd), mlp (even>=2)
        band_stats[bname] = dict(
            k_dims=int(Wb.shape[-1]),
            final_energy_share=float(L["final_energy"].mean() / W_writes.double().sum(0).pow(2).sum(-1).mean().clamp_min(EPS)),
            emb_survival=float(surv[0]),
            emb_survival_swapped=float(surv_sw[0]),
            attn_survival_med=float(surv[1::2].median()),
            attn_survival_swapped_med=float(surv_sw[1::2].median()),
            mlp_survival_med=float(surv[2::2].median()),
            mlp_survival_swapped_med=float(surv_sw[2::2].median()),
            sigma_mean=float(sig[sl].mean()),
        )

    return dict(
        d=d,
        k_band=k_band,
        sigma_eff_cond=float(sig[0] / sig[-1].clamp_min(EPS)),
        sigma_eff_erank=float(sig.pow(2).sum().pow(2) / sig.pow(4).sum().clamp_min(EPS)),
        top8_in_top10pct_unemb=top10_share,
        top8_in_bot10pct_unemb=bot10_share,
        null_10pct=k10 / float(d),
        top8_eff_unemb_gain_ratio=top8_gain_ratio,
        top8_raw_unemb_gain_ratio=top8_raw_gain_ratio,
        bands=band_stats,
    )


# ======================================================================================
# STRIKE 2: Surgical Attention-Write Subspace Projection (Necessity + Sufficiency)
# ======================================================================================
def surgical_subspace_patch_layer(
    net: Any,
    i: int,
    h_test: torch.Tensor,
    U_fit: torch.Tensor,
    ks: tuple[int, ...] = (1, 4, 8, 16, 32, 64),
    gen: torch.Generator | None = None,
) -> dict[str, Any]:
    """Inside the live forward pass at layer i, project out top-k fit attention-write subspace U_k
    (and matched random k-subspace null R_k), and also project random noise ONTO U_k (sufficiency).

    Measures whether the 1.07-1.35x MLP order-exchange excess collapses toward 1.0x!
    """
    if gen is None:
        gen = torch.Generator().manual_seed(2026 + i)
    fa = net.FA(i, h_test)
    fm = net.FM(i, h_test)
    da = fa - h_test
    d = h_test.shape[-1]

    def react_mlp(delta: torch.Tensor) -> torch.Tensor:
        return net.FM(i, h_test + delta) - fm - delta

    r_base = same_norm_random(da, gen)
    rm_real = react_mlp(da)
    rm_rand = react_mlp(r_base)
    base_ratio = float(ratio(rm_real, rm_rand)[0, 1:].median())

    out: dict[str, Any] = dict(k0_mlp_vs_random=base_ratio, by_k={})
    for k in ks:
        kk = min(k, U_fit.shape[1], d - 1)
        Uk = U_fit[:, :kk].to(da.dtype)  # [d, kk] orthonormal
        # Matched random k-subspace Rk
        Rk = torch.linalg.qr(torch.randn(d, kk, generator=gen, dtype=torch.float64))[0].to(da.dtype)

        # 1. Necessity: project out Uk from da (and rescale to original da norm, AND compare to r_perp!)
        da_proj_u = (da @ Uk) @ Uk.T
        da_perp_u = da - da_proj_u
        da_perp_u_rescaled = da_perp_u * (rms(da) / rms(da_perp_u).clamp_min(EPS)).unsqueeze(-1)
        r_perp_u = r_base - (r_base @ Uk) @ Uk.T
        r_perp_u_rescaled = r_perp_u * (rms(da) / rms(r_perp_u).clamp_min(EPS)).unsqueeze(-1)

        # Matched random-subspace projection out Rk
        da_perp_r = da - (da @ Rk) @ Rk.T
        da_perp_r_rescaled = da_perp_r * (rms(da) / rms(da_perp_r).clamp_min(EPS)).unsqueeze(-1)

        # 2. Sufficiency: project isotropic random noise ONTO Uk and rescale to rms(da)
        r_in_u = (r_base @ Uk) @ Uk.T
        r_in_u_rescaled = r_in_u * (rms(da) / rms(r_in_u).clamp_min(EPS)).unsqueeze(-1)
        r_in_r = (r_base @ Rk) @ Rk.T
        r_in_r_rescaled = r_in_r * (rms(da) / rms(r_in_r).clamp_min(EPS)).unsqueeze(-1)

        frac_energy_removed = float((da_proj_u[0, 1:].pow(2).sum() / da[0, 1:].pow(2).sum().clamp_min(EPS)))
        rm_perp_u = react_mlp(da_perp_u_rescaled)
        rm_rperp_u = react_mlp(r_perp_u_rescaled)
        rm_perp_r = react_mlp(da_perp_r_rescaled)
        rm_in_u = react_mlp(r_in_u_rescaled)
        rm_in_r = react_mlp(r_in_r_rescaled)

        out["by_k"][f"k{k}"] = dict(
            k=kk,
            da_energy_in_Uk=frac_energy_removed,
            # Necessity: real minus Uk vs unprojected random & vs orthogonal random
            necessity_vs_rand=float(ratio(rm_perp_u, rm_rand)[0, 1:].median()),
            necessity_vs_rperp=float(ratio(rm_perp_u, rm_rperp_u)[0, 1:].median()),
            # Matched random-subspace null: removing random k-dim subspace should NOT collapse excess
            null_rand_subspace_removed=float(ratio(rm_perp_r, rm_rand)[0, 1:].median()),
            # Sufficiency: random noise restricted to Uk vs isotropic random noise
            sufficiency_rand_in_Uk=float(ratio(rm_in_u, rm_rand)[0, 1:].median()),
            null_rand_in_Rk=float(ratio(rm_in_r, rm_rand)[0, 1:].median()),
        )
    return out


# ======================================================================================
# STRIKE 3: Exact 3-Way Leibniz Split & RoPE Continuous Position-Phase Light Cone
# ======================================================================================
def leibniz_light_cone(
    net: Any,
    i: int,
    h: torch.Tensor,
    tangent: torch.Tensor,
    pos: torch.Tensor | None = None,
    mask: torch.Tensor | None = None,
) -> dict[str, Any]:
    """Exact 3-way Leibniz decomposition of the tangent light cone through block i:
        J_total(v) = J_res(v) + J_V(v) + J_QK(v)
    Checked algebraically on every call!
    """
    T = h.shape[1]
    X = h.expand(T, -1, -1).contiguous()
    V = torch.zeros_like(X)
    V[torch.arange(T), torch.arange(T)] = tangent[0]
    Z = torch.zeros_like(X)
    pos_b = None if pos is None else pos.expand(T, -1).contiguous()

    def f_split(hr, hv, hqk):
        return net.FM(i, net.attn_split_eval(i, hr, hv, hqk, pos=pos_b, mask=mask))

    _, Y_tot = torch.func.jvp(f_split, (X, X, X), (V, V, V))
    _, Y_res = torch.func.jvp(f_split, (X, X, X), (V, Z, Z))
    _, Y_v = torch.func.jvp(f_split, (X, X, X), (Z, V, Z))
    _, Y_qk = torch.func.jvp(f_split, (X, X, X), (Z, Z, V))

    leibniz_err = float((Y_tot - (Y_res + Y_v + Y_qk)).norm() / Y_tot.norm().clamp_min(EPS))
    denom = tangent[0].pow(2).sum(-1).clamp_min(EPS)[:, None]  # [T, 1]

    F_tot = (Y_tot.pow(2).sum(-1) / denom).T
    F_res = (Y_res.pow(2).sum(-1) / denom).T
    F_v = (Y_v.pow(2).sum(-1) / denom).T
    F_qk = (Y_qk.pow(2).sum(-1) / denom).T
    # Signed cross-interference 2 <Y_v, Y_qk> / |v_s|^2 on off-diagonal targets
    C_vqk = (2.0 * (Y_v * Y_qk).sum(-1) / denom).T

    # Interior off-diagonal statistics
    sl = slice(1, T - 1)
    eye = torch.eye(T - 2, dtype=torch.bool)
    off = ~eye
    off_tot = float(F_tot[sl, sl][off].sum())
    off_v = float(F_v[sl, sl][off].sum())
    off_qk = float(F_qk[sl, sl][off].sum())
    off_cross = float(C_vqk[sl, sl][off].sum())
    # Verify exact off-diagonal energy closure: off_tot == off_v + off_qk + off_cross
    off_closure_err = abs(off_tot - (off_v + off_qk + off_cross)) / max(off_tot, EPS)
    inter_cos = off_cross / max(2.0 * math.sqrt(max(off_v * off_qk, 0.0)), EPS)

    return dict(
        F_total=F_tot,
        F_res=F_res,
        F_v=F_v,
        F_qk=F_qk,
        summary_total=cone_summary(F_tot),
        summary_v=cone_summary(F_v),
        summary_qk=cone_summary(F_qk),
        leibniz_identity_err=leibniz_err,
        offdiag_closure_err=off_closure_err,
        offdiag_v_energy=off_v,
        offdiag_qk_energy=off_qk,
        offdiag_cross_energy=off_cross,
        offdiag_v_share=off_v / max(off_v + off_qk, EPS),
        offdiag_qk_share=off_qk / max(off_v + off_qk, EPS),
        offdiag_vqk_cos=inter_cos,
        diag_res_energy=float(F_res[sl, sl].diagonal().sum()),
        diag_total_energy=float(F_tot[sl, sl].diagonal().sum()),
    )


def positional_phase_jvp_cone(net: Any, i: int, h: torch.Tensor, pos: torch.Tensor | None = None) -> dict[str, Any]:
    """Exact continuous Positional-Phase JVP Light Cone:
        F_pos[target, source] = || d (block_i(h, p)_target) / d p_source ||_2^2
    Holds hidden state h strictly fixed and differentiates purely w.r.t. continuous RoPE position p_s!
    """
    T = h.shape[1]
    p0 = (torch.arange(T, dtype=h.dtype)[None] if pos is None else pos.to(h.dtype))
    X = h.expand(T, -1, -1).contiguous()
    P = p0.expand(T, -1).contiguous()
    dP = torch.eye(T, dtype=h.dtype)

    def f_pos(p_in):
        return net.FM(i, net.attn_split_eval(i, X, X, X, pos=p_in))

    _, Y = torch.func.jvp(f_pos, (P,), (dP,))
    # Normalize by token state norm^2 so scale is comparable across layers & models
    h_e = h[0].pow(2).sum(-1).clamp_min(EPS)[None, :]  # [1, T] target norm^2? Normalize by mean |h|^2!
    mean_e = float(h[0, 1:].pow(2).sum(-1).mean().clamp_min(EPS))
    F_pos = (Y.pow(2).sum(-1) / mean_e).T  # [target, source]
    return dict(F_pos=F_pos, summary=cone_summary(F_pos))


# ======================================================================================
# STRIKE 4: Concept 5 LIVE — Interaction Plaquettes on [layer, token]
# ======================================================================================
def interaction_plaquettes(
    net: Any,
    i: int,
    h: torch.Tensor,
    tangent: torch.Tensor,
    eps_rel: float = 0.2,
    two_layer: bool = True,
) -> dict[str, Any]:
    """Exact 2D [layer, token] discrete mixed-derivative Interaction Plaquettes (Concept 5):
        Pi(s, t; r) = f(h + d_s + d_t)_r - f(h + d_s)_r - f(h + d_t)_r + f(h)_r
    where f = B_{i+1} o B_i (if two_layer and i+1 < L) else B_i.

    Exact algebraic identities:
      1. Linear model (even dense attention): Pi(s, t; r) == 0 identically.
      2. Token-decoupled nonlinear model (e.g. pure MLP stack): Pi(s, t; r) == 0 identically for s != t.
      3. Causal decoder: Pi(s, t; r) == 0 identically whenever r < max(s, t) (in particular for r = s < t!).
      4. Orthogonal rotation invariance: ||Pi(s, t; r)||_2 is invariant under h -> h Q^T.
    """
    T = h.shape[1]
    f = (lambda x: net.FM(i + 1, net.FA(i + 1, net.FM(i, net.FA(i, x))))) if (two_layer and i + 1 < net.L) else (lambda x: net.FM(i, net.FA(i, x)))

    # Scale-free perturbations: ||d_s||_2 = eps_rel * ||h_s||_2
    v_dir = tangent[0] / rms(tangent[0]).clamp_min(EPS).unsqueeze(-1)
    d_scale = eps_rel * rms(h[0]).unsqueeze(-1)
    deltas = v_dir * d_scale  # [T, d]

    # Base + all T single perturbations in one batch [T+1, T, d]
    X_single = h.expand(T + 1, -1, -1).clone()
    for s in range(T):
        X_single[s + 1, s] += deltas[s]
    Y_single = f(X_single)
    Y0 = Y_single[0]  # [T, d]
    dY = Y_single[1:] - Y0.unsqueeze(0)  # [T, T, d], dY[s] = f(h + d_s) - f(h)
    single_norm = dY.pow(2).sum((-1, -2)).sqrt().clamp_min(EPS)  # [T]

    # All unordered pairs (s, t) with 0 <= s < t < T
    pairs = [(s, t) for s in range(T) for t in range(s + 1, T)]
    n_pairs = len(pairs)
    X_pair = h.expand(n_pairs, -1, -1).clone()
    for idx, (s, t) in enumerate(pairs):
        X_pair[idx, s] += deltas[s]
        X_pair[idx, t] += deltas[t]

    # Chunked evaluation to keep peak memory tiny even for 1.5B models
    chunk = 32
    Y_pair_chunks = []
    for start in range(0, n_pairs, chunk):
        Y_pair_chunks.append(f(X_pair[start:start + chunk]))
    Y_pair = torch.cat(Y_pair_chunks, dim=0)  # [n_pairs, T, d]

    # Directed target curvature matrix C_dir[target, source] (readout at target r=t for s<t, r=s for s>t)
    # and symmetric total plaquette curvature C_tot[s, t]
    C_dir = torch.zeros(T, T, dtype=torch.float64)
    C_tot = torch.zeros(T, T, dtype=torch.float64)
    relay_num = 0.0
    relay_den = 0.0
    causal_leak_max = 0.0
    causal_leak_rel_max = 0.0
    bos_vals = []
    int_fwd_vals = []
    int_bwd_vals = []
    int_tot_vals = []

    for idx, (s, t) in enumerate(pairs):
        pi = (Y_pair[idx] - Y0 - dY[s] - dY[t]).double()  # [T, d]
        denom = float(torch.sqrt(single_norm[s].double() * single_norm[t].double()).clamp_min(EPS))
        tot_e = float(pi.pow(2).sum())
        tot_c = math.sqrt(tot_e) / denom
        c_at_t = float(pi[t].norm()) / denom  # forward readout: pair (s, t) read at later token t
        c_at_s = float(pi[s].norm()) / denom  # backward readout: pair (s, t) read at earlier token s
        C_dir[t, s] = c_at_t
        C_dir[s, t] = c_at_s
        C_tot[s, t] = tot_c
        C_tot[t, s] = tot_c
        # Causal check: any token r < t should be identically zero in causal model!
        if t > 0:
            leak = float(pi[:t].abs().max())
            if leak > causal_leak_max:
                causal_leak_max = leak
            leak_rel = float(pi[:t].norm() / Y0[:t].double().norm().clamp_min(EPS))
            if leak_rel > causal_leak_rel_max:
                causal_leak_rel_max = leak_rel
        # Relay share (energy landing at tokens r != s and r != t)
        if s >= 1:
            direct_e = float(pi[s].pow(2).sum() + pi[t].pow(2).sum())
            relay_num += max(tot_e - direct_e, 0.0)
            relay_den += tot_e
            int_fwd_vals.append(c_at_t)
            int_bwd_vals.append(c_at_s)
            int_tot_vals.append(tot_c)
        else:
            bos_vals.append(c_at_t)

    def _med(xs: list[float]) -> float:
        return float(torch.tensor(xs, dtype=torch.float64).median()) if xs else 0.0

    def _mean(xs: list[float]) -> float:
        return float(torch.tensor(xs, dtype=torch.float64).mean()) if xs else 0.0

    fwd_m = _mean(int_fwd_vals)
    bwd_m = _mean(int_bwd_vals)
    return dict(
        C_dir=C_dir,
        C_tot=C_tot,
        interior_fwd_mean=fwd_m,
        interior_fwd_median=_med(int_fwd_vals),
        interior_bwd_mean=bwd_m,
        interior_tot_mean=_mean(int_tot_vals),
        interior_tot_median=_med(int_tot_vals),
        bos_anchored_mean=_mean(bos_vals),
        bos_anchored_median=_med(bos_vals),
        bos_to_interior_ratio=_mean(bos_vals) / max(fwd_m, EPS),
        relay_3body_share=relay_num / max(relay_den, EPS),
        plaquette_arrow_log2=math.log2((fwd_m + 1e-20) / (bwd_m + 1e-20)),
        causal_leak_max=causal_leak_max,
        causal_leak_rel_max=causal_leak_rel_max,
    )


# ======================================================================================
# STRIKE 6: Streaming Safetensors Weight-Delta Spectral Tomography (Zero Double-Load)
# ======================================================================================
def matrix_delta_spectrum(W_base: torch.Tensor, W_inst: torch.Tensor, k_sub: int = 16) -> dict[str, float]:
    """Exact spectral & subspace-alignment tomography of Delta W = W_inst - W_base."""
    dt = torch.float64 if W_base.dtype == torch.float64 else torch.float32
    Wb = W_base.to(dt)
    Wi = W_inst.to(dt)
    dW = Wi - Wb
    fb = float(Wb.norm())
    fd = float(dW.norm())
    rel_frob = fd / max(fb, EPS)

    if Wb.ndim == 1:
        cos_sim = float(F.cosine_similarity(Wb.unsqueeze(0), Wi.unsqueeze(0)).item())
        return dict(rel_frob=rel_frob, frob_base=fb, frob_delta=fd, cosine=cos_sim)

    # Use smaller dimension Gram matrix so SVD is always fast (< 0.1s even for 8960 x 1536)
    m, n = Wb.shape
    transpose = m < n
    Mb = Wb.T if transpose else Wb  # [big, small]
    Md = dW.T if transpose else dW
    small = Mb.shape[1]

    Gb = (Mb.T @ Mb).double()
    Gd = (Md.T @ Md).double()
    ev_b, Vb = torch.linalg.eigh(Gb)
    ev_b = ev_b.flip(0).clamp_min(0.0)
    Vb = Vb.flip(1)
    ev_d, Vd = torch.linalg.eigh(Gd)
    ev_d = ev_d.flip(0).clamp_min(0.0)
    Vd = Vd.flip(1)

    spec_base = math.sqrt(float(ev_b[0]))
    spec_delta = math.sqrt(float(ev_d[0]))
    rel_spec = spec_delta / max(spec_base, EPS)

    # Roy-Vetterli spectral entropy effective rank & participation ratio
    def _ranks(ev: torch.Tensor) -> tuple[float, float]:
        s = ev.sum().clamp_min(EPS)
        p = (ev / s).clamp_min(1e-30)
        ent = float(-(p * p.log()).sum())
        pr = float(s.pow(2) / ev.pow(2).sum().clamp_min(EPS))
        return math.exp(ent), pr

    erank_ent_d, erank_pr_d = _ranks(ev_d)
    erank_ent_b, erank_pr_b = _ranks(ev_b)

    # Top-k right-singular-subspace alignment between dW and W_base vs exact Haar null k / small
    kk = min(k_sub, small)
    ov = float((Vb[:, :kk].T @ Vd[:, :kk]).pow(2).mean())
    haar = kk / float(small)
    # Also energy fraction of dW lying inside top-k base right singular subspace
    proj_e = float((Md.double() @ Vb[:, :kk]).pow(2).sum() / max(float(ev_d.sum()), EPS))

    return dict(
        shape=[int(m), int(n)],
        rel_frob=rel_frob,
        rel_spec=rel_spec,
        frob_base=fb,
        frob_delta=fd,
        spec_base=spec_base,
        spec_delta=spec_delta,
        delta_erank_entropy=erank_ent_d,
        delta_erank_pr=erank_pr_d,
        base_erank_entropy=erank_ent_b,
        base_erank_pr=erank_pr_b,
        subspace_k=kk,
        subspace_mean_cos2=ov,
        subspace_haar_null=haar,
        subspace_enrichment=ov / max(haar, EPS),
        delta_energy_in_base_topk=proj_e,
        delta_energy_in_base_topk_enrichment=proj_e / max(haar, EPS),
    )
