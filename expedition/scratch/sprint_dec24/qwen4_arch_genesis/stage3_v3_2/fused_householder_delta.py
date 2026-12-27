"""Stage-2 chunk_gated_delta_rule ABI. B,T,H,D inputs, B,H,Dk,Dv state.

g is log retention (<= 0), beta is the update strength in (0,2). Input q,k
are *raw*. The reference, tensor fallback, and JIT kernels are separate paths.
"""
import os
from contextlib import nullcontext

# Set before any optional FLA import. Never silently re-enable the TileLang path.
os.environ["FLA_TILELANG"] = "0"

import torch
import torch.nn.functional as F
import triton
import triton.language as tl
from packaging.version import Version
from torch.autograd.function import once_differentiable
from triton.runtime.interpreter import InterpretedFunction


def check_hopper_compatibility(sm, version):
    """Can also be exercised without a driver by passing a synthetic SM number."""
    if sm >= 90 and (os.environ.get("FLA_TILELANG") != "0" or Version(version) < Version("3.7.1")):
        raise RuntimeError("sm_90+ requires FLA_TILELANG=0 and Triton >= 3.7.1")


def householder_delta_ref_fp64(query, key, value, g, beta, chunk_size=32,
                               initial_state=None, output_final_state=False):
    """Independent differentiable FP64 oracle, one physical update per token."""
    del chunk_size
    batch, length, heads, width = query.size()
    nh, nv = value.shape[2:]
    if length == 0:
        return value.double(), initial_state if output_final_state else None
    state = (torch.zeros(batch, nh, width, nv, device=query.device, dtype=torch.float64)
             if initial_state is None else initial_state.double())
    outputs = []
    for t in range(length):
        x = query[:, t].double().repeat_interleave(nh // heads, dim=1)
        z = key[:, t].double().repeat_interleave(nh // heads, dim=1)
        x = x / torch.sqrt(width * (torch.sum(x.square(), -1, True) + 1e-6))
        z = z / torch.sqrt(torch.sum(z.square(), -1, True) + 1e-6)
        memory = torch.exp(g[:, t].double())[:, :, None, None] * state
        prediction = torch.einsum("bhk,bhkv->bhv", z, memory)
        update = beta[:, t].double().unsqueeze(-1) * (value[:, t].double() - prediction)
        state = memory + torch.einsum("bhk,bhv->bhkv", z, update)
        outputs.append(torch.einsum("bhk,bhkv->bhv", x, state))
    return torch.stack(outputs, 1), state if output_final_state else None


@torch.no_grad()
def householder_delta_adjoint_fp64(query, key, value, g, beta, initial_state, grad_out, grad_final):
    """Manual token VJP. No autograd, triangle operations, or inverse transitions."""
    b, n, h, d = query.shape
    hv, e = value.shape[2:]
    if hv % h:
        raise ValueError("value heads must be a multiple of key heads")
    rep = hv // h
    x = query.double().repeat_interleave(rep, 2)
    z = key.double().repeat_interleave(rep, 2)
    rx = torch.rsqrt((x * x).sum(-1, True) + 1e-6)
    rz = torch.rsqrt((z * z).sum(-1, True) + 1e-6)
    q, k = x * rx * (d ** -0.5), z * rz
    v, a, rate = value.double(), g.double().exp(), beta.double()
    s = (v.new_zeros(b, hv, d, e) if initial_state is None else initial_state.double())
    tape = []
    for i in range(n):
        m = s * a[:, i, :, None, None]
        ki = k[:, i].unsqueeze(-1)
        r = v[:, i] - (m * ki).sum(-2)
        u = rate[:, i, :, None] * r
        s = m + ki * u.unsqueeze(-2)
        tape.append((m, r, u, s))
    ds = torch.zeros_like(s) if grad_final is None else grad_final.double()
    dq, dk, dv, dg, db = map(torch.empty_like, (q, k, v, a, rate))
    for i in reversed(range(n)):
        m, r, u, s = tape[i]
        dy = grad_out[:, i].double().unsqueeze(-2)
        dq[:, i] = (s * dy).sum(-1)
        ds = ds + q[:, i].unsqueeze(-1) * dy
        du = (ds * k[:, i].unsqueeze(-1)).sum(-2)
        db[:, i] = (du * r).sum(-1)
        dv[:, i] = rate[:, i, :, None] * du
        dk[:, i] = (ds * u.unsqueeze(-2) - m * dv[:, i].unsqueeze(-2)).sum(-1)
        dm = ds - k[:, i].unsqueeze(-1) * dv[:, i].unsqueeze(-2)
        dg[:, i] = (dm * m).sum((-1, -2))
        ds = dm * a[:, i, :, None, None]
    dx = (dq - x * ((x * dq).sum(-1, True) * rx.square())) * rx * (d ** -0.5)
    dz = (dk - z * ((z * dk).sum(-1, True) * rz.square())) * rz
    return (dx.reshape(b, n, h, rep, d).sum(3), dz.reshape(b, n, h, rep, d).sum(3),
            dv, dg, db, ds)


def _check_layout(query, key, value, g, beta, chunk_size, state):
    if query.ndim != 4 or key.shape != query.shape or value.ndim != 4:
        raise ValueError("expected raw q,k,v in B,T,H,D layout")
    b, n, h, d = query.shape
    hv, e = value.shape[2:]
    if (min(b, h, hv, d, e) < 1 or hv % h or value.shape[:2] != (b, n)
            or g.shape != (b, n, hv) or beta.shape != g.shape):
        raise ValueError("incompatible heads, sequence or gate shape")
    if chunk_size != 32:
        raise ValueError("chunk_size must be 32 (C>32 rejected per cond(ut)=Theta(C^2))")
    if state is not None and state.shape != (b, hv, d, e):
        raise ValueError("expected initial state B,Hv,Dk,Dv")
    for arg in (query, key, value, g, beta, state):
        if arg is not None and (arg.device != query.device or not arg.is_floating_point()):
            raise ValueError("all inputs must be floating point and colocated")


def _prefix_states(a, b, initial):
    """Inclusive parallel prefix of affine maps S -> aS+b, O(log nc) rounds."""
    for level in range((a.shape[2] - 1).bit_length()):
        lag = 1 << level
        right = a[:, :, lag:]
        b = torch.cat((b[:, :, :lag], right @ b[:, :, :-lag] + b[:, :, lag:]), dim=2)
        a = torch.cat((a[:, :, :lag], right @ a[:, :, :-lag]), dim=2)
    return torch.cat((initial[:, :, None], a @ initial[:, :, None] + b), dim=2)


def householder_delta_chunk_vectorized(query, key, value, g, beta, chunk_size=32,
                                       initial_state=None, output_final_state=False):
    """Pure tensor graph for torch.compile. Parallel block inversion and affine scan."""
    _check_layout(query, key, value, g, beta, chunk_size, initial_state)
    b, n, h, d = query.shape
    hv, e = value.shape[2:]
    if n == 0:
        return value.to(query.dtype), initial_state if output_final_state else None
    c = chunk_size
    pad = (-n) % c
    nc = (n + pad) // c
    dtype = torch.float64 if query.dtype == torch.float64 else torch.float32
    with torch.amp.autocast(device_type=query.device.type, enabled=False):
        q = query.to(dtype).repeat_interleave(hv // h, 2)
        k = key.to(dtype).repeat_interleave(hv // h, 2)
        q = q * ((q * q).sum(-1, True) + 1e-6).rsqrt() * d ** -0.5
        k = k * ((k * k).sum(-1, True) + 1e-6).rsqrt()
        q, k, v = [F.pad(t.transpose(1, 2), (0, 0, 0, pad)).reshape(b, hv, nc, c, -1)
                   for t in (q, k, value.to(dtype))]
        log_a, rate = [F.pad(t.to(dtype).transpose(1, 2), (0, pad)).reshape(b, hv, nc, c, 1)
                       for t in (g, beta)]
        prefix = log_a.cumsum(-2)
        end = prefix[..., -1:, :]
        row = torch.arange(c, device=q.device)
        i, j = row[:, None], row[None, :]
        # Sum each interval directly. Subtracting long prefixes loses a small g
        # after a strong reset (e.g. -1000 followed by -0.01).
        intervals = torch.where(i > j, log_a, 0.0).cumsum(-2)
        decay = intervals.masked_fill(i < j, -torch.inf).exp()
        lower = rate * (k @ k.mT) * decay
        inv = torch.eye(c, device=q.device, dtype=dtype)
        # Combine adjacent triangular inverses without large cancelling Neumann powers.
        for level in range(c.bit_length() - 1):
            cross = ((i >> level) == (j >> level) + 1) & (((i >> level) % 2) == 1)
            block = torch.where(cross, lower, 0.0)
            inv = inv - (block if level == 0 else inv @ block @ inv)
        weighted = inv * rate.mT
        base_q, base_k = q * prefix.exp(), k * prefix.exp()
        f = k * decay[..., -1:, :].mT
        u0, w = weighted @ v, weighted @ base_k
        a = end.exp() * torch.eye(d, device=q.device, dtype=dtype) - f.mT @ w
        s0 = (q.new_zeros((b, hv, d, e)) if initial_state is None else initial_state.to(dtype))
        states = _prefix_states(a, f.mT @ u0, s0)
        before = states[:, :, :-1]
        u = u0 - w @ before
        out = base_q @ before + ((q @ k.mT) * decay) @ u
        y = out.reshape(b, hv, -1, e)[:, :, :n].transpose(1, 2).to(query.dtype)
        return y, (states[:, :, -1].contiguous() if output_final_state else None)


# Lazy full-graph Inductor entry point. The eager function remains usable during audits.
compiled_householder_delta = torch.compile(householder_delta_chunk_vectorized,
                                           fullgraph=True, dynamic=False)


@triton.jit
def _mm(a, b):
    # TF32 rounding inside a triangular inverse can corrupt near-reflections.
    return tl.dot(a, b, input_precision="ieee")


@triton.jit
def _inverse32(lower, rows):
    i, j = rows[:, None], rows[None, :]
    eye = (i == j).to(tl.float32)
    inv = eye - tl.where((i // 2) == (j // 2), lower, 0.0)
    # Four stages join 2x2 blocks into 4, 8, 16 and finally 32.
    for level in tl.static_range(1, 5):
        cross = (((i >> level) & 1) == 1) & ((i >> level) == (j >> level) + 1)
        inv = inv - _mm(_mm(inv, tl.where(cross, lower, 0.0)), inv)
    return inv


@triton.jit
def _wy(Q, K, V, G, BETA, state, bt, h, valid, row,
        H: tl.constexpr, D: tl.constexpr, E: tl.constexpr,
        QS: tl.constexpr, KS: tl.constexpr, VS: tl.constexpr):
    di, ei = tl.arange(0, D), tl.arange(0, E)
    qi = bt[:, None] * QS + h * D + di[None, :]
    ki = bt[:, None] * KS + h * D + di[None, :]
    vi = bt[:, None] * VS + h * E + ei[None, :]
    x = tl.load(Q + qi, valid[:, None], 0.).to(tl.float32)
    z = tl.load(K + ki, valid[:, None], 0.).to(tl.float32)
    v = tl.load(V + vi, valid[:, None], 0.).to(tl.float32)
    b = tl.load(BETA + bt * H + h, valid, 0.).to(tl.float32)
    g = tl.load(G + bt * H + h, valid, 0.).to(tl.float32)
    rx = tl.rsqrt(tl.sum(x * x, 1) + 1.e-6)
    rz = tl.rsqrt(tl.sum(z * z, 1) + 1.e-6)
    q = x * rx[:, None] * (D ** -0.5)
    k = z * rz[:, None]
    c = tl.cumsum(g, 0)
    last = tl.sum(tl.where(row == 31, c, 0.), 0)
    causal = row[:, None] >= row[None, :]
    intervals = tl.cumsum(tl.where(row[:, None] > row[None, :], g[:, None], 0.), 0)
    decay = tl.exp(tl.where(causal, intervals, -float("inf")))
    strict = tl.where(row[:, None] > row[None, :], decay, 0.)
    r = _mm(k, tl.trans(k)) * strict
    w = _inverse32(b[:, None] * r, row)
    a = _mm(q, tl.trans(k)) * decay
    p, f = tl.exp(c), tl.sum(tl.where(row[:, None] == 31, decay, 0.), 0)
    base = v - _mm(k * p[:, None], state)
    u = _mm(w, b[:, None] * base)
    y = _mm(q * p[:, None], state) + _mm(a, u)
    return y, u, k, f, tl.exp(last), q, rx, rz, v, b, p, decay, strict, r, w, a, base


@triton.jit
def _hd_forward(Q, K, V, G, BETA, S0, Y, TAPE, SN, T,
                H: tl.constexpr, D: tl.constexpr, E: tl.constexpr,
                QS: tl.constexpr, KS: tl.constexpr, VS: tl.constexpr,
                HAS_INITIAL: tl.constexpr, SAVE: tl.constexpr, FINAL: tl.constexpr):
    bh = tl.program_id(0)
    batch, h = bh // H, bh % H
    row, di, ei = tl.arange(0, 32), tl.arange(0, D), tl.arange(0, E)
    sid = di[:, None] * E + ei[None, :]
    if HAS_INITIAL:
        state = tl.load(S0 + bh * D * E + sid).to(tl.float32)
    else:
        state = tl.full((D, E), 0., tl.float32)
    chunks = tl.cdiv(T, 32)
    for idx in tl.range(0, chunks, num_stages=1):
        if SAVE:
            tl.store(TAPE + (bh * chunks + idx) * D * E + sid, state)
        t = idx * 32 + row
        bt, valid = batch * T + t, t < T
        y, u, k, f, end, _, _, _, _, _, _, _, _, _, _, _, _ = _wy(
            Q, K, V, G, BETA, state, bt, h, valid, row, H, D, E, QS, KS, VS)
        tl.store(Y + (bt * H + h)[:, None] * E + ei[None, :], y, valid[:, None])
        state = state * end + _mm(tl.trans(k * f[:, None]), u)
    if FINAL:
        tl.store(SN + bh * D * E + sid, state)


@triton.jit
def _hd_backward(Q, K, V, G, BETA, TAPE, DY, DSN, DQ, DK, DV, DG, DBETA, DS0, T,
                 H: tl.constexpr, D: tl.constexpr, E: tl.constexpr,
                 QS: tl.constexpr, KS: tl.constexpr, VS: tl.constexpr,
                 HAS_DY: tl.constexpr, HAS_DSN: tl.constexpr, WRITE_DS0: tl.constexpr):
    bh = tl.program_id(0)
    batch, h = bh // H, bh % H
    row, di, ei = tl.arange(0, 32), tl.arange(0, D), tl.arange(0, E)
    sid = di[:, None] * E + ei[None, :]
    if HAS_DSN:
        ds = tl.load(DSN + bh * D * E + sid).to(tl.float32)
    else:
        ds = tl.full((D, E), 0., tl.float32)
    chunks = tl.cdiv(T, 32)
    for rev in tl.range(0, chunks, num_stages=1):
        idx = chunks - 1 - rev
        t = idx * 32 + row
        bt, valid = batch * T + t, t < T
        state = tl.load(TAPE + (bh * chunks + idx) * D * E + sid)
        y, u, k, f, end, q, rx, rz, v, b, p, decay, strict, r, w, a, base = _wy(
            Q, K, V, G, BETA, state, bt, h, valid, row, H, D, E, QS, KS, VS)
        address = bt * H + h
        qi = address[:, None] * D + di[None, :]
        vi = address[:, None] * E + ei[None, :]
        if HAS_DY:
            dy = tl.load(DY + vi, valid[:, None], 0.).to(tl.float32)
        else:
            dy = tl.full((32, E), 0., tl.float32)
        from_state = _mm(k * f[:, None], ds)
        du = _mm(tl.trans(a), dy) + from_state
        dz = _mm(tl.trans(w), du)
        dv = b[:, None] * dz
        # Inclusive suffix guarantees an exactly zero future VJP for a prefix loss.
        terminal = end * tl.sum(state * ds) + tl.sum(u * from_state)
        change = tl.sum(y * dy - v * dv, 1)
        dg = terminal + tl.cumsum(change, 0, reverse=True)
        tl.store(DG + address, dg, valid)
        db = tl.sum(dz * (base - _mm(r, u)), 1)
        tl.store(DBETA + address, db, valid)
        tl.store(DV + vi, dv, valid[:, None])
        da = _mm(dy, tl.trans(u)) * decay
        dr = -_mm(dv, tl.trans(u)) * strict
        dq = _mm(dy, tl.trans(state)) * p[:, None] + _mm(da, k)
        dk = _mm(u, tl.trans(ds)) * f[:, None] - _mm(dv, tl.trans(state)) * p[:, None]
        dk += _mm(tl.trans(da), q) + _mm(dr + tl.trans(dr), k)
        # VJP of x / sqrt(x.x + eps), accounting for query scale.
        dx = (dq - q * (D * tl.sum(q * dq, 1))[:, None]) * (rx * (D ** -0.5))[:, None]
        dzraw = (dk - k * tl.sum(k * dk, 1)[:, None]) * rz[:, None]
        tl.store(DQ + qi, dx, valid[:, None])
        tl.store(DK + qi, dzraw, valid[:, None])
        ds = end * ds + _mm(tl.trans(q * p[:, None]), dy) - _mm(tl.trans(k * p[:, None]), dv)
    if WRITE_DS0:
        tl.store(DS0 + bh * D * E + sid, ds)


def _packed_or_view(x):
    """Allow fused linear().chunk(3) views without any QKV materialization."""
    b, n, h, d = x.shape
    if (x.stride(-1) == 1 and x.stride(2) == d and x.stride(1) >= h * d
            and (b == 1 or x.stride(0) == n * x.stride(1))):
        return x
    return x.clone(memory_format=torch.contiguous_format)


def _device_scope(device):
    if device.type == "cpu" and isinstance(_hd_forward, InterpretedFunction):
        return nullcontext()  # Explicit CPU interpretation for numerical preflight.
    major, minor = torch.cuda.get_device_capability(device)
    check_hopper_compatibility(major * 10 + minor, triton.__version__)
    return torch.cuda.device(device)


class _FusedHD(torch.autograd.Function):
    """One CTA per sequence/head. Each CTA owns every state and gradient it writes."""

    @staticmethod
    def forward(ctx, q, k, v, g, beta, s0, save, final):
        ctx.set_materialize_grads(False)
        b, n, h, d = q.shape
        e = v.shape[3]
        y = torch.empty(v.shape, dtype=q.dtype, device=q.device)
        tape = q.new_empty((b, h, triton.cdiv(n, 32), d, e), dtype=torch.float32) if save else None
        sn = q.new_empty((b, h, d, e), dtype=torch.float32) if final else None
        strides = q.stride(1), k.stride(1), v.stride(1)
        with _device_scope(q.device):
            _hd_forward[(b * h,)](q, k, v, g, beta, s0, y, tape, sn, n,
                                  h, d, e, *strides, s0 is not None, save, final,
                                  num_warps=8 if d == 32 else 4, num_stages=1, enable_fp_fusion=True)
        if save:
            ctx.save_for_backward(q, k, v, g, beta, tape)
        return y, sn

    @staticmethod
    @once_differentiable
    def backward(ctx, dy, dsn):
        q, k, v, g, beta, tape = ctx.saved_tensors
        b, n, h, d = q.shape
        e = v.shape[3]
        dq, dk, dv, dg, dbeta = (torch.empty_like(t, memory_format=torch.contiguous_format)
                                 for t in (q, k, v, g, beta))
        ds0 = q.new_empty((b, h, d, e), dtype=torch.float32) if ctx.needs_input_grad[5] else None
        strides = q.stride(1), k.stride(1), v.stride(1)
        with _device_scope(q.device):
            _hd_backward[(b * h,)](
                q, k, v, g, beta, tape,
                None if dy is None else dy.contiguous(), None if dsn is None else dsn.contiguous(),
                dq, dk, dv, dg, dbeta, ds0, n, h, d, e, *strides,
                dy is not None, dsn is not None, ds0 is not None,
                num_warps=8, num_stages=1, enable_fp_fusion=True)
        return dq, dk, dv, dg, dbeta, ds0, None, None


_LAST_BACKEND = "uninitialized"


def get_last_hd_backend():
    """Return the actual backend executed by the most recent fused_householder_delta call."""
    return _LAST_BACKEND


def fused_householder_delta(query, key, value, g, beta, chunk_size=32,
                            initial_state=None, output_final_state=False):
    """Drop-in for architecture_v2.chunk_gated_delta_rule. First-order CUDA VJP.

    For the audited hot path use C=32 and Dk=Dv in {16,32}. Other widths, FP64 and
    CPUs have a differentiable tensor path. The caller supplies finite gates
    in the documented domain. No data-dependent host reads during capture.
    """
    global _LAST_BACKEND
    _check_layout(query, key, value, g, beta, chunk_size, initial_state)
    b, n, hk, d = query.shape
    hv, e = value.shape[2:]
    inputs = query, key, value, g, beta, initial_state
    supported = (torch.bfloat16, torch.float16, torch.float32)
    interpret = query.device.type == "cpu" and isinstance(_hd_forward, InterpretedFunction)
    if ((not query.is_cuda and not interpret) or n == 0 or chunk_size != 32 or (d, e) not in ((16, 16), (32, 32))
            or any(x is not None and x.dtype not in supported for x in inputs)):
        _LAST_BACKEND = "fallback"
        return householder_delta_chunk_vectorized(query, key, value, g, beta, chunk_size,
                                                  initial_state, output_final_state)
    if hk != hv:
        query = query.repeat_interleave(hv // hk, dim=2)
        key = key.repeat_interleave(hv // hk, dim=2)
    q, k, v = map(_packed_or_view, (query, key, value))
    # Keep Triton address arithmetic within signed 32-bit limits, including tail lanes.
    if max((b * n + 31) * max(q.stride(1), k.stride(1), v.stride(1), hv * d),
           b * hv * triton.cdiv(n, 32) * d * e) >= 2**31:
        raise ValueError("sequence too large for 32-bit indexing")
    s0 = None if initial_state is None else initial_state.to(torch.float32).contiguous()
    save = torch.is_grad_enabled() and any(x is not None and x.requires_grad for x in inputs)
    _LAST_BACKEND = "triton_interpret" if interpret else "triton"
    return _FusedHD.apply(q, k, v, g.contiguous(), beta.contiguous(), s0, save, output_final_state)


chunk_gated_delta_rule = fused_householder_delta
