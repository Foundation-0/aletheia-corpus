"""Single-token WD-CSD, contiguous [batch, heads, tokens, dim], SM86.

Use Plan(k,v,Hq).decode(q). Scratch buffers (including result) are reused.
One plan per stream. Caller owns KV storage, writes new token before decode,
and must rebuild after changes before the tail block. See METHODS.md.
"""

import math
import torch
import triton
import triton.language as tl


@triton.jit
def _geometry(
    K,
    V,
    Mu,
    Radius,
    Vmax,
    T,
    CAP: tl.constexpr,
    M: tl.constexpr,
    D: tl.constexpr,
    BK: tl.constexpr,
    TAIL: tl.constexpr,
):
    h = tl.program_id(0)
    m = (T - 1) // BK if TAIL else tl.program_id(1)
    b = m * BK + tl.arange(0, BK)
    d = tl.arange(0, D)
    ix = (h * CAP + b[:, None]) * D + d[None, :]
    k = tl.load(K + ix, b[:, None] < T, 0.0).to(tl.float32)
    v = tl.load(V + ix, b[:, None] < T, 0.0).to(tl.float32)
    mu = tl.sum(k, 0) / tl.minimum(T - m * BK, BK).to(tl.float32)
    z = tl.where(b[:, None] < T, k - mu[None, :], 0.0)
    r = tl.sqrt(tl.max(tl.sum(z * z, 1), 0))
    vm = tl.sqrt(tl.max(tl.sum(v * v, 1), 0))
    tl.store(Mu + (h * M + m) * D + d, mu)
    tl.store(Radius + h * M + m, r * 1.00002 + 1.0e-15)
    tl.store(Vmax + h * M + m, vm * 1.00002 + 1.0e-15)


@triton.jit
def _screen(
    Q,
    K,
    Mu,
    Radius,
    Vmax,
    Flag,
    Id,
    Count,
    Upper,
    Lower,
    Cert,
    T,
    tau,
    SCALE: tl.constexpr,
    TAIL_WEIGHT: tl.constexpr,
    G: tl.constexpr,
    CAP: tl.constexpr,
    M: tl.constexpr,
    N: tl.constexpr,
    BK: tl.constexpr,
    D: tl.constexpr,
    BOS: tl.constexpr,
    WINDOW: tl.constexpr,
    GROUPED: tl.constexpr,
):
    h = tl.program_id(0)
    kv = h // G
    m = tl.arange(0, N)
    d = tl.arange(0, D)
    valid = m * BK < T
    q = tl.load(Q + h * D + d).to(tl.float32)
    mu = tl.load(Mu + (kv * M + m[:, None]) * D + d[None, :], valid[:, None], 0.0)
    r = tl.load(Radius + kv * M + m, valid, 0.0)
    vm = tl.max(tl.load(Vmax + kv * M + m, valid, 0.0), 0)
    norm = tl.sqrt(tl.sum(q * q, 0)) * SCALE
    center = tl.sum(mu * q[None, :], 1) * SCALE
    mag = norm * (tl.sqrt(tl.sum(mu * mu, 1)) + r)
    guard = 0.0001 * (1.0 + mag)
    ub = center + norm * r + guard
    # Mean score lower-bounds the maximum. Token zero is also a witness,
    # independently of whether the BOS policy forces the first block.
    k0 = tl.load(K + kv * CAP * D + d).to(tl.float32)
    s0 = tl.sum(k0 * q, 0) * SCALE - 0.0001 * (1.0 + norm * tl.sqrt(tl.sum(k0 * k0, 0)))
    anchor = tl.maximum(s0, tl.max(tl.where(valid, center - guard, -float("inf")), 0))
    keep = (ub >= anchor - tau + 0.00001 * (1.0 + tl.abs(anchor) + tau)) | ((m + 1) * BK > T - WINDOW)
    if BOS:
        keep = keep | (m == 0)
    flag = (keep & valid).to(tl.int32)
    count = tl.sum(flag, 0)
    if GROUPED:
        tl.store(Flag + h * M + m, flag, m < M)
    else:
        loc = tl.cumsum(flag, 0) - 1
        tl.store(Id + h * M + loc, m, flag != 0)
    tl.store(Count + h, count)
    tl.store(Upper + h * M + m, ub, valid)
    tl.store(Lower + h, anchor)
    dropped = (tl.cdiv(T, BK) - count) * BK
    tl.store(Cert + h, 2.0001 * vm * tl.minimum(1.0, dropped * TAIL_WEIGHT))


@triton.jit
def _decode(
    Q,
    K,
    V,
    Id,
    Count,
    Part,
    Max,
    Mass,
    T,
    SCALE: tl.constexpr,
    CAP: tl.constexpr,
    M: tl.constexpr,
    G: tl.constexpr,
    BK: tl.constexpr,
    D: tl.constexpr,
    S: tl.constexpr,
    SPARSE: tl.constexpr,
):
    h, s = tl.program_id(0), tl.program_id(1)
    n = tl.load(Count + h) if SPARSE else tl.cdiv(T, BK)
    d = tl.arange(0, D)
    q = tl.load(Q + h * D + d).to(tl.float32)
    top = -float("inf")
    mass = 0.0
    acc = tl.full((D,), 0.0, tl.float32)
    for i in range(s, n, S):
        m = tl.load(Id + h * M + i) if SPARSE else i
        t = m * BK + tl.arange(0, BK)
        ix = ((h // G) * CAP + t[:, None]) * D + d[None, :]
        k = tl.load(K + ix, t[:, None] < T, 0.0).to(tl.float32)
        v = tl.load(V + ix, t[:, None] < T, 0.0).to(tl.float32)
        score = tl.where(t < T, tl.sum(k * q[None, :], 1) * SCALE, -float("inf"))
        new = tl.maximum(top, tl.max(score, 0))
        a = tl.exp(top - new)
        w = tl.exp(score - new)
        acc = acc * a + tl.sum(v * w[:, None], 0)
        mass = mass * a + tl.sum(w, 0)
        top = new
    j = h * S + s
    tl.store(Part + j * D + d, acc)
    tl.store(Max + j, top)
    tl.store(Mass + j, mass)


@triton.jit
def _union(Flag, Id, Count, M: tl.constexpr, N: tl.constexpr, G: tl.constexpr, GP: tl.constexpr):
    kv = tl.program_id(0)
    g = tl.arange(0, GP)
    m = tl.arange(0, N)
    flags = tl.load(
        Flag + (kv * G + g[:, None]) * M + m[None, :], (g[:, None] < G) & (m[None, :] < M), 0
    )
    use = tl.max(flags, 0).to(tl.int32)
    loc = tl.cumsum(use, 0) - 1
    tl.store(Id + kv * M + loc, m, use != 0)
    tl.store(Count + kv, tl.sum(use, 0))


@triton.jit
def _group_decode(
    Q,
    K,
    V,
    Id,
    Count,
    Part,
    Max,
    Mass,
    T,
    SCALE: tl.constexpr,
    CAP: tl.constexpr,
    M: tl.constexpr,
    G: tl.constexpr,
    BK: tl.constexpr,
    D: tl.constexpr,
    S: tl.constexpr,
    SPARSE: tl.constexpr,
    FULL: tl.constexpr,
):
    kv, s = tl.program_id(0), tl.program_id(1)
    d = tl.arange(0, D)
    g = tl.arange(0, 16)
    q = tl.load(Q + (kv * G + g[:, None]) * D + d[None, :], g[:, None] < G, 0.0)
    n = tl.load(Count + kv) if SPARSE else tl.cdiv(T, BK)
    acc = tl.full((16, D), 0.0, tl.float32)
    top = tl.full((16,), -float("inf"), tl.float32)
    mass = tl.full((16,), 0.0, tl.float32)
    for i in range(s, n, S):
        m = tl.load(Id + kv * M + i) if SPARSE else i
        t = m * BK + tl.arange(0, BK)
        ix = (kv * CAP + t[:, None]) * D + d[None, :]
        if FULL:
            k = tl.load(K + ix)
            v = tl.load(V + ix)
        else:
            k = tl.load(K + ix, t[:, None] < T, 0.0)
            v = tl.load(V + ix, t[:, None] < T, 0.0)
        a = tl.dot(q, tl.trans(k)) * SCALE
        if not FULL:
            a = tl.where(t[None, :] < T, a, -float("inf"))
        new = tl.maximum(top, tl.max(a, 1))
        w = tl.exp(a - new[:, None])
        c = tl.exp(top - new)
        acc = tl.dot(w.to(v.dtype), v, acc * c[:, None])
        mass = mass * c + tl.sum(w, 1)
        top = new
    z = (kv * G + g) * S + s
    tl.store(Part + z[:, None] * D + d[None, :], acc, g[:, None] < G)
    tl.store(Max + z, top, g < G)
    tl.store(Mass + z, mass, g < G)


@triton.jit
def _merge(Part, Max, Mass, Out, D: tl.constexpr, S: tl.constexpr):
    h = tl.program_id(0)
    j = h * S + tl.arange(0, S)
    d = tl.arange(0, D)
    peak = tl.load(Max + j)
    a = tl.exp(peak - tl.max(peak, 0))
    z = tl.sum(a * tl.load(Mass + j), 0)
    x = tl.load(Part + j[:, None] * D + d[None, :])
    tl.store(Out + h * D + d, tl.sum(a[:, None] * x, 0) / z)


class Plan:
    """A fixed-capacity online index. Finite FP16/BF16 inputs, abs <= 2**16.
    cert bounds per-head Euclidean truncation error in exact arithmetic.
    """

    def __init__(
        self, k, v, heads, block=64, tau=18.0, window=128, length=None, splits=None, grouped=False
    ):
        b, hk, capacity, d = k.shape
        if not (
            k.is_cuda
            and k.device == v.device
            and k.shape == v.shape
            and k.is_contiguous()
            and v.is_contiguous()
            and k.dtype == v.dtype
            and k.dtype in (torch.bfloat16, torch.float16)
            and d in (64, 128)
            and block in (32, 64)
            and 1 <= capacity <= 32768
            and heads > 0
            and heads % hk == 0
            and window >= 0
            and 0 <= tau <= 60
        ):
            raise ValueError("invalid KV layout, heads or policy")
        self.k, self.v = k, v
        self.qshape = (b, heads, 1, d)
        self.hk, self.h, self.g = b * hk, b * heads, heads // hk
        self.grouped = grouped
        if grouped and self.g > 16:
            raise ValueError("group size exceeds 16")
        self.cap, self.d, self.bk = capacity, d, block
        self.tau, self.window = float(tau), window
        self.m = m = triton.cdiv(capacity, block)
        self.s = s = splits or (
            min(64, triton.next_power_of_2(m))
            if grouped
            else min(64, triton.next_power_of_2(triton.cdiv(m, 8)))
        )
        if s not in (1, 2, 4, 8, 16, 32, 64):
            raise ValueError("invalid split count")

        def buf(*shape, dtype=torch.float32):
            return torch.empty(shape, device=k.device, dtype=dtype)

        self.mu = buf(self.hk, m, d)
        self.radius, self.vmax = buf(self.hk, m), buf(self.hk, m)
        self.flag = buf(self.h, m, dtype=torch.int8)
        self.idx = buf(self.hk if grouped else self.h, m, dtype=torch.int32)
        self.union_count = buf(self.hk, dtype=torch.int32)
        self.count = buf(self.h, dtype=torch.int32)
        self.ub, self.lb, self.cert = buf(self.h, m), buf(self.h), buf(self.h)
        self.part = buf(self.h, s, d)
        self.peak, self.mass = buf(self.h, s), buf(self.h, s)
        self.out = buf(*self.qshape)
        self.rebuild(capacity if length is None else length)

    def _index(self, t, tail):
        if not 1 <= t <= self.cap:
            raise ValueError("length outside cache")
        _geometry[(self.hk, 1 if tail else triton.cdiv(t, self.bk))](
            self.k,
            self.v,
            self.mu,
            self.radius,
            self.vmax,
            t,
            self.cap,
            self.m,
            self.d,
            self.bk,
            tail,
            num_warps=4,
        )
        self.length = t

    def rebuild(self, length):
        self._index(length, False)

    def decode(self, q, bos=True, dense=False, length=None):
        """Refresh the last block and decode. For append, pass length=old+1.
        Dense comparison skips the entire index path. Output is FP32.
        """
        if (
            q.shape != self.qshape
            or q.device != self.k.device
            or q.dtype != self.k.dtype
            or not q.is_contiguous()
        ):
            raise ValueError("invalid Q")
        t = self.length if length is None else length
        if t not in (self.length, self.length + 1) or (dense and t != self.length):
            raise ValueError("rebuild after non-sequential changes")
        d, m, s = self.d, self.m, self.s
        if not dense:
            self._index(t, True)
            n = triton.next_power_of_2(triton.cdiv(t, self.bk))
            _screen[(self.h,)](
                q,
                self.k,
                self.mu,
                self.radius,
                self.vmax,
                self.flag,
                self.idx,
                self.count,
                self.ub,
                self.lb,
                self.cert,
                t,
                self.tau,
                d**-0.5,
                1.00001 * math.exp(-self.tau),
                self.g,
                self.cap,
                m,
                n,
                self.bk,
                d,
                bos,
                self.window,
                self.grouped,
                num_warps=min(32, max(4, n * d // 2048)),
            )
            if self.grouped:
                _union[(self.hk,)](
                    self.flag,
                    self.idx,
                    self.union_count,
                    m,
                    n,
                    self.g,
                    triton.next_power_of_2(self.g),
                    num_warps=4,
                )
        if self.grouped:
            _group_decode[(self.hk, s)](
                q,
                self.k,
                self.v,
                self.idx,
                self.union_count,
                self.part,
                self.peak,
                self.mass,
                t,
                d**-0.5,
                self.cap,
                m,
                self.g,
                self.bk,
                d,
                s,
                not dense,
                t % self.bk == 0,
                num_warps=4,
                num_stages=2,
            )
        else:
            _decode[(self.h, s)](
                q,
                self.k,
                self.v,
                self.idx,
                self.count,
                self.part,
                self.peak,
                self.mass,
                t,
                d**-0.5,
                self.cap,
                m,
                self.g,
                self.bk,
                d,
                s,
                not dense,
                num_warps=4,
                num_stages=2,
            )
        _merge[(self.h,)](self.part, self.peak, self.mass, self.out, d, s, num_warps=4)
        return self.out
