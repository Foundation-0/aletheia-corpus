"""BF16 sparse NoPE decode. Q already includes exp(log_temp) / sqrt(D).

One row per head, including the learned null and all live tokens. The prefill
archive belongs to this module. Do not edit its buffers between calls. Only the
prefill builder and independent audit may synchronize with the host. The
certificate concerns pruning on the stored BF16 inputs in exact arithmetic.
"""
import math
import os
from contextlib import nullcontext
from dataclasses import dataclass

import torch
import triton
import triton.language as tl
from triton.runtime.interpreter import InterpretedFunction


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def check_hopper_compatibility(sm, version):
    """Dory 2.0 / Automodel#5448 Hopper guard: sm_90+ requires FLA_TILELANG=0 and Triton>=3.7.1."""
    if sm < 90:
        return
    if os.environ.get("FLA_TILELANG") != "0":
        raise RuntimeError(f"Hopper sm_{sm} requires FLA_TILELANG=0")
    parts = version.split(".")
    try:
        nums = tuple(int(p) for p in parts[:3])
    except ValueError as exc:
        raise RuntimeError(f"Hopper sm_{sm} requires release Triton>=3.7.1 (got {version})") from exc
    if len(nums) < 3 or nums < (3, 7, 1):
        raise RuntimeError(f"Hopper sm_{sm} requires Triton>=3.7.1 (got {version})")


def _gap(T: int, delta: float) -> int:
    """Integer G with T exp(-G) <= delta, no rounded logarithm in selection."""
    _require(math.isfinite(delta) and 0.0 <= delta <= 1.0, "expected 0 <= delta <= 1")
    if delta == 0 or T == 0:
        return 0
    a, b = float(delta).as_integer_ratio()
    n = ((T * b - 1) // a).bit_length()  # ceil(log2(T / delta))
    return (7 * n + 9) // 10  # exp(7/10) > 2 by its first four Taylor terms


@dataclass(frozen=True)
class SparseArchive:
    # Sorted runs [0,T), then the null at T, then the live prefix.
    k: torch.Tensor
    v: torch.Tensor
    offsets: torch.Tensor
    lo: torch.Tensor
    hi: torch.Tensor
    center: torch.Tensor
    radius: torch.Tensor
    witness: torch.Tensor
    T: int
    live: torch.Tensor
    ok: torch.Tensor

    @torch.no_grad()
    def append(self, key, value):
        """Append [H,D] without host sync. Overflow/invalid data poison decode."""
        _check_layout(self, key)
        _require(value.shape == key.shape and value.device == key.device
                 and value.dtype == key.dtype, "incompatible live value")
        cap = self.k.shape[1] - self.T - 1
        _require(cap > 0, "reserve tail_capacity at build time")
        idx = self.live.clamp(0, cap - 1).long() + self.T + 1
        self.ok.logical_and_(self.live < cap)
        for dest, x in ((self.k, key), (self.v, value)):
            self.ok.logical_and_((x.abs() <= 2**20).all())
            dest.index_copy_(1, idx, x[:, None, :])
        self.live.add_(1).clamp_max_(cap)


def _check_layout(a, q):
    h, n, d = a.k.shape
    c = a.lo.shape[1]
    _require(q.dtype == torch.bfloat16 and q.shape == (h, d), "expected BF16 [H,D] query/key")
    _require(h > 0 and d in (16, 32, 64, 128) and 0 <= a.T < n and 1 <= c <= 128
             and h * max(n, c) * d < 2**31, "unsupported archive shape")
    for x, shape, dtype in (
        (a.k, (h, n, d), q.dtype), (a.v, (h, n, d), q.dtype),
        (a.offsets, (h, c + 1), torch.int32), (a.radius, (h, c), torch.float32),
        (a.live, (1,), torch.int32), (a.ok, (1,), torch.bool),
        *((x, (h, c, d), q.dtype) for x in (a.lo, a.hi, a.center, a.witness)),
    ):
        _require(x.shape == shape and x.dtype == dtype and x.device == q.device
                 and x.is_contiguous(), "archive layout mismatch")


@torch.no_grad()
def build_sparse_archive(k, v, null_k, null_v, *, n_clusters=128, n_iters=6, tail_capacity=0):
    """Spherical K-means on [H,T,D], stable counting order, no padding per run."""
    h, t, d = k.shape
    _require(v.shape == k.shape and null_k.shape == null_v.shape == (h, d)
             and h > 0 and d in (16, 32, 64, 128), "invalid K/V shapes")
    _require(1 <= n_clusters <= 128 and n_iters > 0 and tail_capacity >= 0
             and h * max(t + 1 + tail_capacity, n_clusters) * d < 2**31, "invalid capacity")
    for x in (k, v, null_k, null_v):
        _require(x.dtype == torch.bfloat16 and x.device == k.device
                 and bool((x.abs() <= 2**20).all()), "require finite BF16, abs <= 2^20")
    c = min(n_clusters, max(1, t // 8))
    dev = k.device
    with torch.amp.autocast(device_type=dev.type, enabled=False):
        ids = torch.zeros((h, t), dtype=torch.long, device=dev)
        if c > 1:
            unit = torch.nn.functional.normalize(k.float(), dim=-1)
            means = unit[:, torch.linspace(0, t - 1, c, device=dev).long()]
            for _ in range(n_iters):
                ids = (unit @ means.transpose(1, 2)).argmax(-1)
                sums = torch.zeros_like(means).scatter_add_(1, ids[..., None].expand_as(k), unit)
                means = torch.where(sums.abs().amax(-1, keepdim=True) > 0,
                                    torch.nn.functional.normalize(sums, dim=-1), means)
        ix = ids[..., None].expand_as(k)
        counts = torch.zeros((h, c), device=dev, dtype=torch.int32)
        counts.scatter_add_(1, ids, torch.ones_like(ids, dtype=torch.int32))
        off = torch.nn.functional.pad(counts.cumsum(1, dtype=torch.int32), (1, 0))
        order = ids.argsort(dim=1, stable=True)[..., None].expand_as(k)

        def pack(x, null):
            buf = x.new_empty(h, t + 1 + tail_capacity, d)
            buf[:, :t] = x.gather(1, order)
            buf[:, t] = null
            return buf

        pk, pv = pack(k, null_k), pack(v, null_v)
        # Enclose the actual stored BF16 keys, independently of clustering accuracy.
        base = torch.zeros((h, c, d), device=dev, dtype=torch.float64)
        lo = base.scatter_reduce(1, ix, k.double(), "amin", include_self=False).bfloat16()
        hi = base.scatter_reduce(1, ix, k.double(), "amax", include_self=False).bfloat16()
        mu = (base.scatter_add(1, ix, k.double()) / counts[..., None].clamp_min(1)).bfloat16()
        r = (k.double() - mu.double().gather(1, ix)).square().sum(-1).sqrt()
        rho = base[:, :, 0].scatter_reduce(1, ids, r, "amax", include_self=False)
        radius = (rho + (1 + rho) * 1e-6).float().contiguous()
        witness = pk.gather(1, off[:, :-1, None].long().expand(h, c, d))
        return SparseArchive(pk, pv, off, lo, hi, mu, radius, witness, t,
                             counts.new_zeros(1), torch.ones(1, dtype=torch.bool, device=dev))


@triton.jit
def _select(Q, K, Off, Lo, Hi, Mu, R, Witness, Live, OK, Keep, Prefix,
            T: tl.constexpr, N: tl.constexpr, D: tl.constexpr, C: tl.constexpr,
            BC: tl.constexpr, GAP: tl.constexpr, PRUNE: tl.constexpr):
    # O(CD) summary reads and one null key. No scan of archived tokens.
    h = tl.program_id(0)
    i = tl.arange(0, BC)
    j = tl.arange(0, D)
    lane = i < C
    p = (h * C + i[:, None]) * D + j[None, :]
    q = tl.load(Q + h * D + j).to(tl.float32)
    off = Off + h * (C + 1) + i
    a = tl.load(off, lane, 0)
    b = tl.load(off + 1, lane, 0)
    nonempty = lane & (b > a)
    tail = tl.load(Live)
    valid = ((a >= 0) & (b >= a) & (b <= T) & ((i != 0) | (a == 0))
             & ((i != C - 1) | (b == T)))
    good = ((tl.min(valid.to(tl.int32), 0) == 1) & (tail >= 0) & (tail < N - T)
            & tl.load(OK) & (tl.min((tl.abs(q) <= 1048576.0).to(tl.int32), 0) == 1))
    keep = nonempty
    if PRUNE:
        # Unit roundoff, reduction depth, radius and cancellation allowance.
        pad: tl.constexpr = 16.0 * D * 1.1920928955078125e-7
        null = q * tl.load(K + (h * N + T) * D + j).to(tl.float32)
        lb = tl.sum(null, 0) - pad * (1.0 + tl.sum(tl.abs(null), 0))
        w = q[None, :] * tl.load(Witness + p, lane[:, None], 0).to(tl.float32)
        wl = tl.sum(w, 1) - pad * (1.0 + tl.sum(tl.abs(w), 1))
        anchor = tl.maximum(lb, tl.max(tl.where(nonempty, wl, -float("inf")), 0))
        lo = tl.load(Lo + p, lane[:, None], 0).to(tl.float32)
        hi = tl.load(Hi + p, lane[:, None], 0).to(tl.float32)
        corner = q[None, :] * tl.where(q[None, :] >= 0.0, hi, lo)
        box = tl.sum(corner, 1) + pad * (1.0 + tl.sum(tl.abs(corner), 1))
        prod = q[None, :] * tl.load(Mu + p, lane[:, None], 0).to(tl.float32)
        rad = tl.sqrt(tl.sum(q * q, 0)) * tl.load(R + h * C + i, lane, 0.0)
        ball = tl.sum(prod, 1) + rad + pad * (1.0 + tl.sum(tl.abs(prod), 1) + rad)
        ub = tl.minimum(box, ball)
        # Compare the difference with explicit subtraction slack.
        keep = nonempty & (anchor - ub <= GAP + pad * (1.0 + tl.abs(anchor) + tl.abs(ub)))
    keep = keep & good
    tl.store(Keep + h * C + i, keep, lane)
    length = tl.where(keep, b - a, 0)
    ends = tl.cumsum(length, 0)
    dest = Prefix + h * (C + 2)
    tl.store(dest, 0)
    tl.store(dest + 1 + i, ends, lane)
    tl.store(dest + C + 1, tl.where(good, tl.sum(length, 0) + 1 + tail, -1))


@triton.jit
def _gather(Q, K, V, Off, Prefix, Partial, N: tl.constexpr, D: tl.constexpr,
            C: tl.constexpr, BC: tl.constexpr, S: tl.constexpr, BLOCK: tl.constexpr):
    # Split the logical stream of retained rows evenly, even for one large run.
    h = tl.program_id(0)
    s = tl.program_id(1)
    d = tl.arange(0, D)
    q = tl.load(Q + h * D + d).to(tl.float32)
    prefix = Prefix + h * (C + 2)
    total = tl.load(prefix + C + 1)
    size = tl.cdiv(tl.maximum(total, 0), S)
    first = size * s
    stop = tl.minimum(first + size, total)
    c = tl.arange(0, BC)
    ends = tl.load(prefix + 1 + c, c < C, 0)
    run = tl.sum(((c < C) & (ends <= first)).to(tl.int32), 0)
    m = tl.full((), -float("inf"), tl.float32)
    z = tl.full((), 0.0, tl.float32)
    y = tl.full((D,), 0.0, tl.float32)
    # Prefix repeats skip dropped runs without issuing K or V loads.
    while (first < stop) & (run <= C):
        left = tl.load(prefix + run)
        right = tl.minimum(tl.load(prefix + run + 1), stop)
        offset = tl.load(Off + h * (C + 1) + run)
        for t in tl.range(first, right, BLOCK):
            r = t + tl.arange(0, BLOCK)
            ptr = (h * N + offset + (r[:, None] - left)) * D + d[None, :]
            k = tl.load(K + ptr, r[:, None] < right, 0).to(tl.float32)
            v = tl.load(V + ptr, r[:, None] < right, 0).to(tl.float32)
            a = tl.where(r < right, tl.sum(k * q[None, :], 1), -float("inf"))
            next_m = tl.maximum(m, tl.max(a, 0))
            safe_m = tl.where(next_m == -float("inf"), 0.0, next_m)
            scale = tl.exp(m - safe_m)
            w = tl.exp(a - safe_m)
            z = z * scale + tl.sum(w, 0)
            y = y * scale + tl.sum(w[:, None] * v, 0)
            m = next_m
        first = right
        run += 1
    p = Partial + (h * S + s) * (D + 2)
    tl.store(p + d, y)
    tl.store(p + D, m)
    tl.store(p + D + 1, z)


@triton.jit
def _merge(Partial, Out, D: tl.constexpr, S: tl.constexpr):
    h = tl.program_id(0)
    j = tl.arange(0, D)
    p = Partial + (h * S + tl.arange(0, S)) * (D + 2)
    m = tl.load(p + D)
    z = tl.load(p + D + 1)
    y = tl.load(p[:, None] + j[None, :])
    top = tl.max(m, 0)
    w = tl.exp(m - tl.where(top == -float("inf"), 0.0, top))
    denom = tl.sum(z * w, 0)
    result = tl.sum(y * w[:, None], 0) / tl.where(denom > 0.0, denom, 1.0)
    tl.store(Out + h * D + j, tl.where(denom > 0.0, result, float("nan")))


@triton.jit
def _padded_gather(Q, KC, VC, Mask, Keep, KB, VB, BiasB, BiasC, Partial, B,
                   C: tl.constexpr, M: tl.constexpr, D: tl.constexpr,
                   S: tl.constexpr, BLOCK: tl.constexpr, STEPS: tl.constexpr):
    # architecture_v3 packs each run as a valid prefix followed by padding.
    # B (base/tail length) is a runtime int32 scalar so growing decode tails never re-JIT!
    h, s = tl.program_id(0), tl.program_id(1)
    d = tl.arange(0, D)
    work: tl.constexpr = Partial.dtype.element_ty
    q = tl.load(Q + h * D + d).to(work)
    q_bad = tl.sum(((tl.abs(q) > 1048576.0) | (q != q)).to(tl.int32), 0) > 0
    m = tl.full((), -float("inf"), work)
    z = tl.full((), 0.0, work)
    y = tl.full((D,), 0.0, work)
    for run in tl.range(s, C + 1, S):
        base = run == C
        selected = tl.load(Keep + h * C + run, ~base, True)
        if selected:
            kc = tl.where(base, KB, KC)
            vc = tl.where(base, VB, VC)
            bias = tl.where(base, BiasB, BiasC)
            start = tl.where(base, h * B, (h * C + run) * M)
            length = tl.full((), 0, tl.int32) + B
            if not base:
                # Only probe the selected run's mask, logarithmically.
                left = tl.full((), 0, tl.int32)
                right = tl.full((), M, tl.int32)
                for _ in tl.static_range(STEPS):
                    mid = (left + right) // 2
                    present = tl.load(Mask + start + mid, mid < M, False)
                    left = tl.where(present, mid + 1, left)
                    right = tl.where(present, right, mid)
                length = left
            for t in tl.range(0, length, BLOCK):
                r = t + tl.arange(0, BLOCK)
                ptr = (start + r[:, None]) * D + d[None, :]
                k = tl.load(kc + ptr, r[:, None] < length, 0).to(work)
                v = tl.load(vc + ptr, r[:, None] < length, 0).to(work)
                b = tl.load(bias + start + r, r < length, 0).to(work)
                a = tl.where(r < length, tl.sum(k * q[None, :], 1) + b, -float("inf"))
                next_m = tl.maximum(m, tl.max(a, 0))
                safe_m = tl.where(next_m == -float("inf"), 0.0, next_m)
                scale = tl.exp(m - safe_m)
                w = tl.exp(a - safe_m)
                z = z * scale + tl.sum(w, 0)
                y = y * scale + tl.sum(w[:, None] * v, 0)
                m = next_m
    p = Partial + (h * S + s) * (D + 2)
    tl.store(p + d, y)
    tl.store(p + D, m)
    tl.store(p + D + 1, tl.where(q_bad, 0.0, z))


def _preselected(q, kc, vc, mask, keep, kb, vb, bias_b, bias_c, splits, accum_dtype):
    q = q.contiguous()
    h, c, m, d = kc.shape
    b = kb.shape[1]
    _require(d in (16, 32, 64, 128) and min(h, c, m, b) > 0
             and h * max(c * m, b, splits) * (d + 2) < 2**31, "invalid padded dimensions")
    _require(q.dtype in (torch.bfloat16, torch.float16, torch.float32, torch.float64),
             "unsupported query dtype")
    for x, shape, dtype in ((q, (h, d), q.dtype), (kc, (h, c, m, d), q.dtype),
                            (vc, kc.shape, q.dtype), (mask, (h, c, m), torch.bool),
                            (keep, (h, c), torch.bool), (kb, (h, b, d), q.dtype),
                            (vb, kb.shape, q.dtype)):
        _require(x.shape == shape and x.dtype == dtype and x.device == q.device
                 and x.is_contiguous(), "incompatible preselected decode buffers")
    allowed_bias_dtypes = (accum_dtype, q.dtype)
    for x, shape in ((bias_b, (h, b)), (bias_c, (h, c, m))):
        _require(x.shape == shape and x.dtype in allowed_bias_dtypes and x.device == q.device
                 and x.is_contiguous(), "incompatible preselected bias buffers")
    _require(bias_b.dtype == bias_c.dtype, "mismatched base/cluster bias dtypes")
    out = torch.empty_like(q)
    tmp = q.new_empty(h, splits, d + 2, dtype=accum_dtype)
    with torch.cuda.device(q.device) if q.is_cuda else nullcontext():
        _padded_gather[(h, splits)](q, kc, vc, mask, keep, kb, vb, bias_b, bias_c, tmp, b,
                                    c, m, d, splits, 32, m.bit_length(), num_warps=4,
                                    num_stages=2, enable_fp_fusion=True)
        _merge[(h,)](tmp, out, d, splits, num_warps=4, enable_fp_fusion=True)
    return out


@torch.no_grad()
def fused_sparse_gather_attn(q_scaled, archive=None, delta=1e-4, *, splits=32,
                             k_clus=None, v_clus=None, clus_mask=None, kept_cluster_mask=None,
                             k_base=None, v_base=None, base_bias=None, clus_bias=None,
                             logit_accum_dtype=None):
    """Packed archive returns BF16 [H,D] attention and bool [H,C] keep decisions.

    The architecture_v3 keyword hook accepts contiguous padded [H,C,M,D]
    clusters with left-aligned valid prefixes, preselected clusters, contiguous
    [H,B,D] base rows, and matching additive biases. It returns only attention.
    The hook caller owns selection, bias precision and certificate verification.

    No host reads, data-dependent shapes, or O(T) decode masks. Call on the
    matching CUDA device after warm-up. Invalid live/query data yields NaN.
    """
    _require(splits in (1, 2, 4, 8, 16, 32, 64), "invalid split count")
    _require(q_scaled.is_cuda or (q_scaled.device.type == "cpu" and
             isinstance(_select, InterpretedFunction)), "expected CUDA or CPU interpreter")
    if q_scaled.is_cuda:
        maj, min_cc = torch.cuda.get_device_capability(q_scaled.device)
        check_hopper_compatibility(maj * 10 + min_cc, triton.__version__)
    _require(
        logit_accum_dtype in (None, "float32", torch.float32)
        or (q_scaled.dtype == torch.float64 and logit_accum_dtype in ("float64", torch.float64)),
        "expected FP32 logits (or FP64 for FP64 queries)",
    )
    padded = (k_clus, v_clus, clus_mask, kept_cluster_mask, k_base, v_base, base_bias, clus_bias)
    if archive is None:
        _require(all(isinstance(x, torch.Tensor) for x in padded), "missing padded inputs")
        double = q_scaled.dtype == torch.float64 and logit_accum_dtype in (None, "float64", torch.float64)
        return _preselected(q_scaled, *padded, splits, torch.float64 if double else torch.float32)
    _require(all(x is None for x in padded), "mixed native and padded decode")
    a = archive
    _check_layout(a, q_scaled)
    _require(type(delta) in (int, float), "delta must be a static number")
    gap = _gap(a.T, delta)
    h, n, d = a.k.shape
    c = a.lo.shape[1]
    bc = triton.next_power_of_2(c)
    _require(h * splits * (d + 2) < 2**31, "partial tensor too large")
    q = q_scaled.contiguous()
    keep = torch.empty((h, c), dtype=torch.bool, device=q.device)
    prefix = a.offsets.new_empty(h, c + 2)
    tmp = a.radius.new_empty(h, splits, d + 2)
    out = torch.empty_like(q)
    with torch.cuda.device(q.device) if q.is_cuda else nullcontext():
        _select[(h,)](q, a.k, a.offsets, a.lo, a.hi, a.center, a.radius, a.witness,
                       a.live, a.ok, keep, prefix, a.T, n, d, c, bc, gap, delta > 0,
                       num_warps=4, enable_fp_fusion=True)
        _gather[(h, splits)](q, a.k, a.v, a.offsets, prefix, tmp, n, d, c, bc, splits,
                             32, num_warps=4, enable_fp_fusion=True, num_stages=2)
        _merge[(h,)](tmp, out, d, splits, num_warps=4, enable_fp_fusion=True)
    return out, keep


@dataclass(frozen=True)
class SparseCertificate:
    dense: torch.Tensor
    sparse: torch.Tensor
    eps_cert: torch.Tensor
    max_abs_err: torch.Tensor
    pruned_mass: torch.Tensor
    argmax_preserved: torch.Tensor
    argmax_certified: torch.Tensor


@torch.no_grad()
def verify_sparse_gather_cert_fp64(q_scaled, archive, keep, delta, *, observed=None, numeric_budget=0.0):
    """Independent offline O(TD) verifier on CPU, one certificate per head.

    Check exact-arithmetic pruning using fresh retained/dropped extrema of
    the actual rows, then compare FP64 dense and index-selected outputs.
    If given, observed must fit the supplied absolute budget relative to the
    FP64 sparse result. That extra term is checked a posteriori for this row.
    The argmax is over output coordinates within each head, before projection.
    Throws on an unsound decision, corrupted layout or violated error bound.
    """
    def demand(ok, message):
        if not bool(ok):
            raise ValueError(message)

    a = archive
    h, n, d = a.k.shape
    t = a.T
    demand(a.live.numel() == a.ok.numel() == 1 and a.live.dtype == torch.int32 and a.ok,
           "invalid tail status")
    end = t + 1 + int(a.live.item())
    demand(0 <= t < end <= n and a.v.shape == a.k.shape and h > 0 and d >= 2,
           "invalid packed dimensions")
    demand(a.k.dtype == a.v.dtype == torch.bfloat16 and q_scaled.shape == (h, d)
           and q_scaled.dtype == torch.bfloat16, "expected BF16 [H,D] input")
    demand(keep.ndim == 2 and keep.dtype == torch.bool and keep.shape[0] == h
           and a.offsets.dtype == torch.int32 and a.offsets.shape == (h, keep.shape[1] + 1),
           "invalid mask/offset shape")
    demand(math.isfinite(delta) and 0 <= delta <= 1 and math.isfinite(numeric_budget)
           and numeric_budget >= 0 and (observed is not None or numeric_budget == 0),
           "invalid error budget")
    offsets = a.offsets.cpu().long()
    sizes = offsets.diff(dim=1)
    mask = keep.cpu()
    demand((offsets[:, 0] == 0).all() and (offsets[:, -1] == t).all() and (sizes >= 0).all()
           and not (mask & (sizes == 0)).any(), "corrupt offsets/empty run selected")
    q = q_scaled.cpu().double()
    keys = a.k[:, :end].cpu().double()
    vals = a.v[:, :end].cpu().double()
    for x in (q, keys, vals):
        demand((x.abs() <= 2**20).all(), "invalid input magnitude")

    dense, sparse, amounts, bounds = [], [], [], []
    unit = torch.finfo(torch.float64).eps
    for i in range(h):
        retained = torch.cat((torch.repeat_interleave(mask[i], sizes[i]),
                              torch.ones(end - t, dtype=torch.bool, device="cpu")))
        terms = keys[i] * q[i]
        scores = terms.sum(dim=-1)
        dense_p = scores.softmax(0)
        dense.append(dense_p @ vals[i])
        sparse.append(scores[retained].softmax(0) @ vals[i][retained])
        amounts.append(dense_p[~retained].sum())
        drop = int((~retained).sum())
        if drop:
            demand(delta > 0, "pruned at zero budget")
            # Every BF16 product is representable in FP64. Enclose any
            # reduction order and compare in log space, even for exp(-1e9).
            err = (1 + terms.abs().sum(-1)) * (4 * d * unit)
            low = float((scores - err)[retained].max())
            high = float((scores + err)[~retained].max())
            slack = 32 * unit * (1 + abs(low) + abs(high) + abs(math.log(delta)))
            demand(math.log(drop) + high - low + slack <= math.log(delta),
                   "uncertified omitted probability")
            demand(float(amounts[-1]) <= delta, "observed dropped mass exceeded budget")
        mag = float(vals[i].abs().max())
        # Exact pruning theorem plus FP64 dot/softmax and reduction allowance.
        # No drops means the two independently indexed rows are identical.
        drift = 4 * d * unit * (1 + float(terms.abs().sum(-1).max()))
        tol64 = (8 * drift + 32 * end * unit) * mag
        bound = (2 * mag * delta + tol64) if drop else 0.0
        bounds.append(math.nextafter(bound, math.inf) if bound > 0 else 0.0)
    ref, selected = torch.stack(dense), torch.stack(sparse)
    eps = ref.new_tensor(bounds)
    demand(((ref - selected).abs().amax(-1) <= eps).all(), "FP64 sparse bound violated")
    result = selected
    if observed is not None:
        demand(observed.shape == ref.shape, "invalid output shape")
        result = observed.cpu().double()
        demand(((result - selected).abs().amax(-1) <= numeric_budget).all(),
               "kernel output exceeded supplied arithmetic budget")
        eps = torch.nextafter(eps + numeric_budget, torch.full_like(eps, math.inf))
    error = (ref - result).abs().amax(-1)
    demand(torch.isfinite(eps).all() and (error <= eps).all(), "certified bound violated")
    top = result.topk(2, dim=-1).values
    argmax = result.argmax(-1) == ref.argmax(-1)
    margin = top[:, 0] - top[:, 1] > 2 * eps
    demand((~margin | argmax).all(), "margin-certified argmax changed")
    return SparseCertificate(ref, selected, eps, error, torch.stack(amounts), argmax, margin)
