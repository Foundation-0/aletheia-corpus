"""WD-CSD v4: Persistent CHUNK_C=8 Balanced Queue + Shared-Load Screen + Certified INT8-K / INT4-V.

Braids WD-CSD v3 (kernels#49) with sm_86 queue/bank findings (kernels#50):
  1. Persistent CHUNK_C=8 Work-Balanced Tile Queue (grid=(NUM_CTAS,), 0 explicit host syncs on decode):
     - _wd_csd_build_tile_queue_v4_kernel computes exact exclusive prefix sums over H rows (<2 us).
     - Each persistent CTA resolves (row, local_tile) in 3 lines via branchless prefix-sum lookup
       (0 extra TileMap memory, 0 atomics!) and iterates contiguous CHUNK_C clusters.
     - Note on CUDA Graphs: live capture/replay remains untested until GPU execution, and graph
       replay bypasses Python wrapper integrity/workspace checks (callers using CUDA Graphs must
       keep ClusterIndexV4 and DecodeWorkspaceV4 immutable for the lifetime of the captured graph).
  2. Asymmetric Packed INT4-V (MODE=3: exact INT8-K + 2 values/byte uint8 INT4-V, per-cluster scale+zero):
     - Explicit certificate scope (`cert_scope`):
       * `"original_kv"`: verified against original (K_orig, V_orig) (from quantize_kv* or supplied
         k_orig/v_orig, including MODE=0 BF16-from-FP32 cast error); certifies ||o_kernel - o_dense_orig||_inf.
       * `"stored_kv_only"`: when no originals or verified quant_cert are provided, certifies ONLY
         ||o_kernel - o_dense(K_stored, V_stored)||_inf (never fabricates unverified original-KV claims!).
  3. Wave-balanced KV-shared-load BF16-Mu screen (S_SCR=12 -> 96 CTAs = 2.00 waves on 48 SMs;
     shares KV-head Mu/Radius/Box loads across the G query heads in a group, then compacts each
     query head independently — no fused GQA union).
  4. Unconditional production NaN-poisoning finiteness guard (ZERO debug-dependent tl.device_assert):
     - Input tensors enforce finite bounded domain (|x| <= 2^50, or v_scale <= 2^51/15 for MODE=3);
       derived summary stats (Mu, Radius, Box) enforce strict isfinite (and >=0 for Radius/Box)
       so valid extreme keys +-(2^50, 2^50) with radius sqrt(2)*2^50 pass cleanly.
  5. Cryptographic per-process HMAC integrity sealing on BOTH QuantCertV4 AND ClusterIndexV4
     (binds mode, cluster_size, shapes, dtypes, cert_scope, and _version of ALL tensors including
     cert tensors — blocks dataclasses.replace tampering and in-place cert/tensor mutation!),
     private cloned cert tensors inside ClusterIndexV4, and complete pairwise byte-range
     disjointness across all 13 workspace buffers AND all read-only index/cert/span/input tensors.

Zero bare asserts. CPU (TRITON_INTERPRET=1) and CUDA sm_86 compatible. PRIV=0, H4=0.
"""
from __future__ import annotations

import hashlib
import math
import os
import struct
from dataclasses import dataclass

if os.environ.setdefault("FLA_TILELANG", "0") != "0":
    raise RuntimeError("Set FLA_TILELANG=0 before importing the decode engine")

import torch
import triton
import triton.language as tl
from packaging.version import Version

if Version(triton.__version__) < Version("3.7.1"):
    raise RuntimeError("Triton >= 3.7.1 required")

_CERT_SEAL = object()
_INDEX_SEAL = object()
_INTEGRITY_SECRET = os.urandom(32)


def _mac_tuple(domain: bytes, items: tuple) -> bytes:
    """Per-process keyed BLAKE2b MAC binding structural metadata + tensor identity/versions."""
    h = hashlib.blake2b(key=_INTEGRITY_SECRET, digest_size=32)
    h.update(domain)
    h.update(repr(items).encode("utf-8"))
    return h.digest()


@triton.jit
def _wd_csd_screen_split_v4_kernel(
    Q, Mu, Radius, Box, Lengths, UB, LB, PartAnchor, PartPivot, scale,
    G: tl.constexpr, G_PAD: tl.constexpr, D: tl.constexpr, BC: tl.constexpr,
    N: tl.constexpr, C: tl.constexpr, S_SCR: tl.constexpr,
    BOXED: tl.constexpr, MASKED: tl.constexpr, AUDIT: tl.constexpr,
    TILE: tl.constexpr,
):
    kv = tl.program_id(0)
    split_s = tl.program_id(1)
    row0 = kv * G
    d = tl.arange(0, D)
    g_idx = tl.arange(0, G_PAD)
    limit = 1.125899906842624e15  # 2^50

    c_per = tl.cdiv(C, S_SCR)
    c_lo = split_s * c_per
    c_hi = tl.minimum(C, c_lo + c_per)

    anchors = tl.full((G_PAD,), -float("inf"), tl.float32)
    pivots = tl.full((G_PAD,), 0, tl.int32)
    kv_bad = tl.full((), 0, tl.int32)
    for start in range(c_lo, c_hi, TILE):
        c = start + tl.arange(0, TILE)
        in_tile = c < c_hi
        ci = kv * C + c
        offset = ci[:, None] * D + d[None, :]
        center_raw = tl.load(Mu + offset, in_tile[:, None], 0.).to(tl.float32)
        radius_raw = tl.load(Radius + ci, in_tile, 0.)
        c_ok = tl.abs(center_raw) < float("inf")
        r_ok = (radius_raw >= 0.0) & (radius_raw < float("inf"))
        kv_bad = kv_bad | ((tl.sum((in_tile[:, None] & ~c_ok).to(tl.int32))
                            + tl.sum((in_tile & ~r_ok).to(tl.int32))) > 0).to(tl.int32)
        center = tl.where(c_ok, center_raw, 0.0)
        radius = tl.where(r_ok, radius_raw, 0.0)
        if BOXED:
            box_raw = tl.load(Box + offset, in_tile[:, None], 0.).to(tl.float32)
            b_ok = (box_raw >= 0.0) & (box_raw < float("inf"))
            kv_bad = kv_bad | (tl.sum((in_tile[:, None] & ~b_ok).to(tl.int32)) > 0).to(tl.int32)
            box = tl.where(b_ok, box_raw, 0.0)

        for g in tl.static_range(G):
            row = row0 + g
            q_raw = tl.load(Q + row * D + d).to(tl.float32)
            q = tl.where(tl.abs(q_raw) <= limit, q_raw, 0.0)
            norm = tl.sqrt(tl.sum(q * q, 0) + 1.0e-34)
            length = N
            if MASKED:
                length = tl.minimum(tl.load(Lengths + row), N)
            live = in_tile & (c * BC < length)
            prod = center * q[None, :]
            mid = tl.sum(prod, 1) * scale
            half = norm * radius
            if BOXED:
                half = tl.minimum(half, tl.sum(tl.abs(q)[None, :] * box, 1))
            width = half * scale
            mag = tl.sum(tl.abs(prod), 1) * scale + width
            pad = (16.0 * D * 1.1920928955078125e-7) * (1.0 + mag)
            hi = tl.where(live, (mid + width) + pad, -float("inf"))
            lo = tl.where(live, (mid - width) - pad, -float("inf"))
            best, at = tl.max(lo, 0, return_indices=True)
            better = (g_idx == g) & (best > anchors)
            pivots = tl.where(better, start + at, pivots)
            anchors = tl.where(better, best, anchors)
            tl.store(UB + row * C + c, hi, in_tile)
            if AUDIT:
                tl.store(LB + row * C + c, lo, in_tile)

    for g_chk in tl.static_range(G):
        q_chk = tl.load(Q + (row0 + g_chk) * D + d).to(tl.float32)
        q_bad = (tl.sum((~(tl.abs(q_chk) <= limit)).to(tl.int32), 0) > 0) | (kv_bad != 0)
        anchors = tl.where((g_idx == g_chk) & q_bad, float("nan"), anchors)
    g_valid = g_idx < G
    tl.store(PartAnchor + (row0 + g_idx) * S_SCR + split_s, anchors, g_valid)
    tl.store(PartPivot + (row0 + g_idx) * S_SCR + split_s, pivots, g_valid)


@triton.jit
def _wd_csd_compact_v4_kernel(
    PartAnchor, PartPivot, UB, Lengths, Ids, Counts, Pivot, TileCounts, margin,
    BC: tl.constexpr, N: tl.constexpr, C: tl.constexpr,
    S_SCR: tl.constexpr, S_SCR_PAD: tl.constexpr,
    MAX_TILES: tl.constexpr, CHUNK_C: tl.constexpr,
    MASKED: tl.constexpr, PACK: tl.constexpr,
):
    row = tl.program_id(0)
    s_idx = tl.arange(0, S_SCR_PAD)
    s_ok = s_idx < S_SCR
    pa = tl.load(PartAnchor + row * S_SCR + s_idx, s_ok, -float("inf"))
    poisoned = tl.sum((s_ok & ((pa != pa) | (pa == float("inf")))).to(tl.int32), 0) > 0
    pa_safe = tl.where(pa == pa, pa, -float("inf"))
    anchor, best_s = tl.max(pa_safe, 0, return_indices=True)
    pivot = tl.load(PartPivot + row * S_SCR + best_s)

    length = N
    if MASKED:
        length = tl.minimum(tl.load(Lengths + row), N)
    tau = anchor - margin
    total = tl.full((), 0, tl.int32)
    if not poisoned:
        for start in range(0, C, PACK):
            c = start + tl.arange(0, PACK)
            hi = tl.load(UB + row * C + c, c < C, -float("inf"))
            keep = (c < C) & (c * BC < length) & (hi >= tau)
            flag = keep.to(tl.int32)
            rank = tl.cumsum(flag, 0)
            tl.store(Ids + row * C + total + rank - 1, c, keep)
            total += tl.sum(flag, 0)
    n_tiles = tl.where(poisoned, 1, tl.minimum(MAX_TILES, tl.maximum(1, tl.cdiv(total, CHUNK_C))))
    tl.store(Counts + row, tl.where(poisoned, -1, total))
    tl.store(Pivot + row, tl.where(poisoned, 0, pivot))
    tl.store(TileCounts + row, n_tiles)


@triton.jit
def _wd_csd_build_tile_queue_v4_kernel(
    TileCounts, TileOffsets, TotalTiles,
    ROWS: tl.constexpr, R_PAD: tl.constexpr,
):
    r = tl.arange(0, R_PAD)
    valid = r < ROWS
    tc = tl.load(TileCounts + r, valid, 0)
    incl = tl.cumsum(tc, 0)
    excl = incl - tc
    tl.store(TileOffsets + r, excl, valid)
    tot = tl.sum(tc, 0)
    tl.store(TotalTiles, tot)


@triton.jit
def _wd_csd_persistent_gather_v4_kernel(
    Q, K, V, KS, VS, VZ, Lengths, Ids, Counts, Mu, Pivot,
    TileCounts, TileOffsets, TotalTiles, Part, M, Z, scale,
    skb, skh, skn, skd, svb, svh, svn, svd,
    H: tl.constexpr, G: tl.constexpr, D: tl.constexpr, BC: tl.constexpr,
    N: tl.constexpr, C: tl.constexpr, MODE: tl.constexpr, MASKED: tl.constexpr,
    ROWS: tl.constexpr, R_PAD: tl.constexpr, MAX_TILES: tl.constexpr,
    NUM_CTAS: tl.constexpr,
):
    pid = tl.program_id(0)
    total_tiles = tl.load(TotalTiles)
    r_idx = tl.arange(0, R_PAD)
    offs = tl.load(TileOffsets + r_idx, r_idx < ROWS, 2147483647)
    d = tl.arange(0, D)
    limit = 1.125899906842624e15  # 2^50
    v4_scale_limit = 1.5012228e14  # (2 * 2^50 / 15) * (1 + 2^-16)

    for t in range(pid, total_tiles, NUM_CTAS):
        row = tl.sum((offs <= t).to(tl.int32), 0) - 1
        row_off = tl.load(TileOffsets + row)
        local_tile = t - row_off
        n_tiles = tl.load(TileCounts + row)
        count = tl.load(Counts + row)

        batch = row // H
        head = (row % H) // G
        kv = row // G
        q_raw = tl.load(Q + row * D + d).to(tl.float32)
        pivot = tl.load(Pivot + row)
        origin_raw = tl.load(Mu + (kv * C + pivot) * D + d).to(tl.float32)
        length = N
        if MASKED:
            length = tl.minimum(tl.load(Lengths + row), N)

        q_ok = tl.abs(q_raw) <= limit
        o_ok = tl.abs(origin_raw) < float("inf")
        bad = (count < 0).to(tl.int32)
        bad = bad | (tl.sum((~q_ok).to(tl.int32), 0) > 0).to(tl.int32)
        bad = bad | (tl.sum((~o_ok).to(tl.int32), 0) > 0).to(tl.int32)
        q = tl.where(q_ok, q_raw, 0.0)
        origin = tl.where(o_ok, origin_raw, 0.0)

        safe_count = tl.maximum(count, 0)
        per = tl.cdiv(safe_count, n_tiles)
        i_lo = local_tile * per
        i_hi = tl.minimum(safe_count, i_lo + per)

        m = tl.full((), -float("inf"), tl.float32)
        z = tl.full((), 0., tl.float32)
        acc = tl.full((D,), 0., tl.float32)
        for i in range(i_lo, i_hi):
            cid = tl.load(Ids + row * C + i)
            token = cid * BC + tl.arange(0, BC)
            ok = token < length
            koff = batch * skb + head * skh + token[:, None] * skn + d[None, :] * skd
            k = tl.load(K + koff, ok[:, None], 0).to(tl.float32)
            if MODE == 0:
                k_ok = tl.abs(k) <= limit
                bad = bad | (tl.sum((ok[:, None] & ~k_ok).to(tl.int32)) > 0).to(tl.int32)
                k = tl.where(k_ok, k, 0.0)
            elif MODE == 1 or MODE == 3:
                ks_c = tl.load(KS + kv * C + cid)
                ks_ok = (ks_c <= limit) & (ks_c >= 0.0)
                bad = bad | (~ks_ok).to(tl.int32)
                k = k * tl.where(ks_ok, ks_c, 0.0)
            elif MODE == 2:
                ks_t = tl.load(KS + kv * N + token, ok, 0.)
                ks_ok = (ks_t <= limit) & (ks_t >= 0.0)
                bad = bad | (tl.sum((ok & ~ks_ok).to(tl.int32), 0) > 0).to(tl.int32)
                k = k * tl.where(ks_ok, ks_t, 0.0)[:, None]
            logits = tl.sum((k - origin[None, :]) * q[None, :], 1) * scale
            score = tl.where(ok, logits, -float("inf"))
            next_m = tl.maximum(m, tl.max(score, 0))
            safe_m = tl.where(next_m == -float("inf"), 0.0, next_m)
            a = tl.exp(m - safe_m)
            p = tl.exp(score - safe_m)
            if MODE == 3:
                d_half = d >> 1
                shift = (d & 1) * 4
                voff = batch * svb + head * svh + token[:, None] * svn + d_half[None, :] * svd
                vp = tl.load(V + voff, ok[:, None], 0).to(tl.int32)
                vq = (vp >> shift[None, :]) & 15
                vs_c = tl.load(VS + kv * C + cid)
                vz_c = tl.load(VZ + kv * C + cid)
                vs_ok = (vs_c <= v4_scale_limit) & (vs_c >= 0.0)
                vz_ok = tl.abs(vz_c) <= limit
                bad = bad | (~vs_ok).to(tl.int32) | (~vz_ok).to(tl.int32)
                v = vq.to(tl.float32) * tl.where(vs_ok, vs_c, 0.0) + tl.where(vz_ok, vz_c, 0.0)
            else:
                voff = batch * svb + head * svh + token[:, None] * svn + d[None, :] * svd
                v = tl.load(V + voff, ok[:, None], 0).to(tl.float32)
                if MODE == 0:
                    v_ok = tl.abs(v) <= limit
                    bad = bad | (tl.sum((ok[:, None] & ~v_ok).to(tl.int32)) > 0).to(tl.int32)
                    v = tl.where(v_ok, v, 0.0)
                elif MODE == 1:
                    vs_c = tl.load(VS + kv * C + cid)
                    vs_ok = (vs_c <= limit) & (vs_c >= 0.0)
                    bad = bad | (~vs_ok).to(tl.int32)
                    v = v * tl.where(vs_ok, vs_c, 0.0)
                elif MODE == 2:
                    vs_t = tl.load(VS + kv * N + token, ok, 0.)
                    vs_ok = (vs_t <= limit) & (vs_t >= 0.0)
                    bad = bad | (tl.sum((ok & ~vs_ok).to(tl.int32), 0) > 0).to(tl.int32)
                    v = v * tl.where(vs_ok, vs_t, 0.0)[:, None]
            acc = acc * a + tl.sum(p[:, None] * v, 0)
            z = z * a + tl.sum(p, 0)
            m = next_m

        is_bad = bad != 0
        acc = tl.where(is_bad, float("nan"), acc)
        m = tl.where(is_bad, float("nan"), m)
        z = tl.where(is_bad, float("nan"), z)
        part = row * MAX_TILES + local_tile
        tl.store(Part + part * D + d, acc)
        tl.store(M + part, m)
        tl.store(Z + part, z)


@triton.jit
def _wd_csd_persistent_reduce_v4_kernel(
    TileCounts, Part, M, Z, Out,
    D: tl.constexpr, MAX_TILES: tl.constexpr, TILE_S: tl.constexpr,
):
    row = tl.program_id(0)
    n_tiles = tl.load(TileCounts + row)

    s_all = tl.arange(0, MAX_TILES)
    s_ok = s_all < n_tiles
    m_all = tl.load(M + row * MAX_TILES + s_all, s_ok, -float("inf"))
    z_all = tl.load(Z + row * MAX_TILES + s_all, s_ok, 0.0)
    poisoned = (
        tl.sum((s_ok & ((m_all != m_all) | (z_all != z_all) | (m_all == float("inf")) | (z_all == float("inf")))).to(tl.int32), 0)
        > 0
    )
    m_safe = tl.where(m_all == m_all, m_all, -float("inf"))
    z_safe = tl.where(z_all == z_all, z_all, 0.0)
    next_m = tl.max(m_safe, 0)
    safe_m = tl.where(next_m == -float("inf"), 0.0, next_m)
    w_all = tl.where(s_ok, tl.exp(m_safe - safe_m), 0.0)
    denom = tl.sum(w_all * z_safe, 0)

    d = tl.arange(0, D)
    acc = tl.full((D,), 0.0, tl.float32)
    for s0 in range(0, n_tiles, TILE_S):
        s = s0 + tl.arange(0, TILE_S)
        ok = s < n_tiles
        ms_raw = tl.load(M + row * MAX_TILES + s, ok, -float("inf"))
        ms = tl.where(ms_raw == ms_raw, ms_raw, -float("inf"))
        ws = tl.where(ok, tl.exp(ms - safe_m), 0.0)
        part_raw = tl.load(Part + (row * MAX_TILES + s)[:, None] * D + d[None, :], ok[:, None], 0.0)
        part_bad = tl.sum((ok[:, None] & ((part_raw != part_raw) | (tl.abs(part_raw) == float("inf")))).to(tl.int32)) > 0
        poisoned = poisoned | part_bad
        part = tl.where(part_raw == part_raw, part_raw, 0.0)
        acc += tl.sum(ws[:, None] * part, 0)
    out = acc / tl.where(denom > 0., denom, 1.)
    out = tl.where(poisoned, float("nan"), out)
    tl.store(Out + row * D + d, out)


_FLOAT = (torch.float32, torch.bfloat16, torch.float16)
_LIMIT = 2.0 ** 50
_V4_SCALE_LIMIT = (2.0 * _LIMIT / 15.0) * (1.0 + 2.0 ** -16)
_I8_SCALE_LIMIT = (_LIMIT / 127.0) * (1.0 + 2.0 ** -16)
_SCREEN_STAGES = 3
_GATHER_STAGES = 2


def _decode_warps(d: int, bc: int) -> int:
    return 8 if d * bc == 8192 else 4


def _screen_splits_v4(b_hkv: int, c: int, tile: int = 16) -> int:
    max_useful = max(1, c // (2 * tile))
    if b_hkv == 8 and max_useful >= 12:
        return 12
    target = triton.cdiv(96, max(1, b_hkv))
    return min(16, max(1, min(target, max_useful)))


def _require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def _check(x: torch.Tensor, msg: str) -> None:
    if x.device.type == "cpu":
        _require(bool(x), msg)
    else:
        torch._assert_async(x, msg)


def _bounded(x: torch.Tensor) -> None:
    _check((torch.isfinite(x) & (x.abs() <= _LIMIT)).all(), "nonfinite or oversized input")


def _layout_kv(k: torch.Tensor, v: torch.Tensor, bc: int, is_int4v: bool = False) -> None:
    _require(k.ndim in (3, 4) and v.ndim == k.ndim and k.device == v.device, "expected matching [B?,Hkv,N,D] K,V")
    _require(type(bc) is int and bc in (32, 64) and k.shape[-1] in (64, 128), "unsupported BC or D")
    _require(0 < k.shape[-2] <= 131072 and min(k.shape) > 0, "invalid KV size")
    if is_int4v:
        _require(v.dtype == torch.uint8 and v.shape[:-1] == k.shape[:-1] and v.shape[-1] == k.shape[-1] // 2,
                 "INT4-V requires uint8 [..., N, D//2]")
    else:
        _require(k.shape == v.shape and k.dtype == v.dtype, "K/V shape or dtype mismatch")
    for x in (k, v):
        _require(x.layout == torch.strided and not x.is_neg()
                 and sum(n * s for n, s in zip(x.shape, x.stride())) < 2**31
                 and x.numel() < 2**31, "unsupported strides or address range")


def _versions(*xs) -> tuple:
    out = []
    for x in xs:
        if x is not None:
            _require(not x.is_inference(),
                     "inference tensors disable PyTorch version tracking; use torch.no_grad() or clone_inference=True")
            out.append((id(x), x.data_ptr(), x._version, tuple(x.shape), str(x.dtype), str(x.device)))
    return tuple(out)


def _tensor_byte_span(t: torch.Tensor) -> tuple[int, int]:
    if t.numel() == 0:
        ptr = t.data_ptr()
        return ptr, ptr
    max_off = sum((sz - 1) * st for sz, st in zip(t.shape, t.stride()))
    lo = t.data_ptr()
    hi = lo + (max_off + 1) * t.element_size()
    return lo, hi


def _materialize_non_inference(x: torch.Tensor | None, *, clone_inference: bool) -> torch.Tensor | None:
    if x is None:
        return None
    if x.is_inference():
        _require(clone_inference,
                 "inference tensors disable PyTorch version tracking; pass torch.no_grad() tensors or clone_inference=True")
        with torch.inference_mode(False):
            return x.clone()
    return x


@dataclass(frozen=True)
class QuantCertV4:
    """MAC-sealed quantization/cast certificate bound to exact packed & cert tensor versions."""
    k_delta_l2: torch.Tensor
    k_delta_linf: torch.Tensor
    v_delta_cluster: torch.Tensor
    v_orig_inf: torch.Tensor
    v_stored_inf: torch.Tensor
    verified_against_orig: bool
    cert_scope: str = "stored_kv_only"   # "original_kv" or "stored_kv_only"
    mode: int = -1
    cluster_size: int = 0
    bound_versions: tuple = ()
    cert_versions: tuple = ()
    _seal: object = None
    _mac: bytes = b""


def _seal_cert(
    k_delta_l2: torch.Tensor, k_delta_linf: torch.Tensor,
    v_delta_cluster: torch.Tensor, v_orig_inf: torch.Tensor, v_stored_inf: torch.Tensor,
    *, verified_against_orig: bool, cert_scope: str, mode: int, cluster_size: int,
    bound_versions: tuple,
) -> QuantCertV4:
    c_ver = _versions(k_delta_l2, k_delta_linf, v_delta_cluster, v_orig_inf, v_stored_inf)
    mac = _mac_tuple(b"cert_v4", (verified_against_orig, cert_scope, mode, cluster_size, bound_versions, c_ver))
    return QuantCertV4(
        k_delta_l2=k_delta_l2,
        k_delta_linf=k_delta_linf,
        v_delta_cluster=v_delta_cluster,
        v_orig_inf=v_orig_inf,
        v_stored_inf=v_stored_inf,
        verified_against_orig=verified_against_orig,
        cert_scope=cert_scope,
        mode=mode,
        cluster_size=cluster_size,
        bound_versions=bound_versions,
        cert_versions=c_ver,
        _seal=_CERT_SEAL,
        _mac=mac,
    )


def _verify_cert_integrity(cert: QuantCertV4, *, expected_mode: int | None = None,
                           expected_bc: int | None = None,
                           expected_bound_versions: tuple | None = None) -> None:
    _require(isinstance(cert, QuantCertV4) and cert._seal is _CERT_SEAL,
             "unverified quant_cert provenance (missing seal)")
    _require(cert.cert_scope in ("original_kv", "stored_kv_only"), "invalid cert_scope")
    if expected_mode is not None:
        _require(cert.mode == expected_mode, f"quant_cert mode mismatch: {cert.mode} != {expected_mode}")
    if expected_bc is not None:
        _require(cert.cluster_size == expected_bc, f"quant_cert cluster_size mismatch: {cert.cluster_size} != {expected_bc}")
    if expected_bound_versions is not None:
        _require(cert.bound_versions == expected_bound_versions,
                 "quant_cert provenance mismatch: certificate does not match these exact unmodified tensors")
    live_c_ver = _versions(
        cert.k_delta_l2, cert.k_delta_linf, cert.v_delta_cluster, cert.v_orig_inf, cert.v_stored_inf
    )
    _require(live_c_ver == cert.cert_versions,
             "quant_cert tampered: certificate tensors were mutated after sealing")
    exp_mac = _mac_tuple(
        b"cert_v4",
        (cert.verified_against_orig, cert.cert_scope, cert.mode, cert.cluster_size, cert.bound_versions, live_c_ver),
    )
    _require(cert._mac == exp_mac, "quant_cert integrity MAC verification failed")


def _clone_and_seal_cert(cert: QuantCertV4, *, bound_versions: tuple) -> QuantCertV4:
    """Clone all 5 cert tensors into private unaliased non-inference storage owned by ClusterIndexV4."""
    with torch.inference_mode(False):
        return _seal_cert(
            cert.k_delta_l2.clone(),
            cert.k_delta_linf.clone(),
            cert.v_delta_cluster.clone(),
            cert.v_orig_inf.clone(),
            cert.v_stored_inf.clone(),
            verified_against_orig=cert.verified_against_orig,
            cert_scope=cert.cert_scope,
            mode=cert.mode,
            cluster_size=cert.cluster_size,
            bound_versions=bound_versions,
        )


@dataclass
class DecodeWorkspaceV4:
    """Reusable per-shape scratch buffers (2.0 MB partial tensor at H=32, MAX_TILES=128, D=128)."""
    b: int
    h: int
    c: int
    d: int
    s_scr: int
    max_tiles: int
    ids: torch.Tensor
    count: torch.Tensor
    pivot: torch.Tensor
    ub: torch.Tensor
    part_anchor: torch.Tensor
    part_pivot: torch.Tensor
    tile_counts: torch.Tensor
    tile_offsets: torch.Tensor
    total_tiles: torch.Tensor
    out: torch.Tensor
    part: torch.Tensor
    m: torch.Tensor
    z: torch.Tensor


@dataclass(frozen=True)
class ClusterIndexV4:
    k: torch.Tensor
    v: torch.Tensor
    mu: torch.Tensor
    radius: torch.Tensor
    box: torch.Tensor | None
    k_scale: torch.Tensor | None
    v_scale: torch.Tensor | None
    v_zero: torch.Tensor | None
    k_span_inf: torch.Tensor
    k_span_l2: torch.Tensor
    quant_cert: QuantCertV4
    key_bias: torch.Tensor | None
    cluster_size: int
    mode: int
    versions: tuple
    _seal: object = None
    _mac: bytes = b""


def _compute_index_mac(
    mode: int, cluster_size: int, cert_scope: str,
    has_box: bool, has_ks: bool, has_vs: bool, has_vz: bool,
    versions: tuple, cert_mac: bytes,
) -> bytes:
    return _mac_tuple(
        b"index_v4",
        (mode, cluster_size, cert_scope, has_box, has_ks, has_vs, has_vz, versions, cert_mac),
    )


def _validate_index(index: ClusterIndexV4) -> None:
    """Fail-closed full structural, MAC, version, and mode/dtype/shape validation of ClusterIndexV4."""
    _require(isinstance(index, ClusterIndexV4) and index._seal is _INDEX_SEAL,
             "invalid or unsealed ClusterIndexV4")
    cert = index.quant_cert
    _verify_cert_integrity(cert, expected_mode=index.mode, expected_bc=index.cluster_size)

    k, v = index.k, index.v
    bc = index.cluster_size
    _require(type(index.mode) is int and index.mode in (0, 1, 2, 3), f"invalid index.mode={index.mode}")
    if index.mode == 3:
        _layout_kv(k, v, bc, is_int4v=True)
        _require(k.dtype == torch.int8 and index.k_scale is not None
                 and index.v_scale is not None and index.v_zero is not None,
                 "MODE=3 structural invariant violated")
    elif index.mode in (1, 2):
        _layout_kv(k, v, bc, is_int4v=False)
        _require(k.dtype == torch.int8 and v.dtype == torch.int8
                 and index.k_scale is not None and index.v_scale is not None and index.v_zero is None,
                 "MODE=1/2 structural invariant violated")
    else:
        _layout_kv(k, v, bc, is_int4v=False)
        _require(k.dtype in _FLOAT and index.k_scale is None
                 and index.v_scale is None and index.v_zero is None,
                 "MODE=0 structural invariant violated")

    live_ver = _versions(
        k, v, index.mu, index.radius, index.box, index.k_scale, index.v_scale, index.v_zero,
        index.k_span_inf, index.k_span_l2,
        cert.k_delta_l2, cert.k_delta_linf, cert.v_delta_cluster, cert.v_orig_inf, cert.v_stored_inf,
    )
    _require(live_ver == index.versions, "stale or tampered index, rebuild")
    exp_mac = _compute_index_mac(
        index.mode, index.cluster_size, cert.cert_scope,
        index.box is not None, index.k_scale is not None,
        index.v_scale is not None, index.v_zero is not None,
        live_ver, cert._mac,
    )
    _require(index._mac == exp_mac, "ClusterIndexV4 integrity MAC mismatch (tampered field)")


@dataclass(frozen=True)
class SelectionV4:
    active_ids: torch.Tensor
    active_count: torch.Tensor
    ub: torch.Tensor
    lb: torch.Tensor
    total_tiles: torch.Tensor


def _blocks(x: torch.Tensor, size: int):
    n, d = x.shape[-2:]
    step = max(1, (4 * 1024**2) // (math.prod(x.shape[:-2]) * size * d))
    for lo in range(0, n, size * step):
        hi = min(lo + size * step, n)
        yield lo, hi, slice(lo // size, triton.cdiv(hi, size))


def _group(x: torch.Tensor, size: int) -> torch.Tensor:
    extra = -x.shape[-2] % size
    if extra:
        x = torch.nn.functional.pad(x, (0, 0, 0, extra))
    return x.unflatten(-2, (-1, size))


def _outward_f32(x: torch.Tensor) -> torch.Tensor:
    y = x * (1. + 2.**-40)
    f = y.float()
    return torch.where(f.double() < y, torch.nextafter(f, torch.full_like(f, math.inf)), f)


def _outward_bf16(x: torch.Tensor) -> torch.Tensor:
    y = x * (1. + 2.**-40)
    b = y.float().bfloat16()
    inf_b = torch.full_like(b, math.inf)
    b = torch.where(b.double() < y, torch.nextafter(b, inf_b), b)
    b = torch.where(b.double() < y, torch.nextafter(b, inf_b), b)
    return b


def _compute_exact_quant_cert_from_orig(
    k_orig: torch.Tensor, v_orig: torch.Tensor,
    k_stored: torch.Tensor, v_stored: torch.Tensor,
    k_scale: torch.Tensor | None, v_scale: torch.Tensor | None, v_zero: torch.Tensor | None,
    *, cluster_size: int, mode: int,
) -> QuantCertV4:
    """Compute exact FP64 worst-case FP32 round-trip errors vs (k_orig, v_orig) in bounded chunks (0 syncs)."""
    n, d = k_orig.shape[-2:]
    c = triton.cdiv(n, cluster_size)
    prefix = k_orig.shape[:-2]
    dev = k_orig.device
    with torch.inference_mode(False):
        k_dl2 = torch.zeros((*prefix, c), dtype=torch.float32, device=dev)
        k_dinf = torch.zeros((*prefix, c), dtype=torch.float32, device=dev)
        v_dcl = torch.zeros((*prefix, c), dtype=torch.float32, device=dev)
        v_oinf = torch.zeros(prefix, dtype=torch.float32, device=dev)
        v_sinf = torch.zeros(prefix, dtype=torch.float32, device=dev)
        for lo, hi, sl in _blocks(k_orig, cluster_size):
            cnt = hi - lo
            ko = k_orig[..., lo:hi, :].double()
            vo = v_orig[..., lo:hi, :].double()
            v_oinf = torch.maximum(v_oinf, _outward_f32(vo.abs().amax((-2, -1))))

            ks_raw = k_stored[..., lo:hi, :].float()
            if mode in (1, 3):
                cid_local = torch.arange(cnt, device=dev) // cluster_size
                k_deq = torch.mul(ks_raw, k_scale[..., sl][..., cid_local, None])
            elif mode == 2:
                k_deq = torch.mul(ks_raw, k_scale[..., lo:hi, None])
            else:
                k_deq = ks_raw
            k_diff = _group(k_deq.double() - ko, cluster_size)
            if cnt % cluster_size:
                k_diff[..., -1, cnt % cluster_size:, :] = 0.0
            k_dl2[..., sl] = _outward_f32(k_diff.square().sum(-1).amax(-1).sqrt())
            k_dinf[..., sl] = _outward_f32(k_diff.abs().amax((-2, -1)))

            if mode == 3:
                vp_blk = v_stored[..., lo:hi, :]
                cid_local = torch.arange(cnt, device=dev) // cluster_size
                vs_blk = v_scale[..., sl][..., cid_local, None]
                vz_blk = v_zero[..., sl][..., cid_local, None]
                q_u = torch.empty((*prefix, cnt, d), dtype=torch.float32, device=dev)
                q_u[..., 0::2] = (vp_blk & 0xF).to(torch.float32)
                q_u[..., 1::2] = ((vp_blk >> 4) & 0xF).to(torch.float32)
                v_deq = torch.add(torch.mul(q_u, vs_blk), vz_blk)
            elif mode == 1:
                cid_local = torch.arange(cnt, device=dev) // cluster_size
                v_deq = torch.mul(v_stored[..., lo:hi, :].float(), v_scale[..., sl][..., cid_local, None])
            elif mode == 2:
                v_deq = torch.mul(v_stored[..., lo:hi, :].float(), v_scale[..., lo:hi, None])
            else:
                v_deq = v_stored[..., lo:hi, :].float()
            v_sinf = torch.maximum(v_sinf, _outward_f32(v_deq.double().abs().amax((-2, -1))))
            v_diff = _group(v_deq.double() - vo, cluster_size)
            if cnt % cluster_size:
                v_diff[..., -1, cnt % cluster_size:, :] = 0.0
            v_dcl[..., sl] = _outward_f32(v_diff.abs().amax((-2, -1)))
    return _seal_cert(
        k_dl2, k_dinf, v_dcl, v_oinf, v_sinf,
        verified_against_orig=True,
        cert_scope="original_kv",
        mode=mode,
        cluster_size=cluster_size,
        bound_versions=_versions(k_stored, v_stored, k_scale, v_scale, v_zero),
    )


@torch.no_grad()
def quantize_kv(k, v, *, cluster_size=32, per_token=False):
    """Symmetric INT8 for both K and V (MODE=1 cluster or MODE=2 token).

    Returns (k_i8, v_i8, k_scale, v_scale, quant_cert) with MAC provenance seal & 0 host syncs.
    """
    _layout_kv(k, v, cluster_size, is_int4v=False)
    _require(k.dtype in _FLOAT, "expected floating KV")
    size = 1 if per_token else cluster_size

    def quantize(x):
        with torch.inference_mode(False):
            scales = torch.empty((*x.shape[:-2], triton.cdiv(x.size(-2), size)),
                                 dtype=torch.float32, device=x.device)
            dst = torch.empty(x.shape, dtype=torch.int8, device=x.device)
            for lo, hi, sl in _blocks(x, size):
                a = _group(x[..., lo:hi, :].float(), size)
                _bounded(a)
                peak = a.abs().amax((-2, -1))
                s = (peak / 127.).clamp_min(2.0**-120)
                scales[..., sl] = s
                codes = (a / s[..., None, None]).round().clamp_(-127, 127)
                dst[..., lo:hi, :] = codes.flatten(-3, -2)[..., :hi - lo, :]
        return dst, scales

    ki, ks = quantize(k)
    vi, vs = quantize(v)
    mode = 2 if per_token else 1
    cert = _compute_exact_quant_cert_from_orig(k, v, ki, vi, ks, vs, None, cluster_size=cluster_size, mode=mode)
    return ki, vi, ks, vs, cert


@torch.no_grad()
def quantize_kv_int8k_int4v(k, v, *, cluster_size=32):
    """Symmetric INT8-K + Asymmetric Packed INT4-V (uint8, 2 values/byte, q in [0..15], MODE=3).

    Returns (k_i8, v_packed_u8, k_scale, v_scale, v_zero, quant_cert) with MAC seal & 0 host syncs.
    """
    _layout_kv(k, v, cluster_size, is_int4v=False)
    _require(k.dtype in _FLOAT, "expected floating KV")
    c = triton.cdiv(k.size(-2), cluster_size)
    prefix = k.shape[:-2]
    n, d = k.shape[-2:]

    with torch.inference_mode(False):
        ks = torch.empty((*prefix, c), dtype=torch.float32, device=k.device)
        ki = torch.empty(k.shape, dtype=torch.int8, device=k.device)
        vs = torch.empty((*prefix, c), dtype=torch.float32, device=v.device)
        vz = torch.empty((*prefix, c), dtype=torch.float32, device=v.device)
        vp = torch.empty((*prefix, n, d // 2), dtype=torch.uint8, device=v.device)

        for lo, hi, sl in _blocks(k, cluster_size):
            a = _group(k[..., lo:hi, :].float(), cluster_size)
            _bounded(a)
            peak = a.abs().amax((-2, -1))
            s = (peak / 127.).clamp_min(2.0**-120)
            ks[..., sl] = s
            codes = (a / s[..., None, None]).round().clamp_(-127, 127)
            ki[..., lo:hi, :] = codes.flatten(-3, -2)[..., :hi - lo, :]

        for lo, hi, sl in _blocks(v, cluster_size):
            chunk = v[..., lo:hi, :].float()
            _bounded(chunk)
            extra = -(hi - lo) % cluster_size
            if extra:
                pad_tail = chunk[..., -1:, :].expand(*prefix, extra, d)
                padded = torch.cat((chunk, pad_tail), dim=-2)
            else:
                padded = chunk
            g_v = padded.unflatten(-2, (-1, cluster_size))
            v_min = g_v.amin((-2, -1))
            v_max = g_v.amax((-2, -1))
            rng = (v_max.double() - v_min.double()).clamp_min(0.0)
            s = (rng / 15.0).clamp_min(2.0**-120).float()
            vz[..., sl] = v_min
            vs[..., sl] = s
            q4 = ((g_v.double() - v_min.double()[..., None, None]) / s.double()[..., None, None]).round().clamp_(0, 15).to(torch.uint8)
            q4_flat = q4.flatten(-3, -2)[..., :hi - lo, :]
            vp[..., lo:hi, :] = (q4_flat[..., 0::2] | (q4_flat[..., 1::2] << 4)).contiguous()

    cert = _compute_exact_quant_cert_from_orig(k, v, ki, vp, ks, vs, vz, cluster_size=cluster_size, mode=3)
    return ki, vp, ks, vs, vz, cert


@torch.no_grad()
def dequantize_int4v(v_packed: torch.Tensor, v_scale: torch.Tensor, v_zero: torch.Tensor, cluster_size: int) -> torch.Tensor:
    """Exact FP32 unpack/dequantize matching _wd_csd_persistent_gather_v4_kernel MODE=3 (NO FMA)."""
    n = v_packed.shape[-2]
    d = v_packed.shape[-1] * 2
    lo = (v_packed & 0xF).to(torch.float32)
    hi = ((v_packed >> 4) & 0xF).to(torch.float32)
    q = torch.empty((*v_packed.shape[:-1], d), dtype=torch.float32, device=v_packed.device)
    q[..., 0::2] = lo
    q[..., 1::2] = hi
    cid = torch.arange(n, device=v_packed.device) // cluster_size
    return torch.add(torch.mul(q, v_scale[..., cid, None]), v_zero[..., cid, None])


@torch.no_grad()
def build_index(k, v, *, cluster_size=32, use_box=False, k_scale=None,
                v_scale=None, v_zero=None, quant_cert: QuantCertV4 | None = None,
                k_orig: torch.Tensor | None = None, v_orig: torch.Tensor | None = None,
                v_delta_max: float | None = None, key_bias=None,
                clone_inference: bool = False) -> ClusterIndexV4:
    bc = cluster_size
    is_int4v = (v.dtype == torch.uint8)
    _layout_kv(k, v, bc, is_int4v=is_int4v)

    k = _materialize_non_inference(k, clone_inference=clone_inference)
    v = _materialize_non_inference(v, clone_inference=clone_inference)
    k_scale = _materialize_non_inference(k_scale, clone_inference=clone_inference)
    v_scale = _materialize_non_inference(v_scale, clone_inference=clone_inference)
    v_zero = _materialize_non_inference(v_zero, clone_inference=clone_inference)
    key_bias = _materialize_non_inference(key_bias, clone_inference=clone_inference)

    n, d = k.shape[-2:]
    c = triton.cdiv(n, bc)
    prefix = k.shape[:-2]
    if key_bias is not None:
        _require(key_bias.shape == (k.size(-3), d) and key_bias.dtype == torch.float32
                 and key_bias.device == k.device, "bias must be FP32 [Hkv,D]")
        _bounded(key_bias)

    raw_bound_versions = _versions(k, v, k_scale, v_scale, v_zero)

    if is_int4v:
        _require(k.dtype == torch.int8 and k_scale is not None and v_scale is not None and v_zero is not None,
                 "MODE=3 INT8-K/INT4-V requires int8 K + k_scale + v_scale + v_zero")
        _require(k_scale.shape == (*prefix, c) and v_scale.shape == (*prefix, c) and v_zero.shape == (*prefix, c),
                 "MODE=3 scales/zeros must be per-cluster [..., C]")
        _require(k_scale.device == k.device and k_scale.dtype == torch.float32, "invalid k_scale dtype/device")
        _require(v_scale.device == k.device and v_scale.dtype == torch.float32, "invalid v_scale dtype/device")
        _require(v_zero.device == k.device and v_zero.dtype == torch.float32, "invalid v_zero dtype/device")
        _check(((k_scale >= 2.**-120) & (k_scale <= _I8_SCALE_LIMIT)).all(), "bad INT8 k_scale")
        _check(((v_scale >= 2.**-120) & (v_scale <= _V4_SCALE_LIMIT)).all(), "bad INT4 v_scale")
        _bounded(v_zero)
        mode = 3
        with torch.inference_mode(False):
            k_scale = k_scale.resolve_neg().contiguous()
            v_scale = v_scale.resolve_neg().contiguous()
            v_zero = v_zero.resolve_neg().contiguous()
    elif k.dtype == torch.int8:
        _require(k_scale is not None and v_scale is not None and k_scale.shape == v_scale.shape
                 and k_scale.shape in ((*prefix, c), (*prefix, n)), "missing/invalid INT8 scales")
        for s in (k_scale, v_scale):
            _require(s.device == k.device and s.dtype == torch.float32, "invalid scale dtype/device")
            _check(((s >= 2.**-120) & (s <= _I8_SCALE_LIMIT)).all(), "bad INT8 scale")
        mode = 1 if k_scale.size(-1) == c else 2
        with torch.inference_mode(False):
            k_scale = k_scale.resolve_neg().contiguous()
            v_scale = v_scale.resolve_neg().contiguous()
        v_zero = None
    else:
        _require(k.dtype in _FLOAT and k_scale is None and v_scale is None and v_zero is None, "invalid KV format")
        mode = 0

    with torch.inference_mode(False):
        mu = torch.empty((*prefix, c, d), dtype=torch.bfloat16, device=k.device)
        box = torch.empty_like(mu) if use_box else None
        radius = torch.empty((*prefix, c), dtype=torch.float32, device=k.device)
        k_stored_inf = torch.zeros(prefix, dtype=torch.float64, device=k.device)
        k_stored_l2 = torch.zeros(prefix, dtype=torch.float64, device=k.device)
        v_stored_inf = torch.zeros(prefix, dtype=torch.float64, device=k.device)

        for lo, hi, sl in _blocks(k, bc):
            cnt = hi - lo
            x = k[..., lo:hi, :].float()
            if mode == 2:
                x = torch.mul(x, k_scale[..., lo:hi, None])
            elif mode == 0:
                _bounded(x)
                _bounded(v[..., lo:hi, :])
            block = _group(x, bc)
            if mode in (1, 3):
                block = torch.mul(block, k_scale[..., sl, None, None])
            block64 = block.double()
            if cnt % bc:
                block64[..., -1, cnt % bc:, :] = 0.0
            k_stored_inf = torch.maximum(k_stored_inf, block64.abs().amax((-3, -2, -1)))
            k_stored_l2 = torch.maximum(k_stored_l2, block64.square().sum(-1).amax((-2, -1)).sqrt())

            if mode == 0:
                v_stored_inf = torch.maximum(v_stored_inf, v[..., lo:hi, :].double().abs().amax((-2, -1)))
            elif mode == 1:
                cid_local = torch.arange(cnt, device=k.device) // bc
                v_blk = torch.mul(v[..., lo:hi, :].float(), v_scale[..., sl][..., cid_local, None])
                v_stored_inf = torch.maximum(v_stored_inf, v_blk.double().abs().amax((-2, -1)))
            elif mode == 2:
                v_blk = torch.mul(v[..., lo:hi, :].float(), v_scale[..., lo:hi, None])
                v_stored_inf = torch.maximum(v_stored_inf, v_blk.double().abs().amax((-2, -1)))
            else:
                vp_blk = v[..., lo:hi, :]
                cid_local = torch.arange(cnt, device=k.device) // bc
                vs_blk = v_scale[..., sl][..., cid_local, None]
                vz_blk = v_zero[..., sl][..., cid_local, None]
                q_u = torch.empty((*prefix, cnt, d), dtype=torch.float32, device=k.device)
                q_u[..., 0::2] = (vp_blk & 0xF).to(torch.float32)
                q_u[..., 1::2] = ((vp_blk >> 4) & 0xF).to(torch.float32)
                v_blk = torch.add(torch.mul(q_u, vs_blk), vz_blk)
                v_stored_inf = torch.maximum(v_stored_inf, v_blk.double().abs().amax((-2, -1)))

            center = block64.sum(-2)
            if cnt % bc:
                center[..., -1, :] /= cnt % bc
                center[..., :-1, :] /= bc
            else:
                center /= bc
            stored = center.float().bfloat16()
            mu[..., sl, :] = stored
            block64.sub_(stored.double().unsqueeze(-2))
            if cnt % bc:
                block64[..., -1, cnt % bc:, :] = 0.0
            radius[..., sl] = _outward_f32(block64.square().sum(-1).amax(-1).sqrt())
            if use_box:
                box[..., sl, :] = _outward_bf16(block64.abs().amax(-2))

        mu64 = mu.double()
        k_span_inf = _outward_f32(k_stored_inf + mu64.abs().amax((-2, -1)))
        k_span_l2 = _outward_f32(k_stored_l2 + mu64.square().sum(-1).amax(-1).sqrt())
        v_stored_inf_f32 = _outward_f32(v_stored_inf)
        post_bound_versions = _versions(k, v, k_scale, v_scale, v_zero)

        if v_delta_max is not None:
            _require(isinstance(v_delta_max, (int, float)) and not isinstance(v_delta_max, bool)
                     and math.isfinite(float(v_delta_max)) and float(v_delta_max) >= 0.0,
                     "v_delta_max must be finite and non-negative")

        # Unified Provenance Resolution across ALL modes (including MODE=0 BF16-from-FP32!):
        # Priority 1: Originals (k_orig, v_orig) supplied -> ALWAYS recompute exact error vs originals!
        if k_orig is not None or v_orig is not None:
            _require(k_orig is not None and v_orig is not None, "pass both k_orig and v_orig together")
            _layout_kv(k_orig, v_orig, bc, is_int4v=False)
            _require(k_orig.shape == k.shape and k_orig.device == k.device and k_orig.dtype in _FLOAT,
                     "invalid k_orig/v_orig")
            _bounded(k_orig)
            _bounded(v_orig)
            recomp_cert = _compute_exact_quant_cert_from_orig(
                k_orig, v_orig, k, v, k_scale, v_scale, v_zero, cluster_size=bc, mode=mode
            )
            if quant_cert is not None:
                _verify_cert_integrity(quant_cert, expected_mode=mode, expected_bc=bc)
                _check((quant_cert.k_delta_l2 >= recomp_cert.k_delta_l2).all()
                       & (quant_cert.k_delta_linf >= recomp_cert.k_delta_linf).all()
                       & (quant_cert.v_delta_cluster >= recomp_cert.v_delta_cluster).all()
                       & (quant_cert.v_orig_inf >= recomp_cert.v_orig_inf).all()
                       & (quant_cert.v_stored_inf >= recomp_cert.v_stored_inf).all(),
                       "supplied quant_cert under-bounds exact recomputed error against (k_orig, v_orig)")
            if v_delta_max is not None:
                _check((recomp_cert.v_delta_cluster <= float(v_delta_max)).all(),
                       "caller v_delta_max below exact FP32 round-trip error against v_orig")
            resolved_cert = _clone_and_seal_cert(recomp_cert, bound_versions=post_bound_versions)
        elif quant_cert is not None:
            # Priority 2: Verified MAC-sealed quant_cert produced by quantize_kv* for THESE exact unmodified tensors!
            _verify_cert_integrity(
                quant_cert,
                expected_mode=mode,
                expected_bc=bc,
                expected_bound_versions=raw_bound_versions,
            )
            for t_name, t_val, exp_sh in (
                ("k_delta_l2", quant_cert.k_delta_l2, (*prefix, c)),
                ("k_delta_linf", quant_cert.k_delta_linf, (*prefix, c)),
                ("v_delta_cluster", quant_cert.v_delta_cluster, (*prefix, c)),
                ("v_orig_inf", quant_cert.v_orig_inf, prefix),
                ("v_stored_inf", quant_cert.v_stored_inf, prefix),
            ):
                _require(isinstance(t_val, torch.Tensor) and t_val.device == k.device
                         and t_val.dtype == torch.float32 and t_val.shape == exp_sh,
                         f"invalid quant_cert.{t_name}")
                _check((torch.isfinite(t_val) & (t_val >= 0.0)).all(), f"nonfinite/negative quant_cert.{t_name}")
            if v_delta_max is not None:
                _check((quant_cert.v_delta_cluster <= float(v_delta_max)).all(),
                       "caller v_delta_max below exact quant_cert.v_delta_cluster")
            # Clone into private unaliased storage so caller mutation after build_index cannot touch index.quant_cert!
            resolved_cert = _clone_and_seal_cert(quant_cert, bound_versions=post_bound_versions)
        else:
            # Priority 3: No originals & no verified quant_cert -> explicitly tag scope as "stored_kv_only"!
            # NEVER fabricate an unverified original-data error bound from raw quantized codes!
            _require(v_delta_max is None,
                     "cannot verify v_delta_max without originals (k_orig, v_orig) or sealed quant_cert")
            zeros_c = torch.zeros((*prefix, c), dtype=torch.float32, device=k.device)
            resolved_cert = _seal_cert(
                zeros_c, zeros_c.clone(), zeros_c.clone(),
                v_stored_inf_f32.clone(), v_stored_inf_f32,
                verified_against_orig=False,
                cert_scope="stored_kv_only",
                mode=mode,
                cluster_size=bc,
                bound_versions=post_bound_versions,
            )

    ver = _versions(
        k, v, mu, radius, box, k_scale, v_scale, v_zero,
        k_span_inf, k_span_l2,
        resolved_cert.k_delta_l2, resolved_cert.k_delta_linf,
        resolved_cert.v_delta_cluster, resolved_cert.v_orig_inf, resolved_cert.v_stored_inf,
    )
    idx_mac = _compute_index_mac(
        mode, bc, resolved_cert.cert_scope,
        box is not None, k_scale is not None, v_scale is not None, v_zero is not None,
        ver, resolved_cert._mac,
    )
    return ClusterIndexV4(
        k, v, mu, radius, box, k_scale, v_scale, v_zero,
        k_span_inf, k_span_l2, resolved_cert, key_bias, bc, mode, ver,
        _seal=_INDEX_SEAL, _mac=idx_mac,
    )


@torch.no_grad()
def certify_output_bound(
    q: torch.Tensor,
    index: ClusterIndexV4,
    *,
    scale: float,
    margin: float,
    max_tiles: int = 128,
    chunk_c: int = 8,
    pruned_mass: torch.Tensor | None = None,
    lengths: torch.Tensor | None = None,
    target: str = "auto",
) -> dict[str, object]:
    """Compute exact per-head [B, Hq] FP64 end-to-end certificate.

    target:
      - "original_kv": requires index.quant_cert.cert_scope == "original_kv" (fails closed otherwise!).
      - "stored_kv_only": certifies error strictly against stored dequantized (K_stored, V_stored).
      - "auto": uses index.quant_cert.cert_scope and returns it explicitly in result["cert_scope"].

    Validates index MAC/versions, Q shape/device/dtype, scale/margin/lengths/pruned_mass domain
    (rejecting non-finite or out-of-range pruned_mass instead of clamping), and returns NaN on
    any poisoned/non-finite/oversized Q row (including empty rows with length==0!).
    Zero CUDA scalar tensor allocations (c_tile_max is int, eta_sub_out is float).
    """
    _validate_index(index)
    _require(target in ("auto", "original_kv", "stored_kv_only"), "invalid target scope")
    cert = index.quant_cert
    if target == "original_kv":
        _require(cert.cert_scope == "original_kv",
                 "index only certifies stored_kv_only; provide (k_orig, v_orig) or sealed quant_cert for original_kv")
        effective_scope = "original_kv"
    elif target == "stored_kv_only":
        effective_scope = "stored_kv_only"
    else:
        effective_scope = cert.cert_scope

    _require(type(max_tiles) is int and max_tiles in (16, 32, 64, 128), "bad max_tiles")
    _require(type(chunk_c) is int and chunk_c in (4, 8, 16, 32), "bad chunk_c")
    _require(isinstance(q, torch.Tensor) and q.ndim == 3 and q.device == index.k.device and q.dtype in _FLOAT,
             "invalid Q")
    k = index.k.unsqueeze(0) if index.k.ndim == 3 else index.k
    b, h, d = q.shape
    bk, hk, n, dk = k.shape
    c = index.radius.size(-1)
    _require(b == bk and d == dk and h > 0 and h % hk == 0 and b * h <= 128, "Q/index shape or GQA mismatch")
    _require(type(scale) in (float, int) and not isinstance(scale, bool)
             and math.isfinite(float(scale)) and 2.**-20 <= float(scale) <= 4096, "bad scale")
    _require(type(margin) in (float, int) and not isinstance(margin, bool)
             and (0. <= float(margin) <= 1.e30 or float(margin) == math.inf), "bad margin")

    if lengths is not None:
        _require(isinstance(lengths, torch.Tensor) and lengths.shape == (b, h)
                 and lengths.dtype == torch.int32 and lengths.device == q.device, "invalid lengths")
        _check(((lengths >= 0) & (lengths <= n)).all(), "length outside [0,N]")
        len64 = lengths.double()
    else:
        len64 = torch.full((b, h), float(n), dtype=torch.float64, device=q.device)

    if pruned_mass is not None:
        _require(isinstance(pruned_mass, torch.Tensor) and pruned_mass.shape == (b, h)
                 and pruned_mass.device == q.device and pruned_mass.dtype in (torch.float32, torch.float64),
                 "invalid pruned_mass tensor")
        _check((torch.isfinite(pruned_mass) & (pruned_mass >= 0.0) & (pruned_mass <= 1.0)).all(),
               "pruned_mass must be finite and within [0, 1]")
        p_drop = pruned_mass.double()
    else:
        p_drop = torch.minimum(torch.ones_like(len64), len64 * math.exp(-float(margin)))

    # Poisoned Q rows (NaN / Inf / |Q| > 2^50) ALWAYS produce NaN in decode (even when length==0!).
    q_poisoned = (~(torch.isfinite(q) & (q.abs() <= _LIMIT))).any(dim=-1)  # [B, H]
    q_safe64 = torch.where(torch.isfinite(q) & (q.abs() <= _LIMIT), q.double(), torch.zeros_like(q, dtype=torch.float64))
    q_l2 = q_safe64.square().sum(-1).sqrt()
    q_l1 = q_safe64.abs().sum(-1)

    g = h // hk
    k_dl2_max = cert.k_delta_l2.double().amax(-1)
    k_dinf_max = cert.k_delta_linf.double().amax(-1)
    v_del_max = cert.v_delta_cluster.double().amax(-1)
    v_oinf = cert.v_orig_inf.double()
    v_sinf = cert.v_stored_inf.double()
    ks_inf = index.k_span_inf.double()
    ks_l2 = index.k_span_l2.double()
    if index.k.ndim == 3:
        k_dl2_max = k_dl2_max.unsqueeze(0)
        k_dinf_max = k_dinf_max.unsqueeze(0)
        v_del_max = v_del_max.unsqueeze(0)
        v_oinf = v_oinf.unsqueeze(0)
        v_sinf = v_sinf.unsqueeze(0)
        ks_inf = ks_inf.unsqueeze(0)
        ks_l2 = ks_l2.unsqueeze(0)

    k_dl2_h = k_dl2_max.repeat_interleave(g, dim=1)
    k_dinf_h = k_dinf_max.repeat_interleave(g, dim=1)
    v_del_h = v_del_max.repeat_interleave(g, dim=1)
    v_oinf_h = v_oinf.repeat_interleave(g, dim=1)
    v_sinf_h = v_sinf.repeat_interleave(g, dim=1)
    ks_inf_h = ks_inf.repeat_interleave(g, dim=1)
    ks_l2_h = ks_l2.repeat_interleave(g, dim=1)

    if effective_scope == "original_kv":
        delta_s_k = float(scale) * torch.minimum(q_l2 * k_dl2_h, q_l1 * k_dinf_h)
        tv_k = torch.tanh(0.5 * delta_s_k)
        v_ref_inf_h = v_oinf_h
        term_v = v_del_h
    else:
        delta_s_k = torch.zeros_like(q_l2)
        tv_k = torch.zeros_like(q_l2)
        v_ref_inf_h = v_sinf_h
        term_v = torch.zeros_like(q_l2)

    u = 2.0 ** -24
    gamma_dot = ((d + 2) * u) / (1.0 - (d + 2) * u)
    dot_mag = torch.minimum(q_l1 * ks_inf_h, q_l2 * ks_l2_h)
    delta_s_dot = gamma_dot * float(scale) * dot_mag + (d + 2) * (2.0 ** -149) * (1.0 + float(scale))
    tv_dot = torch.tanh(0.5 * delta_s_dot)

    tv_total = torch.clamp(tv_k + p_drop + tv_dot, max=1.0)
    term_tv = 2.0 * v_ref_inf_h * tv_total

    c_tile = min(c, max(chunk_c, triton.cdiv(c, max_tiles)))
    n_tiles_max = min(max_tiles, max(1, triton.cdiv(c, chunk_c)))
    delta_s_exp = (c_tile + 3) * (2.0 ** -19)
    l_accum = index.cluster_size + 2 * c_tile + n_tiles_max + 8
    gamma_acc = (l_accum * u) / (1.0 - l_accum * u)
    rel_fp32 = math.tanh(0.5 * delta_s_exp) + (2.0 * gamma_acc / (1.0 - gamma_acc)) + (n * (2.0 ** -126))
    eta_sub_out = float((2 * n + 2 * c_tile + 2 * n_tiles_max + 4) * (2.0 ** -149))
    term_fp32 = 2.0 * v_sinf_h * rel_fp32 + eta_sub_out

    empty_mask = (len64 == 0.0)
    total = torch.where(empty_mask, torch.zeros_like(term_tv), term_tv + term_v + term_fp32)
    stored_kept_bound = torch.where(empty_mask, torch.zeros_like(term_tv), 2.0 * v_sinf_h * tv_dot + term_fp32)

    # Poisoned Q unconditionally yields NaN bound (NEVER 0.0, even on empty rows!).
    nan_like = torch.full_like(total, float("nan"))
    total = torch.where(q_poisoned, nan_like, total)
    stored_kept_bound = torch.where(q_poisoned, nan_like, stored_kept_bound)
    return {
        "total_bound": total,
        "stored_kept_bound": stored_kept_bound,
        "term_tv": term_tv,
        "term_v": term_v,
        "term_fp32": term_fp32,
        "delta_s_k": delta_s_k,
        "delta_s_dot": delta_s_dot,
        "cert_scope": effective_scope,
        "c_tile_max": int(c_tile),
        "eta_sub_out": eta_sub_out,
    }


def _ceil_f32(val: float) -> float:
    if val == math.inf:
        return val
    buf = struct.pack("f", val)
    rounded = struct.unpack("f", buf)[0]
    if rounded < val:
        rounded = struct.unpack("f", struct.pack("I", struct.unpack("I", buf)[0] + 1))[0]
    return rounded


def margin_for_mass(n: int, delta: float) -> float:
    _require(type(n) is int and 1 <= n <= 131072 and type(delta) in (int, float)
             and 0. <= delta <= 1., "invalid mass budget")
    return math.inf if not delta else _ceil_f32(math.log(n) - math.log(delta) + 1.e-12)


def _validate_workspace(
    ws: DecodeWorkspaceV4, *, b: int, h: int, c: int, d: int, s_scr: int,
    max_tiles: int, device: torch.device,
    readonly_inputs: tuple[tuple[str, torch.Tensor | None], ...] = (),
) -> None:
    """Validate workspace metadata, buffers, AND pairwise byte-range disjointness against ALL inputs & cert tensors."""
    _require(isinstance(ws, DecodeWorkspaceV4), "expected DecodeWorkspaceV4")
    _require(
        ws.b == b and ws.h == h and ws.c == c and ws.d == d
        and ws.s_scr == s_scr and ws.max_tiles == max_tiles,
        "workspace shape metadata mismatch",
    )
    rows = b * h
    expected = (
        ("ids", ws.ids, (b, h, c), torch.int32),
        ("count", ws.count, (b, h), torch.int32),
        ("pivot", ws.pivot, (b, h), torch.int32),
        ("ub", ws.ub, (b, h, c), torch.float32),
        ("part_anchor", ws.part_anchor, (b, h, s_scr), torch.float32),
        ("part_pivot", ws.part_pivot, (b, h, s_scr), torch.int32),
        ("tile_counts", ws.tile_counts, (rows,), torch.int32),
        ("tile_offsets", ws.tile_offsets, (rows,), torch.int32),
        ("total_tiles", ws.total_tiles, (1,), torch.int32),
        ("out", ws.out, (b, h, d), torch.float32),
        ("part", ws.part, (rows, max_tiles, d), torch.float32),
        ("m", ws.m, (rows, max_tiles), torch.float32),
        ("z", ws.z, (rows, max_tiles), torch.float32),
    )
    ws_spans: list[tuple[str, int, int]] = []
    for name, buf, shape, dtype in expected:
        _require(
            isinstance(buf, torch.Tensor)
            and buf.device == device
            and buf.dtype == dtype
            and buf.shape == shape
            and buf.layout == torch.strided
            and buf.is_contiguous()
            and not buf.is_neg(),
            f"invalid workspace buffer '{name}' (expected {shape} {dtype} contiguous on {device})",
        )
        lo, hi = _tensor_byte_span(buf)
        ws_spans.append((name, lo, hi))

    for i in range(len(ws_spans)):
        na, la, ha = ws_spans[i]
        for j in range(i + 1, len(ws_spans)):
            nb, lb, hb = ws_spans[j]
            _require(not (la < hb and lb < ha),
                     f"aliased/overlapping workspace buffers '{na}' and '{nb}'")

    for in_name, in_t in readonly_inputs:
        if in_t is None or in_t.device != device:
            continue
        li, hi = _tensor_byte_span(in_t)
        for na, la, ha in ws_spans:
            _require(not (la < hi and li < ha),
                     f"workspace buffer '{na}' aliases read-only tensor '{in_name}'")


def make_workspace(q: torch.Tensor, index: ClusterIndexV4, *, max_tiles: int = 128,
                   screen_splits: int | None = None) -> DecodeWorkspaceV4:
    _validate_index(index)
    _require(type(max_tiles) is int and max_tiles in (16, 32, 64, 128), "max_tiles must be in {16,32,64,128}")
    b, h, d = q.shape
    hk = index.k.shape[-3]
    c = index.radius.size(-1)
    s_scr = _screen_splits_v4(b * hk, c, 16) if screen_splits is None else screen_splits
    rows = b * h
    dev = q.device
    with torch.inference_mode(False):
        return DecodeWorkspaceV4(
            b=b, h=h, c=c, d=d, s_scr=s_scr, max_tiles=max_tiles,
            ids=torch.empty((b, h, c), dtype=torch.int32, device=dev),
            count=torch.empty((b, h), dtype=torch.int32, device=dev),
            pivot=torch.empty((b, h), dtype=torch.int32, device=dev),
            ub=torch.empty((b, h, c), dtype=torch.float32, device=dev),
            part_anchor=torch.empty((b, h, s_scr), dtype=torch.float32, device=dev),
            part_pivot=torch.empty((b, h, s_scr), dtype=torch.int32, device=dev),
            tile_counts=torch.empty((rows,), dtype=torch.int32, device=dev),
            tile_offsets=torch.empty((rows,), dtype=torch.int32, device=dev),
            total_tiles=torch.empty((1,), dtype=torch.int32, device=dev),
            out=torch.empty((b, h, d), dtype=torch.float32, device=dev),
            part=torch.empty((rows, max_tiles, d), dtype=torch.float32, device=dev),
            m=torch.empty((rows, max_tiles), dtype=torch.float32, device=dev),
            z=torch.empty((rows, max_tiles), dtype=torch.float32, device=dev),
        )


@torch.no_grad()
def decode(q, index: ClusterIndexV4, *, scale=None, margin=20., max_tiles=128,
           chunk_c=8, num_ctas=96, lengths=None, return_selection=False,
           workspace: DecodeWorkspaceV4 | None = None, screen_splits: int | None = None,
           stage_events: dict | None = None):
    """Persistent balanced-queue certified decode [B,Hq,D] -> FP32 [B,Hq,D] (0 explicit host syncs)."""
    _validate_index(index)
    k, v = index.k, index.v
    cert = index.quant_cert
    _require(q.ndim == 3 and q.device == k.device and q.dtype in _FLOAT, "invalid Q")
    _require((q.device.type == "cpu" and os.environ.get("TRITON_INTERPRET") == "1")
             or (q.device.type == "cuda" and os.environ.get("TRITON_INTERPRET") != "1"),
             "use TRITON_INTERPRET=1 before importing Triton on CPU only")
    if k.ndim == 3:
        k, v = k.unsqueeze(0), v.unsqueeze(0)
    b, h, d = q.shape
    bk, hk, n, dk = k.shape
    c = index.radius.size(-1)
    rows = b * h
    _require(b == bk and d == dk and h > 0 and h % hk == 0 and rows <= 128, "batch/D/GQA mismatch or rows>128")
    _require(type(max_tiles) is int and max_tiles in (16, 32, 64, 128), "bad max_tiles")
    _require(type(chunk_c) is int and chunk_c in (4, 8, 16, 32), "bad chunk_c")
    _require(type(num_ctas) is int and 1 <= num_ctas <= 256, "bad num_ctas")
    _require(rows * max(c, max_tiles * d) < 2**31, "row offsets too large")
    scale = d ** -0.5 if scale is None else scale
    _require(type(scale) in (float, int) and not isinstance(scale, bool)
             and math.isfinite(float(scale)) and 2.**-20 <= float(scale) <= 4096, "bad scale")
    _require(type(margin) in (float, int) and not isinstance(margin, bool)
             and (0. <= float(margin) <= 1.e30 or float(margin) == math.inf), "bad margin")
    scale = float(scale)
    margin = _ceil_f32(margin)

    q_in = q.resolve_neg().contiguous()

    masked = lengths is not None
    if masked:
        _require(lengths.shape == (b, h) and lengths.dtype == torch.int32
                 and lengths.device == q.device, "invalid lengths")
        lengths = lengths.resolve_neg().contiguous()
        _check(((lengths >= 0) & (lengths <= n)).all(), "length outside [0,N]")

    bc = index.cluster_size
    g = h // hk
    g_pad = triton.next_power_of_2(g)
    r_pad = triton.next_power_of_2(rows)
    s_scr = _screen_splits_v4(b * hk, c, 16) if screen_splits is None else screen_splits
    _require(type(s_scr) is int and 1 <= s_scr <= 16, "screen_splits must be in [1, 16]")
    s_scr_pad = triton.next_power_of_2(s_scr)

    if workspace is not None:
        _validate_workspace(
            workspace, b=b, h=h, c=c, d=d, s_scr=s_scr, max_tiles=max_tiles, device=q_in.device,
            readonly_inputs=(
                ("q", q_in), ("k", index.k), ("v", index.v), ("mu", index.mu),
                ("radius", index.radius), ("box", index.box), ("k_scale", index.k_scale),
                ("v_scale", index.v_scale), ("v_zero", index.v_zero),
                ("k_span_inf", index.k_span_inf), ("k_span_l2", index.k_span_l2),
                ("cert.k_delta_l2", cert.k_delta_l2), ("cert.k_delta_linf", cert.k_delta_linf),
                ("cert.v_delta_cluster", cert.v_delta_cluster),
                ("cert.v_orig_inf", cert.v_orig_inf), ("cert.v_stored_inf", cert.v_stored_inf),
                ("lengths", lengths),
            ),
        )
        ws = workspace
    else:
        ws = make_workspace(q_in, index, max_tiles=max_tiles, screen_splits=s_scr)

    lb = torch.empty_like(ws.ub) if return_selection else ws.ub
    lens = lengths if masked else ws.count

    ev_on = (stage_events is not None and q_in.device.type == "cuda")
    if ev_on:
        evs = [torch.cuda.Event(enable_timing=True) for _ in range(6)]
        evs[0].record()

    _wd_csd_screen_split_v4_kernel[(b * hk, s_scr)](
        q_in, index.mu, index.radius, index.box if index.box is not None else index.mu,
        lens, ws.ub, lb, ws.part_anchor, ws.part_pivot, scale,
        G=g, G_PAD=g_pad, D=d, BC=bc, N=n, C=c, S_SCR=s_scr,
        BOXED=index.box is not None, MASKED=masked, AUDIT=return_selection,
        TILE=16, num_warps=4, num_stages=_SCREEN_STAGES, enable_fp_fusion=False,
    )
    if ev_on:
        evs[1].record()

    _wd_csd_compact_v4_kernel[(rows,)](
        ws.part_anchor, ws.part_pivot, ws.ub, lens, ws.ids, ws.count, ws.pivot, ws.tile_counts, margin,
        BC=bc, N=n, C=c, S_SCR=s_scr, S_SCR_PAD=s_scr_pad,
        MAX_TILES=max_tiles, CHUNK_C=chunk_c, MASKED=masked, PACK=256,
        num_warps=4, num_stages=1, enable_fp_fusion=False,
    )
    if ev_on:
        evs[2].record()

    _wd_csd_build_tile_queue_v4_kernel[(1,)](
        ws.tile_counts, ws.tile_offsets, ws.total_tiles,
        ROWS=rows, R_PAD=r_pad, num_warps=1, num_stages=1, enable_fp_fusion=False,
    )
    if ev_on:
        evs[3].record()

    _wd_csd_persistent_gather_v4_kernel[(num_ctas,)](
        q_in, k, v,
        index.k_scale if index.mode else index.radius,
        index.v_scale if index.mode else index.radius,
        index.v_zero if index.mode == 3 else index.radius,
        lens, ws.ids, ws.count, index.mu, ws.pivot,
        ws.tile_counts, ws.tile_offsets, ws.total_tiles, ws.part, ws.m, ws.z, scale,
        *k.stride(), *v.stride(), H=h, G=g, D=d, BC=bc, N=n, C=c,
        MODE=index.mode, MASKED=masked, ROWS=rows, R_PAD=r_pad,
        MAX_TILES=max_tiles, NUM_CTAS=num_ctas,
        num_warps=_decode_warps(d, bc), num_stages=_GATHER_STAGES, enable_fp_fusion=False,
    )
    if ev_on:
        evs[4].record()

    _wd_csd_persistent_reduce_v4_kernel[(rows,)](
        ws.tile_counts, ws.part, ws.m, ws.z, ws.out,
        D=d, MAX_TILES=max_tiles, TILE_S=8,
        num_warps=4, num_stages=1, enable_fp_fusion=False,
    )
    if ev_on:
        evs[5].record()
        stage_events["events"] = tuple(evs)

    if return_selection:
        return ws.out.clone(), SelectionV4(ws.ids.clone(), ws.count.clone(), ws.ub.clone(), lb.clone(), ws.total_tiles.clone())
    return ws.out


@torch.no_grad()
def fold_nope(wq, wk, L_q, L_k_inv):
    _require(wq.ndim == wk.ndim == 3 and wq.shape[1:] == wk.shape[1:], "projection shape")
    hk, d, _ = wk.shape
    _require(hk > 0 and wq.size(0) % hk == 0 and L_q.shape == L_k_inv.shape == (hk, d, d),
             "one transform pair per KV head required")
    a, b = L_q.double(), L_k_inv.double()
    eye = torch.eye(d, dtype=torch.float64, device=a.device)
    _check((a @ b - eye).abs().amax() <= 1.e-12, "invalid congruence")
    group = wq.size(0) // hk
    return (a.mT.repeat_interleave(group, 0) @ wq.double(), b @ wk.double())
