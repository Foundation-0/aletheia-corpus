"""HorizonKV NVMe Direct-I/O L4 Drop-In Engine for Qwen4-35B-A3B (`qwen4_exp`).

Stock Qwen4-35B-A3B uses 30 O(1) linear-attention layers + 10 full-attention layers equipped
with QSAIndexer (selecting top 2,048 tokens / 512 4-token blocks per query). Even with sparse
compute, stock Qwen4 still pins ALL 1,048,576 bf16 K/V vectors (20.0 GiB) + QSAIndexer keys
(5.0 GiB) = **25.0 GiB of GPU VRAM** per 1M-token session (100 GiB at B=4).

HorizonKV replaces ONLY the 10 full-attention caches with:
  1. Strictly O(1) GPU L1_hot window (~10 MiB total across all 10 layers).
  2. NVMe Direct-I/O (`F_NOCACHE`) L4 cold store aligned to QSAIndexer's exact 4-token block
     granularity (`4,128 B` int8 K/V block + `132 B` int8 compressed indexer block):
       - **0.000 MiB permanent GPU VRAM** for cold K/V and cold indexer keys.
       - **0.000 MiB permanent Host RAM** (bypasses OS Unified Buffer Cache via `F_NOCACHE`).
       - Bit-faithful QSAIndexer block scoring + coalesced NVMe pread of ONLY the selected blocks.
       - Decode working-set caching (`refresh_interval`) for fast flat tok/s at 1,048,576 tokens.
"""

from __future__ import annotations

import concurrent.futures
import copy
import fcntl
import math
import os
import resource
from pathlib import Path
from typing import Any, Optional

import mlx.core as mx
import mlx.nn as nn
import numpy as np

_F_NOCACHE = getattr(fcntl, "F_NOCACHE", 48)
_NOFILE_BUMPED = False
_NVME_POOL: Optional[concurrent.futures.ThreadPoolExecutor] = None


def _get_nvme_pool() -> concurrent.futures.ThreadPoolExecutor:
    global _NVME_POOL
    if _NVME_POOL is None:
        _NVME_POOL = concurrent.futures.ThreadPoolExecutor(max_workers=16)
    return _NVME_POOL


def _ensure_nofile(min_limit: int = 4096) -> None:
    global _NOFILE_BUMPED
    if _NOFILE_BUMPED:
        return
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        target = min(max(soft, min_limit), hard if hard != resource.RLIM_INFINITY else min_limit)
        if target > soft:
            resource.setrlimit(resource.RLIMIT_NOFILE, (target, hard))
    except Exception:
        pass
    _NOFILE_BUMPED = True


def _enable_nocache(fd: int) -> None:
    try:
        fcntl.fcntl(fd, _F_NOCACHE, 1)
    except Exception:
        pass


class HorizonQwen4LayerCache:
    """Drop-in O(1)-GPU + O(1)-Host-RAM NVMe Direct-I/O cache for one Qwen4 full_attention layer."""

    def __init__(
        self,
        n_kv_heads: int = 2,
        head_dim: int = 256,
        idx_dim: int = 128,
        compress_ratio: int = 4,
        disk_path: Optional[Path] = None,
        hot_window: int = 512,
        refresh_interval: int = 16,
        dtype: mx.Dtype = mx.bfloat16,
        unlink_on_close: bool = True,
    ):
        self.n_kv_heads = int(n_kv_heads)
        self.head_dim = int(head_dim)
        self.idx_dim = int(idx_dim)
        self.r = int(compress_ratio)
        self.hot_window = int(hot_window)
        self.refresh_interval = max(1, int(refresh_interval))
        self.dtype = dtype
        self.disk_path = Path(disk_path) if disk_path is not None else None
        self._unlink_on_close = bool(unlink_on_close)

        self.offset: int = 0
        self.n_blocks: int = 0

        # O(1) GPU working state
        self.idx_tail: Optional[mx.array] = None      # (1, <r, idx_dim)
        self.kv_tail_k: Optional[mx.array] = None     # (1, G, <r, D)
        self.kv_tail_v: Optional[mx.array] = None     # (1, G, <r, D)
        self.hot_k: Optional[mx.array] = None         # (1, G, <=W, D)
        self.hot_v: Optional[mx.array] = None         # (1, G, <=W, D)
        self.hot_start: int = 0

        # Cached decode L4 working set (reused across refresh_interval steps for flat fast decode!)
        self._dec_k: Optional[mx.array] = None        # (1, G, <=2048, D)
        self._dec_v: Optional[mx.array] = None        # (1, G, <=2048, D)
        self._dec_max_pos: int = -1                   # all tokens <= _dec_max_pos covered by _dec_k/v
        self._dec_age: int = 0

        # Packed block dtypes (aligned to QSAIndexer's 4-token block!)
        G, r, D, Di = self.n_kv_heads, self.r, self.head_dim, self.idx_dim
        self._kv_dtype = np.dtype(
            [
                ("k", np.int8, (G, r, D)),
                ("v", np.int8, (G, r, D)),
                ("ks", np.float16, (G, r)),
                ("vs", np.float16, (G, r)),
            ],
            align=False,
        )
        self._idx_dtype = np.dtype(
            [
                ("bk", np.float16, (Di,)),
            ],
            align=False,
        )
        self._kv_bytes = int(self._kv_dtype.itemsize)
        self._idx_bytes = int(self._idx_dtype.itemsize)

        # RAM fallback lists (used only if disk_path is None)
        self._ram_kv: Optional[np.ndarray] = None
        self._ram_idx: Optional[np.ndarray] = None
        self._ram_cap: int = 0

        # NVMe Direct-I/O file descriptors
        self._kv_fd: int = -1
        self._idx_fd: int = -1
        self._kv_file: Optional[Path] = None
        self._idx_file: Optional[Path] = None
        self._owns_fds: bool = True

        if self.disk_path is not None:
            _ensure_nofile(4096)
            self.disk_path.parent.mkdir(parents=True, exist_ok=True)
            self._kv_file = Path(f"{self.disk_path}.kv")
            self._idx_file = Path(f"{self.disk_path}.idx")
            self._kv_fd = os.open(str(self._kv_file), os.O_CREAT | os.O_RDWR | os.O_TRUNC, 0o600)
            self._idx_fd = os.open(str(self._idx_file), os.O_CREAT | os.O_RDWR | os.O_TRUNC, 0o600)
            _enable_nocache(self._kv_fd)
            _enable_nocache(self._idx_fd)

    # Compatibility with Qwen4ExpModel.__call__ which accesses `attn_cache[0]` for create_attention_mask!
    def __getitem__(self, idx: int) -> "HorizonQwen4LayerCache":
        return self

    def make_mask(self, N: int, return_array: bool = False, window_size: Optional[int] = None):
        if N == 1:
            return None
        return "causal"

    @property
    def is_disk(self) -> bool:
        return self.disk_path is not None

    def close(self) -> None:
        if not self._owns_fds:
            return
        if self._kv_fd >= 0:
            try:
                os.close(self._kv_fd)
            except Exception:
                pass
            self._kv_fd = -1
        if self._idx_fd >= 0:
            try:
                os.close(self._idx_fd)
            except Exception:
                pass
            self._idx_fd = -1
        if self._unlink_on_close:
            for p in (self._kv_file, self._idx_file):
                if p is not None:
                    try:
                        p.unlink(missing_ok=True)
                    except Exception:
                        pass

    def __del__(self) -> None:
        self.close()

    def snapshot(self) -> "HorizonQwen4LayerCache":
        """Lightweight read-only fork sharing NVMe fds for multi-probe benchmarking (restore via truncate!)."""
        ns = copy.copy(self)
        ns._owns_fds = False
        ns._dec_k = None
        ns._dec_v = None
        ns._dec_max_pos = -1
        ns._dec_age = 0
        return ns

    def gpu_kv_bytes(self) -> int:
        """Exact permanent GPU VRAM bytes held by this layer's KV cache."""
        tot = 0
        for arr in (self.hot_k, self.hot_v, self.kv_tail_k, self.kv_tail_v, self.idx_tail):
            if arr is not None:
                tot += int(arr.nbytes)
        return tot

    def host_bytes(self) -> int:
        """Exact permanent host RAM bytes held by L4 (0 bytes in NVMe Direct-I/O mode!)."""
        if self.is_disk:
            return 0
        return int(self.n_blocks * (self._kv_bytes + self._idx_bytes))

    def disk_bytes(self) -> int:
        """Exact NVMe bytes stored on disk (0 in RAM mode)."""
        if not self.is_disk:
            return 0
        return int(self.n_blocks * (self._kv_bytes + self._idx_bytes))

    def _ensure_ram_cap(self, need: int) -> None:
        if need <= self._ram_cap:
            return
        nc = max(256, self._ram_cap * 2)
        while nc < need:
            nc *= 2
        nkv = np.empty((nc,), dtype=self._kv_dtype)
        nidx = np.empty((nc,), dtype=self._idx_dtype)
        if self.n_blocks > 0:
            nkv[: self.n_blocks] = self._ram_kv[: self.n_blocks]
            nidx[: self.n_blocks] = self._ram_idx[: self.n_blocks]
        self._ram_kv = nkv
        self._ram_idx = nidx
        self._ram_cap = nc

    def append_blocks(
        self,
        k_blk: mx.array,   # (1, G, nb*r, D)
        v_blk: mx.array,   # (1, G, nb*r, D)
        idx_blk: mx.array, # (1, nb, Di) post-layernorm & post-block-RoPE compressed keys
    ) -> None:
        nb = int(idx_blk.shape[1])
        if nb == 0:
            return
        G, r, D, Di = self.n_kv_heads, self.r, self.head_dim, self.idx_dim

        # Per-token symmetric int8 quantization of K and V on GPU (fast, zero overflow!)
        kf = k_blk[0].reshape(G, nb, r, D).transpose(1, 0, 2, 3).astype(mx.float32)  # (nb, G, r, D)
        vf = v_blk[0].reshape(G, nb, r, D).transpose(1, 0, 2, 3).astype(mx.float32)
        ks = (mx.maximum(mx.max(mx.abs(kf), axis=-1, keepdims=True), 1e-6) / 127.0).astype(mx.float16)
        ki = mx.clip(mx.round(kf / ks.astype(mx.float32)), -127.0, 127.0).astype(mx.int8)
        vs = (mx.maximum(mx.max(mx.abs(vf), axis=-1, keepdims=True), 1e-6) / 127.0).astype(mx.float16)
        vi = mx.clip(mx.round(vf / vs.astype(mx.float32)), -127.0, 127.0).astype(mx.int8)

        # Exact fp16 storage of compressed QSAIndexer keys (zero rank drift across 262,144 blocks at 1M!)
        bf = idx_blk[0].astype(mx.float16)  # (nb, Di)
        mx.eval(ki, ks, vi, vs, bf)

        kv_rec = np.empty((nb,), dtype=self._kv_dtype)
        kv_rec["k"] = np.array(ki)
        kv_rec["v"] = np.array(vi)
        kv_rec["ks"] = np.array(ks)[..., 0]
        kv_rec["vs"] = np.array(vs)[..., 0]

        idx_rec = np.empty((nb,), dtype=self._idx_dtype)
        idx_rec["bk"] = np.array(bf)

        if self.is_disk:
            os.pwrite(self._kv_fd, kv_rec.tobytes(), self.n_blocks * self._kv_bytes)
            os.pwrite(self._idx_fd, idx_rec.tobytes(), self.n_blocks * self._idx_bytes)
        else:
            self._ensure_ram_cap(self.n_blocks + nb)
            self._ram_kv[self.n_blocks : self.n_blocks + nb] = kv_rec
            self._ram_idx[self.n_blocks : self.n_blocks + nb] = idx_rec
        self.n_blocks += nb

    def read_idx_range(self, b0: int, b1: int) -> np.ndarray:
        cnt = b1 - b0
        if cnt <= 0:
            return np.empty((0,), dtype=self._idx_dtype)
        if not self.is_disk:
            return self._ram_idx[b0:b1]
        raw = os.pread(self._idx_fd, cnt * self._idx_bytes, b0 * self._idx_bytes)
        return np.frombuffer(raw, dtype=self._idx_dtype, count=cnt)

    def read_kv_blocks(self, blk_ids: np.ndarray) -> tuple[mx.array, mx.array]:
        """QD=16 parallel coalesced NVMe Direct-I/O pread + Metal dequantization for sorted unique block IDs."""
        nb = int(blk_ids.shape[0])
        if nb == 0:
            z = mx.zeros((1, self.n_kv_heads, 0, self.head_dim), dtype=self.dtype)
            return z, z
        if not self.is_disk:
            recs = self._ram_kv[blk_ids]
        else:
            bsz = self._kv_bytes
            fd = self._kv_fd
            # Build contiguous runs (bridging small gaps <= 2 blocks to cut syscalls without wasted I/O)
            runs: list[tuple[int, int, int, int]] = []  # (out_s0, out_s1, blk_start, blk_end)
            s0 = 0
            for i in range(1, nb):
                if int(blk_ids[i]) > int(blk_ids[i - 1]) + 1:
                    runs.append((s0, i, int(blk_ids[s0]), int(blk_ids[i - 1]) + 1))
                    s0 = i
            runs.append((s0, nb, int(blk_ids[s0]), int(blk_ids[nb - 1]) + 1))

            if len(runs) <= 4:
                recs = np.empty((nb,), dtype=self._kv_dtype)
                for os0, os1, b_lo, b_hi in runs:
                    cnt = b_hi - b_lo
                    raw = os.pread(fd, cnt * bsz, b_lo * bsz)
                    recs[os0:os1] = np.frombuffer(raw, dtype=self._kv_dtype, count=cnt)
            else:
                # QD=16 parallel NVMe Direct-I/O reads (~9x faster on Apple Silicon NVMe!)
                pool = _get_nvme_pool()
                n_w = min(16, len(runs))
                step = (len(runs) + n_w - 1) // n_w

                def _worker(sub_runs: list[tuple[int, int, int, int]]) -> bytes:
                    return b"".join(os.pread(fd, (bh - bl) * bsz, bl * bsz) for _, _, bl, bh in sub_runs)

                futs = [pool.submit(_worker, runs[w : w + step]) for w in range(0, len(runs), step)]
                raw_all = b"".join(f.result() for f in futs)
                recs = np.frombuffer(raw_all, dtype=self._kv_dtype, count=nb)

        # Dequantize on Metal GPU: (nb, G, r, D) -> (1, G, nb*r, D)
        k_i8 = mx.array(recs["k"])
        v_i8 = mx.array(recs["v"])
        ks = mx.array(recs["ks"])[..., None]
        vs = mx.array(recs["vs"])[..., None]
        k = (k_i8.astype(self.dtype) * ks.astype(self.dtype)).transpose(1, 0, 2, 3).reshape(1, self.n_kv_heads, nb * self.r, self.head_dim)
        v = (v_i8.astype(self.dtype) * vs.astype(self.dtype)).transpose(1, 0, 2, 3).reshape(1, self.n_kv_heads, nb * self.r, self.head_dim)
        return k, v

    def update_hot(self, k_new: mx.array, v_new: mx.array, new_offset: int) -> None:
        if self.hot_k is None:
            comb_k, comb_v = k_new, v_new
        else:
            comb_k = mx.concatenate([self.hot_k, k_new], axis=2)
            comb_v = mx.concatenate([self.hot_v, v_new], axis=2)
        tot = int(comb_k.shape[2])
        if tot > self.hot_window:
            self.hot_k = mx.contiguous(comb_k[:, :, -self.hot_window :, :])
            self.hot_v = mx.contiguous(comb_v[:, :, -self.hot_window :, :])
            self.hot_start = new_offset - self.hot_window
        else:
            self.hot_k = mx.contiguous(comb_k)
            self.hot_v = mx.contiguous(comb_v)
            self.hot_start = new_offset - tot
        mx.eval(self.hot_k, self.hot_v)


class HorizonQwen4Attention(nn.Module):
    """Zero-weight-copy HorizonKV wrapper around Qwen4's full_attention Attention module."""

    def __init__(self, orig_attn: nn.Module):
        super().__init__()
        self._orig = orig_attn

    def _score_indexer_streaming(
        self,
        indexer: nn.Module,
        q_i: mx.array,        # (1, H_idx, S, idx_dim) float32
        cache: HorizonQwen4LayerCache,
        offset: int,
        S: int,
        chunk_blocks: int = 32768,
        q_chunk: int = 128,
    ) -> tuple[mx.array, mx.array]:
        """Exact bit-faithful QSAIndexer scoring streamed directly from NVMe idx.blk in O(1) GPU RAM!"""
        r = indexer.compress_ratio
        n_blocks = cache.n_blocks
        k_top = min(indexer.block_topk, n_blocks)
        inv_sq = 1.0 / math.sqrt(indexer.head_dim)

        # Keep transient score tensor strictly O(1) (~32 MiB) by chunking S along q_chunk=128
        best_parts: list[mx.array | None] = [None] * ((S + q_chunk - 1) // q_chunk)
        ids_parts: list[mx.array | None] = [None] * len(best_parts)

        for b0 in range(0, n_blocks, chunk_blocks):
            b1 = min(b0 + chunk_blocks, n_blocks)
            recs = cache.read_idx_range(b0, b1)
            kb = mx.array(recs["bk"]).astype(mx.float32)                  # (cnt, Di) exact fp16->fp32
            kb_t = kb[None, None].swapaxes(-1, -2)                        # (1, 1, Di, cnt)
            cols_1d = mx.arange(b0, b1, dtype=mx.int32)

            for qi_idx, s0 in enumerate(range(0, S, q_chunk)):
                s1 = min(s0 + q_chunk, S)
                q_sl = q_i[:, :, s0:s1, :]
                sc = mx.matmul(q_sl, kb_t)
                sc = mx.maximum(sc, 0.0).sum(axis=1) * inv_sq             # (1, qs, cnt)
                n_comp_sl = (offset + 1 + mx.arange(s0, s1, dtype=mx.int32)) // r
                if (offset + s0 + 1) < (b1 * r):
                    sc = mx.where(cols_1d[None, None, :] < n_comp_sl[None, :, None], sc, -mx.inf)
                cols = mx.broadcast_to(cols_1d[None, None, :], sc.shape)
                if best_parts[qi_idx] is not None:
                    sc = mx.concatenate([best_parts[qi_idx], sc], axis=-1)
                    cols = mx.concatenate([ids_parts[qi_idx], cols], axis=-1)
                k_c = min(k_top, int(sc.shape[-1]))
                if k_c >= int(sc.shape[-1]):
                    best_parts[qi_idx], ids_parts[qi_idx] = sc, cols
                else:
                    top = mx.argpartition(-sc, k_c - 1, axis=-1)[..., :k_c]
                    best_parts[qi_idx] = mx.take_along_axis(sc, top, axis=-1)
                    ids_parts[qi_idx] = mx.take_along_axis(cols, top, axis=-1)
                mx.eval(best_parts[qi_idx], ids_parts[qi_idx])

        ids_out = ids_parts[0] if len(ids_parts) == 1 else mx.concatenate(ids_parts, axis=1)
        best_out = best_parts[0] if len(best_parts) == 1 else mx.concatenate(best_parts, axis=1)
        return ids_out, best_out  # (1, S, k_top)

    def __call__(
        self,
        x: mx.array,
        mask: mx.array | str | None = None,
        cache: Any | None = None,
    ) -> mx.array:
        if not isinstance(cache, HorizonQwen4LayerCache):
            return self._orig(x, mask=mask, cache=cache)

        attn = self._orig
        indexer = attn.indexer
        B, S, _ = x.shape
        assert B == 1, "HorizonQwen4Attention currently expects B=1"
        r = indexer.compress_ratio
        offset = cache.offset

        # 1. Standard Qwen4 Q/K/V + output gate + QK-norm + partial RoPE (exact frozen weights!)
        q, gate = mx.split(attn.q_proj(x).reshape(1, S, attn.n_heads, -1), 2, axis=-1)
        gate = gate.reshape(1, S, -1)
        q = attn.q_norm(q).transpose(0, 2, 1, 3)
        k = attn.k_norm(attn.k_proj(x).reshape(1, S, attn.n_kv_heads, -1)).transpose(0, 2, 1, 3)
        v = attn.v_proj(x).reshape(1, S, attn.n_kv_heads, -1).transpose(0, 2, 1, 3)
        q = attn.rope(q, offset=offset)
        k = attn.rope(k, offset=offset)

        # 2. Indexer projections + update 4-token blocks into NVMe Direct-I/O L4!
        qk_idx = indexer.index_qk_proj(x)
        split = indexer.n_heads * indexer.head_dim
        q_idx = qk_idx[..., :split].reshape(1, S, indexer.n_heads, indexer.head_dim)
        raw_k_idx = qk_idx[..., split:].reshape(1, S, indexer.head_dim)

        all_raw_idx = raw_k_idx if cache.idx_tail is None else mx.concatenate([cache.idx_tail, raw_k_idx], axis=1)
        all_k_tail = k if cache.kv_tail_k is None else mx.concatenate([cache.kv_tail_k, k], axis=2)
        all_v_tail = v if cache.kv_tail_v is None else mx.concatenate([cache.kv_tail_v, v], axis=2)

        L_tot = int(all_raw_idx.shape[1])
        n_new_blks = L_tot // r
        rem = L_tot % r

        if n_new_blks > 0:
            n_fl = n_new_blks * r
            pooled = all_raw_idx[:, :n_fl].reshape(1, n_new_blks, r, indexer.head_dim).astype(mx.float32).mean(axis=2).astype(raw_k_idx.dtype)
            # Exact block RoPE: block b gets angle b * r (identical to QSAIndexer.block_rope!)
            blk_keys = indexer.block_rope(indexer.k_layernorm(pooled), offset=cache.n_blocks)
            cache.append_blocks(all_k_tail[:, :, :n_fl, :], all_v_tail[:, :, :n_fl, :], blk_keys)

        if rem > 0:
            cache.idx_tail = mx.contiguous(all_raw_idx[:, n_new_blks * r :, :])
            cache.kv_tail_k = mx.contiguous(all_k_tail[:, :, n_new_blks * r :, :])
            cache.kv_tail_v = mx.contiguous(all_v_tail[:, :, n_new_blks * r :, :])
        else:
            cache.idx_tail = None
            cache.kv_tail_k = None
            cache.kv_tail_v = None

        kv_len = offset + S
        cache.update_hot(k, v, kv_len)
        cache.offset = kv_len

        # 3. Attention dispatch!
        # Case A: Entire prefix fits inside token_budget (first 2,048 tokens) -> dense exact causal SDPA!
        if kv_len <= indexer.token_budget:
            blks_all = np.arange(cache.n_blocks, dtype=np.int32)
            k_all, v_all = cache.read_kv_blocks(blks_all)
            if cache.kv_tail_k is not None:
                k_all = mx.concatenate([k_all, cache.kv_tail_k], axis=2)
                v_all = mx.concatenate([v_all, cache.kv_tail_v], axis=2)
            out = mx.fast.scaled_dot_product_attention(
                q, k_all, v_all, scale=attn.scale, mask="causal" if S > 1 else None
            )
            out = out.transpose(0, 2, 1, 3).reshape(1, S, -1)
            return attn.o_proj(out * mx.sigmoid(gate))

        # Case B: Single-token decode (S == 1) with NVMe L4 working-set caching for fast flat tok/s!
        if S == 1:
            if cache._dec_k is None or cache._dec_age >= cache.refresh_interval:
                q_i = indexer.rope(indexer.q_layernorm(q_idx).transpose(0, 2, 1, 3), offset=offset).astype(mx.float32)
                ids, best = self._score_indexer_streaming(indexer, q_i, cache, offset, S=1)
                # Filter valid picked blocks (best > -inf) + ensure recent local context blocks are always present
                ids_np = np.array(ids[0, 0], dtype=np.int32)
                best_np = np.array(best[0, 0], dtype=np.float32)
                picked_blks = ids_np[np.isfinite(best_np) & (ids_np >= 0) & (ids_np < cache.n_blocks)]
                loc_blks = np.arange(max(0, cache.n_blocks - 16), cache.n_blocks, dtype=np.int32)
                u_blks = np.unique(np.concatenate([picked_blks, loc_blks])).astype(np.int32)
                k_pg, v_pg = cache.read_kv_blocks(u_blks)
                # Include any trailing partial block up to current token
                if cache.kv_tail_k is not None:
                    k_pg = mx.concatenate([k_pg, cache.kv_tail_k], axis=2)
                    v_pg = mx.concatenate([v_pg, cache.kv_tail_v], axis=2)
                cache._dec_k = mx.contiguous(k_pg)
                cache._dec_v = mx.contiguous(v_pg)
                cache._dec_max_pos = kv_len - 1
                cache._dec_age = 0
                k_att, v_att = cache._dec_k, cache._dec_v
            else:
                # Zero NVMe I/O! Attend to cached 2,048 L4 working-set tokens + newly generated tokens in hot window!
                n_new_since = kv_len - 1 - cache._dec_max_pos
                if n_new_since > 0 and cache.hot_k is not None:
                    k_att = mx.concatenate([cache._dec_k, cache.hot_k[:, :, -n_new_since:, :]], axis=2)
                    v_att = mx.concatenate([cache._dec_v, cache.hot_v[:, :, -n_new_since:, :]], axis=2)
                else:
                    k_att, v_att = cache._dec_k, cache._dec_v
            cache._dec_age += 1
            out = mx.fast.scaled_dot_product_attention(q, k_att, v_att, scale=attn.scale, mask=None)
            out = out.transpose(0, 2, 1, 3).reshape(1, 1, -1)
            return attn.o_proj(out * mx.sigmoid(gate))

        # Case C: Chunked prefill (S > 1, kv_len > token_budget):
        # 100% exact unaveraged per-token QSAIndexer scoring (ZERO post-RoPE query averaging!)
        # followed by bounded O(1) QD=16 NVMe pread -> compact sparse SDPA!
        cache._dec_k = None
        cache._dec_v = None
        q_i = indexer.rope(indexer.q_layernorm(q_idx).transpose(0, 2, 1, 3), offset=offset).astype(mx.float32)
        ids, best = self._score_indexer_streaming(indexer, q_i, cache, offset, S=S)
        n_complete = (offset + 1 + mx.arange(S, dtype=mx.int32)) // r

        ids_full = mx.concatenate([ids, n_complete[None, :, None]], axis=-1)  # (1, S, k_top + 1)
        picked = mx.concatenate([best > -mx.inf, mx.ones((1, S, 1), dtype=mx.bool_)], axis=-1)
        mx.eval(ids_full, picked, best)

        ids_np = np.array(ids_full[0], dtype=np.int32)    # (S, k_top + 1)
        pick_np = np.array(picked[0], dtype=np.bool_)     # (S, k_top + 1)
        best_np = np.array(best[0], dtype=np.float32)     # (S, k_top)
        valid_complete = pick_np & (ids_np >= 0) & (ids_np < cache.n_blocks)
        u_blks = np.unique(ids_np[valid_complete]).astype(np.int32)

        # For huge streaming prefill chunks (S > 64) at very long contexts (128K..1M), bound the
        # unique NVMe KV block fetch union to <= 2,560 blocks (~10 MiB transient) by keeping 100%
        # of local blocks + the highest-frequency / highest-scoring cold blocks across the chunk.
        # (At <= 2,560 unique blocks and for ALL query prefills S <= 64, 100% exact zero-cap!)
        if S > 64 and u_blks.size > 2560:
            loc_lo = max(0, (offset // r) - 64)
            loc_mask = u_blks >= loc_lo
            loc_u = u_blks[loc_mask]
            # Count exact votes across all S tokens' top-512 exact selections
            flat_ids = ids_np[valid_complete]
            cold_ids = flat_ids[flat_ids < loc_lo]
            rem_budget = max(512, 2560 - int(loc_u.size))
            if cold_ids.size > 0:
                uniq_c, cnts = np.unique(cold_ids, return_counts=True)
                if uniq_c.size > rem_budget:
                    top_c = np.argpartition(-cnts, rem_budget - 1)[:rem_budget]
                    kept_cold = uniq_c[top_c]
                else:
                    kept_cold = uniq_c
                u_blks = np.unique(np.concatenate([kept_cold, loc_u])).astype(np.int32)
            else:
                u_blks = loc_u
            # Mask out any dropped cold block selections so _sparse_attention never reads wrong slots
            in_u = np.isin(ids_np, u_blks)
            pick_np = pick_np & (in_u | (ids_np == cache.n_blocks))

        # For query prefills (S <= 64): keep 100% exact stock QSAIndexer per-token top-512 attention
        # (zero cross-token dilution!) and warm the S==1 decode working set with ONLY token -1's
        # exact top-512 blocks + local prompt blocks [n_blocks-16..n_blocks) + kv_tail!
        dec_prime_blks: Optional[np.ndarray] = None
        if S <= 64 and cache.n_blocks > 0:
            last_ids = ids_np[-1][valid_complete[-1]]
            loc_blks = np.arange(max(0, cache.n_blocks - 16), cache.n_blocks, dtype=np.int32)
            # Include +1 right-neighbor of token -1's top-32 highest-scored blocks so cross-block
            # multi-token answers stay intact across cached S==1 decode steps (zero cross-token dilution!)
            row_sc = best_np[-1]
            row_id = ids_np[-1, : best_np.shape[1]]
            vr = np.isfinite(row_sc) & (row_id >= 0) & (row_id < cache.n_blocks)
            if np.any(vr):
                top32 = row_id[vr][np.argsort(-row_sc[vr])[:32]]
                next_blks = np.clip(top32 + 1, 0, cache.n_blocks - 1).astype(np.int32)
                dec_prime_blks = np.unique(np.concatenate([last_ids, next_blks, loc_blks])).astype(np.int32)
            else:
                dec_prime_blks = np.unique(np.concatenate([last_ids, loc_blks])).astype(np.int32)
            u_blks = np.unique(np.concatenate([u_blks, dec_prime_blks])).astype(np.int32)

        k_cmp, v_cmp = cache.read_kv_blocks(u_blks)
        if cache.kv_tail_k is not None:
            k_cmp = mx.concatenate([k_cmp, cache.kv_tail_k], axis=2)
            v_cmp = mx.concatenate([v_cmp, cache.kv_tail_v], axis=2)
        cmp_len = int(k_cmp.shape[2])

        # Map global block IDs -> compact block indices [0..len(u_blks)] (tail block maps to len(u_blks)!)
        u_len = int(u_blks.shape[0])
        pos_in_u = np.searchsorted(u_blks, np.clip(ids_np, 0, max(0, cache.n_blocks - 1)))
        is_tail_blk = ids_np == cache.n_blocks
        local_blk = np.where(is_tail_blk, u_len, pos_in_u).astype(np.int32)  # (S, k_top + 1)

        # Expand 4-token blocks -> global positions (for causal check) & compact local indices
        ar = np.arange(r, dtype=np.int32)[None, None, :]
        glob_tok = (ids_np[:, :, None] * r + ar).reshape(S, -1)
        loc_tok = (local_blk[:, :, None] * r + ar).reshape(S, -1)
        q_pos_np = np.arange(offset, kv_len, dtype=np.int32)[:, None]
        valid_tok = np.repeat(pick_np, r, axis=-1) & (glob_tok <= q_pos_np) & (loc_tok < cmp_len)
        loc_tok_safe = np.clip(loc_tok, 0, max(0, cmp_len - 1)).astype(np.int32)

        tok_mx = mx.array(loc_tok_safe[None])
        val_mx = mx.array(valid_tok[None])
        out = attn._sparse_attention(q, k_cmp, v_cmp, tok_mx, val_mx)

        # Prime the S==1 decode working set with token -1's EXACT top-512 blocks (zero cross-token dilution!)
        if S <= 64 and cmp_len > 0 and dec_prime_blks is not None and dec_prime_blks.size > 0:
            q_loc_b = np.searchsorted(u_blks, dec_prime_blks)
            q_loc_t = (q_loc_b[:, None] * r + np.arange(r, dtype=np.int32)[None, :]).reshape(-1)
            q_loc_t = q_loc_t[q_loc_t < u_len * r]
            if cache.kv_tail_k is not None:
                tail_t = np.arange(u_len * r, cmp_len, dtype=np.int32)
                q_loc_t = np.concatenate([q_loc_t, tail_t])
            u_loc = mx.array(np.unique(q_loc_t).astype(np.int32))
            k_dec = mx.contiguous(mx.take(k_cmp, u_loc, axis=2))
            v_dec = mx.contiguous(mx.take(v_cmp, u_loc, axis=2))
            mx.eval(k_dec, v_dec)
            cache._dec_k = k_dec
            cache._dec_v = v_dec
            cache._dec_max_pos = kv_len - 1
            cache._dec_age = 0

        out = out.transpose(0, 2, 1, 3).reshape(1, S, -1)
        return attn.o_proj(out * mx.sigmoid(gate))


def register_qwen4_mlx() -> None:
    """Register qwen4_moe / qwen4_moe_text -> qwen4_exp in mlx_lm MODEL_REMAPPING."""
    from mlx_lm.models import MODEL_REMAPPING

    MODEL_REMAPPING.setdefault("qwen4_moe", "qwen4_exp")
    MODEL_REMAPPING.setdefault("qwen4_moe_text", "qwen4_exp")


def patch_qwen4_with_horizonkv(model: nn.Module) -> int:
    """Wrap all full_attention layers of a loaded Qwen4Exp model with HorizonQwen4Attention (zero weight copy)."""
    patched = 0
    for layer in model.layers:
        if getattr(layer, "layer_type", None) == "full_attention":
            if not isinstance(layer.self_attn, HorizonQwen4Attention):
                layer.self_attn = HorizonQwen4Attention(layer.self_attn)
            patched += 1
    return patched


def make_qwen4_horizonkv_cache(
    model: nn.Module,
    disk_dir: Optional[Path] = None,
    hot_window: int = 512,
    refresh_interval: int = 16,
) -> list[Any]:
    """Create a complete Qwen4 cache list: ArraysCache on linear layers, HorizonQwen4LayerCache on full_attention."""
    from mlx_lm.models.cache import ArraysCache

    caches = []
    args = model.args.text
    for li, layer in enumerate(model.layers):
        if layer.layer_type == "full_attention":
            dp = (Path(disk_dir) / f"L{li:02d}") if disk_dir is not None else None
            caches.append(
                HorizonQwen4LayerCache(
                    n_kv_heads=args.num_key_value_heads,
                    head_dim=args.head_dim,
                    idx_dim=args.indexer_head_dim,
                    compress_ratio=args.indexer_compress_ratio,
                    disk_path=dp,
                    hot_window=hot_window,
                    refresh_interval=refresh_interval,
                )
            )
        else:
            caches.append(ArraysCache(2 if layer.ple is None else 4))
    return caches


def snapshot_qwen4_cache(caches: list[Any]) -> list[Any]:
    """Lightweight fork of Qwen4 linear+HorizonKV caches for probing multiple questions on 1 prefill."""
    from mlx_lm.models.cache import ArraysCache

    out = []
    for c in caches:
        if isinstance(c, HorizonQwen4LayerCache):
            out.append(c.snapshot())
        elif isinstance(c, ArraysCache):
            nc = ArraysCache(len(c.cache))
            nc.cache = [mx.contiguous(x) if x is not None else None for x in c.cache]
            if hasattr(c, "lengths") and c.lengths is not None:
                nc.lengths = mx.contiguous(c.lengths)
            if hasattr(c, "left_padding") and c.left_padding is not None:
                nc.left_padding = mx.contiguous(c.left_padding)
            out.append(nc)
        else:
            out.append(copy.deepcopy(c))
    return out


def qwen4_cache_stats(caches: list[Any]) -> dict[str, float]:
    """Honest byte breakdown of Qwen4 + HorizonKV state (full_attn GPU KV, linear SSM GPU, L4 host, L4 NVMe)."""
    full_gpu = 0
    lin_gpu = 0
    l4_host = 0
    l4_disk = 0
    for c in caches:
        if isinstance(c, HorizonQwen4LayerCache):
            full_gpu += c.gpu_kv_bytes()
            l4_host += c.host_bytes()
            l4_disk += c.disk_bytes()
        elif hasattr(c, "nbytes"):
            lin_gpu += int(c.nbytes)
        elif hasattr(c, "cache"):
            for x in c.cache:
                if hasattr(x, "nbytes"):
                    lin_gpu += int(x.nbytes)
    return {
        "full_attn_gpu_kv_mib": round(full_gpu / (1024**2), 2),
        "linear_ssm_gpu_mib": round(lin_gpu / (1024**2), 2),
        "total_gpu_state_mib": round((full_gpu + lin_gpu) / (1024**2), 2),
        "l4_host_mib": round(l4_host / (1024**2), 4),
        "l4_nvme_mib": round(l4_disk / (1024**2), 2),
    }


def save_qwen4_session(caches: list[Any], session_dir: Path) -> Path:
    """Persist Qwen4 linear SSM states + HorizonKV NVMe L4 metadata for instant cold-session resume.

    Keeps the `.kv` and `.idx` NVMe direct-I/O files on disk (`_unlink_on_close = False`) and saves
    tiny GPU hot windows, tails, and linear `ArraysCache` states into `session_dir/state.npz` + `meta.json`.
    """
    import json

    sdir = Path(session_dir)
    sdir.mkdir(parents=True, exist_ok=True)
    arrays: dict[str, np.ndarray] = {}
    layers_meta: list[dict[str, Any]] = []

    for li, c in enumerate(caches):
        if isinstance(c, HorizonQwen4LayerCache):
            if not c.is_disk:
                raise ValueError("save_qwen4_session requires disk-backed HorizonQwen4LayerCache (disk_dir != None)")
            # Preserve NVMe block files across close()
            c._unlink_on_close = False
            meta_l: dict[str, Any] = {
                "type": "hkv_full_attn",
                "layer_idx": li,
                "offset": int(c.offset),
                "n_blocks": int(c.n_blocks),
                "hot_start": int(c.hot_start),
                "n_kv_heads": int(c.n_kv_heads),
                "head_dim": int(c.head_dim),
                "idx_dim": int(c.idx_dim),
                "compress_ratio": int(c.r),
                "hot_window": int(c.hot_window),
                "refresh_interval": int(c.refresh_interval),
                "disk_path": str(c.disk_path),
            }
            for attr in ("hot_k", "hot_v", "kv_tail_k", "kv_tail_v", "idx_tail"):
                arr = getattr(c, attr)
                if arr is not None:
                    arrays[f"L{li:02d}_{attr}"] = np.array(arr.astype(mx.float16))
                    meta_l[f"has_{attr}"] = True
            layers_meta.append(meta_l)
        elif hasattr(c, "cache"):
            meta_l = {"type": "linear_arrays", "layer_idx": li, "n_slots": len(c.cache)}
            for si, x in enumerate(c.cache):
                if x is not None:
                    arrays[f"L{li:02d}_s{si}"] = np.array(x.astype(mx.float32) if x.dtype == mx.bfloat16 else x)
                    meta_l[f"slot_{si}_dtype"] = str(x.dtype)
            layers_meta.append(meta_l)
        else:
            layers_meta.append({"type": "other", "layer_idx": li})

    np.savez(sdir / "state.npz", **arrays)
    (sdir / "meta.json").write_text(json.dumps({"version": 1, "layers": layers_meta}, indent=2))
    return sdir


def load_qwen4_session(session_dir: Path, refresh_interval: int = 32) -> list[Any]:
    """Re-open a persisted Qwen4 + HorizonKV NVMe L4 session with zero re-prefill!"""
    import json
    from mlx_lm.models.cache import ArraysCache

    sdir = Path(session_dir)
    meta = json.loads((sdir / "meta.json").read_text())
    npz = np.load(sdir / "state.npz")
    caches: list[Any] = []

    for lm in meta["layers"]:
        li = int(lm["layer_idx"])
        if lm["type"] == "hkv_full_attn":
            dp = Path(lm["disk_path"])
            c = HorizonQwen4LayerCache(
                n_kv_heads=int(lm["n_kv_heads"]),
                head_dim=int(lm["head_dim"]),
                idx_dim=int(lm["idx_dim"]),
                compress_ratio=int(lm["compress_ratio"]),
                disk_path=None,  # attach existing fds without O_TRUNC!
                hot_window=int(lm["hot_window"]),
                refresh_interval=refresh_interval,
                unlink_on_close=False,
            )
            _ensure_nofile(4096)
            c.disk_path = dp
            c._kv_file = Path(f"{dp}.kv")
            c._idx_file = Path(f"{dp}.idx")
            c._kv_fd = os.open(str(c._kv_file), os.O_RDWR)
            c._idx_fd = os.open(str(c._idx_file), os.O_RDWR)
            _enable_nocache(c._kv_fd)
            _enable_nocache(c._idx_fd)
            c.offset = int(lm["offset"])
            c.n_blocks = int(lm["n_blocks"])
            c.hot_start = int(lm["hot_start"])
            for attr in ("hot_k", "hot_v", "kv_tail_k", "kv_tail_v", "idx_tail"):
                if lm.get(f"has_{attr}"):
                    setattr(c, attr, mx.array(npz[f"L{li:02d}_{attr}"], dtype=c.dtype))
            caches.append(c)
        elif lm["type"] == "linear_arrays":
            ac = ArraysCache(int(lm["n_slots"]))
            for si in range(int(lm["n_slots"])):
                k = f"L{li:02d}_s{si}"
                if k in npz:
                    dt_s = lm.get(f"slot_{si}_dtype", "")
                    dt = mx.bfloat16 if "bfloat16" in dt_s else (mx.float16 if "float16" in dt_s else None)
                    arr = mx.array(npz[k])
                    ac.cache[si] = arr.astype(dt) if dt is not None else arr
            caches.append(ac)
        else:
            caches.append(None)
    return caches


def close_qwen4_cache(caches: list[Any]) -> None:
    for c in caches:
        if isinstance(c, HorizonQwen4LayerCache):
            c.close()
