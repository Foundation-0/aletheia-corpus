"""Real-Time Geometric Monoid / Binary-Counter Folding for Flat (W + O(log T)) Inference.

Graduates the audited flat-inference real-time summarization architecture (matching
``llama.cpp-fold`` and Foundation Lean 4 modules ``FlatFoldRuntime``,
``NestedFoldComplexity``, ``FoldCoreVirtualMemoryLaws``, and
``FoldCoreGaugeCapitalBridge``) into a plug-and-play HuggingFace ``Cache`` and
context manager:

  * **Exact Sinks + Exact Sliding Window:** First ``sink_tokens`` and most recent
    ``exact_window`` tokens remain bit-exact in content (pre-RoPE) frame.
  * **Binary-Counter (LSM) Monoid Bins (``W + S + popcount(M) <= W + S + floor(log2 M) + 1``):**
    Every evicted token enters as a level-0 bin carrying strictly additive monoid
    moments ``(mass, sum_k, sum_v, sum_pos)`` (plus optional C3-L 2nd-moment cumulants
    ``sum_k2, sum_kv, sum_kkT``). Equal-level adjacent bins merge in O(1) via
    elementwise addition — zero refitting, flat memory & compute as T grows.
  * **Exact Softmax Log-Mass Readout (+ Optional C3-L Mass-Gated Curvature):**
    Live summary bins attend directly via their mean key (rotated to representative
    position ``p_bar = sum_pos / mass``) with exact mass-preserving ``+ log(mass)``
    logit bias (exact on uniform blocks by Lean Theorem
    ``monoid_fold_unfold_conservation_and_block_deriv``). Optional ``rung="c3l-gated"``
    adds mass-gated diagonal 2nd-moment Laplace curvature ``0.5 * s^2 * q_tilde^T Sigma q_tilde``
    (computed in content frame via exact conjugate RoPE ``invert_rope``) and optional
    first-order value correction.
  * **Hybrid Flat + Exact Monoid-Inverse Unfold (Zero Double-Counting):**
    When ``retain_evicted=True``, evicted rows are mirrored to a compact CPU store.
    Rows unfolded manually or via query-triggered IR matching (``auto_unfold_k > 0``)
    are subtracted from their owning bin's moments (monoid inverse) so total conserved
    mass always equals ``total_tokens``, and refolding restores the exact bin state
    (SHA-256 ``folded_state_hash()`` round-trip).
"""

from __future__ import annotations

from dataclasses import dataclass, asdict
import hashlib
import math
import struct
import types
from typing import Any, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F
from transformers.cache_utils import Cache, CacheLayerMixin

from coherence_llm.memory.rope import apply_rope, invert_rope, rope_cos_sin
from coherence_llm.model_adapter import (
    compute_rope_ir_mask,
    extract_inv_freq,
    get_attention_module,
    get_transformer_layers,
    inspect_model,
)


@dataclass
class MonoidFoldConfig:
    """Configuration for real-time binary-counter monoid folding (W + O(log T))."""

    sink_tokens: int = 4
    exact_window: int = 256
    rung: str = "floor"  # "floor" | "c3l" | "c3l-gated" | "c3l-full"
    laplace_gate: str = "auto"  # "auto" | "none" | "mass" | "center" | "mass+center" | "mag"
    gate_mass_thresh: float = 0.01
    gate_mag_thresh: float = 0.0
    value_corr: bool = False
    retain_evicted: bool = False
    auto_unfold_k: int = 0  # > 0 enables automatic IR-matched span unfold when retain_evicted=True
    unfold_span: int = 4    # half-width around matched token when auto-unfolding
    unfold_cap: int = 64
    unfold_ttl: int = 32
    unfold_use_thresh: float = 0.02
    ir_block_size: int = 32
    global_layers_only: bool = True

    def __post_init__(self) -> None:
        if self.rung not in ("floor", "c3l", "c3l-gated", "c3l-full"):
            raise ValueError(f"Unsupported rung: {self.rung!r}")
        if self.laplace_gate == "auto":
            self.laplace_gate = "mass" if self.rung == "c3l-gated" else "none"
        if self.laplace_gate not in ("none", "mass", "center", "mass+center", "mag"):
            raise ValueError(f"Unsupported laplace_gate: {self.laplace_gate!r}")
        if self.exact_window < 1:
            raise ValueError(f"exact_window must be >= 1, got {self.exact_window}")
        if self.sink_tokens < 0:
            raise ValueError(f"sink_tokens must be >= 0, got {self.sink_tokens}")
        if self.auto_unfold_k > 0:
            self.retain_evicted = True

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class MonoidBin:
    """Single octave-aged additive monoid summary bin covering a contiguous position span."""

    level: int
    mass: int
    sum_k: torch.Tensor               # [B, n_kv, d_h] float32 (content frame)
    sum_v: torch.Tensor               # [B, n_kv, d_h] float32
    sum_pos: float
    pos_lo: float
    pos_hi: float
    sum_k2: torch.Tensor | None = None    # [B, n_kv, d_h] float32
    sum_kv: torch.Tensor | None = None    # [B, n_kv, d_h] float32
    sum_kkT: torch.Tensor | None = None   # [B, n_kv, d_h, d_h] float32
    topology_revision: int = 0

    def merge_(self, younger: "MonoidBin") -> None:
        """O(1) associative monoid merge of two equal-level adjacent bins."""
        if self.level != younger.level:
            raise ValueError(f"Cannot merge bins of different levels ({self.level} vs {younger.level})")
        self.mass += younger.mass
        self.sum_k = self.sum_k + younger.sum_k
        self.sum_v = self.sum_v + younger.sum_v
        self.sum_pos += younger.sum_pos
        self.pos_lo = min(self.pos_lo, younger.pos_lo)
        self.pos_hi = max(self.pos_hi, younger.pos_hi)
        if self.sum_k2 is not None and younger.sum_k2 is not None:
            self.sum_k2 = self.sum_k2 + younger.sum_k2
        if self.sum_kv is not None and younger.sum_kv is not None:
            self.sum_kv = self.sum_kv + younger.sum_kv
        if self.sum_kkT is not None and younger.sum_kkT is not None:
            self.sum_kkT = self.sum_kkT + younger.sum_kkT
        self.level += 1
        self.topology_revision += 1


@dataclass
class _BinSnapshot:
    level: int
    topology_revision: int
    mass: int
    sum_k: torch.Tensor
    sum_v: torch.Tensor
    sum_pos: float
    pos_lo: float
    pos_hi: float
    sum_k2: torch.Tensor | None
    sum_kv: torch.Tensor | None
    sum_kkT: torch.Tensor | None


@dataclass
class _StrictSurgeryJournal:
    bins: list[tuple[MonoidBin, _BinSnapshot]]
    unf_pos: torch.Tensor


class MonoidFoldLayer(CacheLayerMixin):
    """Per-layer binary-counter monoid folding KV state (compatible with HF CacheLayerMixin)."""

    is_sliding = False

    def __init__(
        self,
        *,
        layer_idx: int,
        head_dim: int,
        config: MonoidFoldConfig,
        inv_freq: torch.Tensor | None = None,
        is_global: bool = True,
    ) -> None:
        super().__init__()
        self.layer_idx = int(layer_idx)
        self.head_dim = int(head_dim)
        self.config = config
        self.inv_freq = inv_freq.detach().float().clone() if inv_freq is not None else None
        self.is_global = bool(is_global)
        self.ir_mask = compute_rope_ir_mask(self.inv_freq, self.head_dim, block_size=config.ir_block_size)
        self.reset()

    def lazy_initialization(self, key_states: torch.Tensor) -> None:
        self.dtype = key_states.dtype
        self.device = key_states.device
        self.is_initialized = True

    def reset(self) -> None:
        self.is_initialized = False
        self.dtype = torch.float32
        self.device = torch.device("cpu")
        self.total_tokens: int = 0
        self.evicted_tokens: int = 0

        # Exact attention sinks [B, n_kv, S, d_h] (content frame)
        self.k_sink_pre: torch.Tensor | None = None
        self.v_sink: torch.Tensor | None = None
        self.pos_sink: torch.Tensor | None = None

        # Exact sliding window [B, n_kv, W, d_h] (content frame)
        self.k_win_pre: torch.Tensor | None = None
        self.v_win: torch.Tensor | None = None
        self.pos_win: torch.Tensor | None = None

        # Binary-counter octave-aged summary bins (oldest -> newest)
        self.bins: list[MonoidBin] = []

        # Retained evicted rows (optional CPU cold mirror for hybrid unfold)
        self._ret_k: list[torch.Tensor] = []    # [B, n_kv, m, d_h] float16 cpu
        self._ret_v: list[torch.Tensor] = []    # [B, n_kv, m, d_h] float16 cpu
        self._ret_pos: list[torch.Tensor] = []  # [m] float32 cpu
        self._ret_cat: tuple[torch.Tensor, torch.Tensor, torch.Tensor] | None = None

        # Currently unfolded exact rows (subtracted from their owning bin moments)
        self.unf_k_pre: torch.Tensor | None = None  # [B, n_kv, U, d_h]
        self.unf_v: torch.Tensor | None = None      # [B, n_kv, U, d_h]
        self.unf_pos: torch.Tensor | None = None    # [U] float32
        self.unf_last_used: list[float] = []
        self._strict_journal: _StrictSurgeryJournal | None = None

    # ---- HF CacheLayerMixin interface -------------------------------------
    def get_seq_length(self) -> int:
        return self.total_tokens

    def get_max_cache_shape(self) -> int:
        return -1

    def get_max_length(self) -> int | None:
        return None

    def get_mask_sizes(self, cache_position: torch.Tensor | int) -> tuple[int, int]:
        q_len = int(cache_position) if isinstance(cache_position, int) else int(cache_position.shape[0])
        return self.n_live_entries + q_len, 0

    @property
    def n_sinks(self) -> int:
        return 0 if self.k_sink_pre is None else int(self.k_sink_pre.shape[2])

    @property
    def n_window(self) -> int:
        return 0 if self.k_win_pre is None else int(self.k_win_pre.shape[2])

    @property
    def n_unfolded(self) -> int:
        return 0 if self.unf_pos is None else int(self.unf_pos.shape[0])

    @property
    def n_live_bins(self) -> int:
        return sum(1 for b in self.bins if b.mass > 0)

    @property
    def n_live_entries(self) -> int:
        return self.n_sinks + self.n_window + self.n_unfolded + self.n_live_bins

    @property
    def conserved_mass(self) -> int:
        return self.n_sinks + self.n_window + self.n_unfolded + sum(b.mass for b in self.bins)

    @property
    def n_retained(self) -> int:
        return sum(int(p.shape[0]) for p in self._ret_pos)

    def retained_rows(self) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor] | None:
        if not self._ret_pos:
            return None
        if self._ret_cat is None or int(self._ret_cat[2].shape[0]) != self.n_retained:
            self._ret_cat = (
                torch.cat(self._ret_k, dim=2),
                torch.cat(self._ret_v, dim=2),
                torch.cat(self._ret_pos, dim=0),
            )
        return self._ret_cat

    # ---- binary-counter monoid fold ---------------------------------------
    def _push_bin(
        self,
        *,
        k0: torch.Tensor,
        v0: torch.Tensor,
        p0: float,
    ) -> None:
        kf = k0.detach().float()
        vf = v0.detach().float()
        sum_k2 = sum_kv = sum_kkT = None
        if self.config.rung != "floor":
            sum_k2 = kf * kf
            sum_kv = kf * vf
            if self.config.rung == "c3l-full":
                sum_kkT = torch.einsum("bhd,bhe->bhde", kf, kf)
        b = MonoidBin(
            level=0,
            mass=1,
            sum_k=kf,
            sum_v=vf,
            sum_pos=p0,
            pos_lo=p0,
            pos_hi=p0,
            sum_k2=sum_k2,
            sum_kv=sum_kv,
            sum_kkT=sum_kkT,
        )
        self.bins.append(b)
        while len(self.bins) >= 2 and self.bins[-1].level == self.bins[-2].level:
            younger = self.bins.pop()
            self.bins[-1].merge_(younger)

    def _drain_window_overflow(self) -> None:
        if self.k_win_pre is None or self.v_win is None or self.pos_win is None:
            return
        n_over = int(self.k_win_pre.shape[2]) - self.config.exact_window
        if n_over <= 0:
            return

        if self.config.retain_evicted:
            self._ret_k.append(self.k_win_pre[:, :, :n_over, :].detach().to("cpu", dtype=torch.float16).contiguous())
            self._ret_v.append(self.v_win[:, :, :n_over, :].detach().to("cpu", dtype=torch.float16).contiguous())
            self._ret_pos.append(self.pos_win[:n_over].detach().to("cpu", dtype=torch.float32).contiguous())
            self._ret_cat = None

        for i in range(n_over):
            self._push_bin(
                k0=self.k_win_pre[:, :, i, :],
                v0=self.v_win[:, :, i, :],
                p0=float(self.pos_win[i].item()),
            )
        self.evicted_tokens += n_over
        self.k_win_pre = self.k_win_pre[:, :, n_over:, :].contiguous()
        self.v_win = self.v_win[:, :, n_over:, :].contiguous()
        self.pos_win = self.pos_win[n_over:].contiguous()

    def append_tokens(
        self,
        k_pre: torch.Tensor,
        v_raw: torch.Tensor,
        *,
        positions: torch.Tensor | None = None,
    ) -> None:
        """Append content-frame ``k_pre, v_raw`` of shape ``[B, n_kv, L, d_h]``."""
        if not self.is_initialized:
            self.lazy_initialization(k_pre)
        dev = k_pre.device
        L_new = int(k_pre.shape[2])
        if positions is None:
            pos = torch.arange(self.total_tokens, self.total_tokens + L_new, device=dev, dtype=torch.float32)
        else:
            pos = positions.detach().to(device=dev, dtype=torch.float32).reshape(-1)
            if int(pos.numel()) != L_new:
                pos = torch.arange(self.total_tokens, self.total_tokens + L_new, device=dev, dtype=torch.float32)

        S = self.config.sink_tokens
        cur_s = self.n_sinks
        rem = 0
        if cur_s < S:
            take = min(S - cur_s, L_new)
            ks, vs, ps = k_pre[:, :, :take, :], v_raw[:, :, :take, :], pos[:take]
            if self.k_sink_pre is None:
                self.k_sink_pre, self.v_sink, self.pos_sink = ks, vs, ps
            else:
                assert self.v_sink is not None and self.pos_sink is not None
                self.k_sink_pre = torch.cat([self.k_sink_pre, ks], dim=2)
                self.v_sink = torch.cat([self.v_sink, vs], dim=2)
                self.pos_sink = torch.cat([self.pos_sink, ps], dim=0)
            rem = take

        if rem < L_new:
            kw, vw, pw = k_pre[:, :, rem:, :], v_raw[:, :, rem:, :], pos[rem:]
            if self.k_win_pre is None:
                self.k_win_pre, self.v_win, self.pos_win = kw, vw, pw
            else:
                assert self.v_win is not None and self.pos_win is not None
                self.k_win_pre = torch.cat([self.k_win_pre, kw], dim=2)
                self.v_win = torch.cat([self.v_win, vw], dim=2)
                self.pos_win = torch.cat([self.pos_win, pw], dim=0)

        self.total_tokens += L_new
        if self.is_global and self._strict_journal is None:
            self._drain_window_overflow()

    # ---- strict monoid-inverse unfold / refold ----------------------------
    @staticmethod
    def _capture_snapshot(b: MonoidBin) -> _BinSnapshot:
        return _BinSnapshot(
            level=b.level,
            topology_revision=b.topology_revision,
            mass=b.mass,
            sum_k=b.sum_k.clone(),
            sum_v=b.sum_v.clone(),
            sum_pos=b.sum_pos,
            pos_lo=b.pos_lo,
            pos_hi=b.pos_hi,
            sum_k2=None if b.sum_k2 is None else b.sum_k2.clone(),
            sum_kv=None if b.sum_kv is None else b.sum_kv.clone(),
            sum_kkT=None if b.sum_kkT is None else b.sum_kkT.clone(),
        )

    @staticmethod
    def _restore_snapshot(b: MonoidBin, snap: _BinSnapshot) -> None:
        b.level = snap.level
        b.topology_revision = snap.topology_revision
        b.mass = snap.mass
        b.sum_k = snap.sum_k.clone()
        b.sum_v = snap.sum_v.clone()
        b.sum_pos = snap.sum_pos
        b.pos_lo = snap.pos_lo
        b.pos_hi = snap.pos_hi
        b.sum_k2 = None if snap.sum_k2 is None else snap.sum_k2.clone()
        b.sum_kv = None if snap.sum_kv is None else snap.sum_kv.clone()
        b.sum_kkT = None if snap.sum_kkT is None else snap.sum_kkT.clone()

    def _bin_containing(self, pos: float, *, sign: float) -> MonoidBin | None:
        for b in self.bins:
            if (b.pos_lo - 0.25) <= pos <= (b.pos_hi + 0.25) and (sign > 0.0 or b.mass > 0):
                return b
        return None

    @staticmethod
    def _apply_row_surgery(b: MonoidBin, k_row: torch.Tensor, v_row: torch.Tensor, pos: float, sign: float) -> None:
        kf = k_row.detach().float()
        vf = v_row.detach().float()
        b.mass += int(sign)
        b.sum_k = b.sum_k + sign * kf
        b.sum_v = b.sum_v + sign * vf
        b.sum_pos += sign * pos
        if b.sum_k2 is not None:
            b.sum_k2 = b.sum_k2 + sign * (kf * kf)
        if b.sum_kv is not None:
            b.sum_kv = b.sum_kv + sign * (kf * vf)
        if b.sum_kkT is not None:
            b.sum_kkT = b.sum_kkT + sign * torch.einsum("bhd,bhe->bhde", kf, kf)

    def unfold_retained_indices(
        self,
        retained_indices: Sequence[int],
        *,
        q_pos: float | None = None,
        strict: bool = False,
    ) -> int:
        """Re-upload retained exact rows by index and subtract them from their owning bin (no double-count)."""
        ret = self.retained_rows()
        if ret is None or not retained_indices:
            return 0
        if strict and (self._strict_journal is not None or self.unf_pos is not None):
            raise RuntimeError("Strict unfold requires an empty unfolded set and no active strict journal.")

        rk, rv, rpos = ret
        n_ret = int(rpos.shape[0])
        stamp = float(self.total_tokens if q_pos is None else q_pos)
        dev = self.device
        dt = self.dtype

        uniq_idx = sorted(set(int(i) for i in retained_indices if 0 <= int(i) < n_ret))
        if not uniq_idx:
            return 0

        # Preflight all target bins before mutating state
        plan: list[tuple[int, float, MonoidBin]] = []
        planned_per_bin: dict[int, int] = {}
        refresh_slots: list[int] = []
        for idx in uniq_idx:
            p = float(rpos[idx].item())
            if self.unf_pos is not None:
                hit = (self.unf_pos - p).abs() < 0.25
                if bool(hit.any()):
                    refresh_slots.append(int(torch.nonzero(hit, as_tuple=False)[0].item()))
                    continue
            b = self._bin_containing(p, sign=-1.0)
            if b is None:
                raise ValueError(f"Cannot unfold position {p}: no live bin owns it.")
            planned_per_bin[id(b)] = planned_per_bin.get(id(b), 0) + 1
            if planned_per_bin[id(b)] > b.mass:
                raise ValueError(f"Unfold request exceeds live mass in bin [{b.pos_lo}, {b.pos_hi}].")
            plan.append((idx, p, b))

        if strict and self.n_unfolded + len(plan) > self.config.unfold_cap:
            raise ValueError(f"Strict unfold ({len(plan)}) exceeds unfold_cap ({self.config.unfold_cap}).")

        snaps: list[tuple[MonoidBin, _BinSnapshot]] = []
        if strict:
            seen: set[int] = set()
            for _, _, b in plan:
                if id(b) not in seen:
                    snaps.append((b, self._capture_snapshot(b)))
                    seen.add(id(b))

        for slot in refresh_slots:
            self.unf_last_used[slot] = stamp

        added = 0
        for idx, p, b in plan:
            if not strict and self.n_unfolded >= self.config.unfold_cap:
                oldest = min(range(len(self.unf_last_used)), key=lambda i: self.unf_last_used[i])
                self.refold_indices([oldest])
            k_row = rk[:, :, idx, :].to(device=dev, dtype=dt)
            v_row = rv[:, :, idx, :].to(device=dev, dtype=dt)
            self._apply_row_surgery(b, k_row, v_row, p, sign=-1.0)
            p_t = torch.tensor([p], device=dev, dtype=torch.float32)
            if self.unf_k_pre is None:
                self.unf_k_pre = k_row.unsqueeze(2)
                self.unf_v = v_row.unsqueeze(2)
                self.unf_pos = p_t
            else:
                assert self.unf_v is not None and self.unf_pos is not None
                self.unf_k_pre = torch.cat([self.unf_k_pre, k_row.unsqueeze(2)], dim=2)
                self.unf_v = torch.cat([self.unf_v, v_row.unsqueeze(2)], dim=2)
                self.unf_pos = torch.cat([self.unf_pos, p_t], dim=0)
            self.unf_last_used.append(stamp)
            added += 1

        if strict and added > 0:
            assert self.unf_pos is not None
            self._strict_journal = _StrictSurgeryJournal(bins=snaps, unf_pos=self.unf_pos.clone())
        return added

    def refold_indices(self, indices: Sequence[int]) -> int:
        if self.unf_pos is None or self.unf_k_pre is None or self.unf_v is None or not indices:
            return 0
        n_u = int(self.unf_pos.shape[0])
        sel = sorted(set(int(i) for i in indices if 0 <= int(i) < n_u))
        if not sel:
            return 0

        if self._strict_journal is not None:
            if len(sel) != n_u:
                raise RuntimeError("Strict surgery transaction must be refolded via refold_all().")
            for b, snap in self._strict_journal.bins:
                self._restore_snapshot(b, snap)
            self._strict_journal = None
            self.unf_k_pre = self.unf_v = self.unf_pos = None
            self.unf_last_used = []
            self._drain_window_overflow()
            return n_u

        for i in sel:
            p = float(self.unf_pos[i].item())
            b = self._bin_containing(p, sign=+1.0)
            if b is None:
                raise ValueError(f"Cannot refold position {p}: no static bin span owns it.")
            self._apply_row_surgery(b, self.unf_k_pre[:, :, i, :], self.unf_v[:, :, i, :], p, sign=+1.0)

        sel_set = set(sel)
        keep = [i for i in range(n_u) if i not in sel_set]
        if keep:
            ki = torch.tensor(keep, device=self.device, dtype=torch.long)
            self.unf_k_pre = self.unf_k_pre[:, :, ki, :]
            self.unf_v = self.unf_v[:, :, ki, :]
            self.unf_pos = self.unf_pos[ki]
            self.unf_last_used = [self.unf_last_used[i] for i in keep]
        else:
            self.unf_k_pre = self.unf_v = self.unf_pos = None
            self.unf_last_used = []
        return len(sel)

    def refold_all(self) -> int:
        if self.unf_pos is None:
            return 0
        return self.refold_indices(list(range(int(self.unf_pos.shape[0]))))

    def _auto_unfold_for_query(self, q_pre: torch.Tensor, q_pos: float) -> None:
        """Query-triggered clean IR content-frame selection over retained evicted rows."""
        k_req = int(self.config.auto_unfold_k)
        if k_req <= 0 or not self.config.retain_evicted or self._strict_journal is not None:
            return
        ret = self.retained_rows()
        if ret is None:
            return
        rk, _, rpos = ret
        n_ret = int(rpos.shape[0])
        if n_ret == 0:
            return

        # Clean IR content-frame score (immune to UV rotary phase noise)
        ir_m = self.ir_mask.to(device="cpu", dtype=torch.bool)
        # q_pre: [B, n_q, L_q, d_h] -> use last query in batch 0, group-max across GQA heads
        n_q = int(q_pre.shape[1])
        n_kv = int(rk.shape[1])
        n_g = max(1, n_q // n_kv)
        q_ir = q_pre[0, :, -1, :].detach().float().cpu()[:, ir_m]  # [n_q, d_ir]
        q_ir = F.normalize(q_ir, dim=-1, eps=1e-6).view(n_kv, n_g, -1)
        k_ir = F.normalize(rk[0, :, :, ir_m].float(), dim=-1, eps=1e-6)  # [n_kv, n_ret, d_ir]
        scores = torch.einsum("hgd,hnd->hgn", q_ir, k_ir).amax(dim=(0, 1))  # [n_ret]

        top_centers = torch.topk(scores, k=min(k_req, n_ret)).indices.tolist()
        span = int(self.config.unfold_span)
        chosen: list[int] = []
        for c in top_centers:
            lo = max(0, c - span)
            hi = min(n_ret, c + span + 1)
            chosen.extend(range(lo, hi))
        if chosen:
            self.unfold_retained_indices(chosen[: self.config.unfold_cap], q_pos=q_pos, strict=False)

    # ---- exact SHA-256 receipt of mutable folded state --------------------
    @staticmethod
    def _hash_tensor(h: "hashlib._Hash", t: torch.Tensor | None) -> None:
        if t is None:
            h.update(b"\x00")
            return
        h.update(b"\x01")
        v = t.detach().contiguous().cpu()
        dt_b = str(v.dtype).encode("ascii")
        h.update(struct.pack("<I", len(dt_b)))
        h.update(dt_b)
        h.update(struct.pack("<I", v.ndim))
        for s in v.shape:
            h.update(struct.pack("<q", int(s)))
        raw = v.view(torch.uint8).numpy().tobytes(order="C")
        h.update(struct.pack("<Q", len(raw)))
        h.update(raw)

    def folded_state_hash(self) -> str:
        """Exact SHA-256 digest of all mutable exact + binary-counter bin state."""
        h = hashlib.sha256()
        h.update(b"coherence-monoid-fold-v1")
        h.update(struct.pack("<qqq", self.total_tokens, self.evicted_tokens, len(self.bins)))
        self._hash_tensor(h, self.k_sink_pre)
        self._hash_tensor(h, self.v_sink)
        self._hash_tensor(h, self.k_win_pre)
        self._hash_tensor(h, self.v_win)
        self._hash_tensor(h, self.unf_k_pre)
        self._hash_tensor(h, self.unf_v)
        for b in self.bins:
            h.update(struct.pack("<qqqddd", b.level, b.topology_revision, b.mass, b.sum_pos, b.pos_lo, b.pos_hi))
            self._hash_tensor(h, b.sum_k)
            self._hash_tensor(h, b.sum_v)
            self._hash_tensor(h, b.sum_k2)
            self._hash_tensor(h, b.sum_kv)
            self._hash_tensor(h, b.sum_kkT)
        return h.hexdigest()

    # ---- attention readout (exact window + live O(log T) summary bins) ----
    def _gate_laplace(
        self,
        lap: torch.Tensor,     # [B, n_q, L_q, N_b]
        logits_all: torch.Tensor,  # [B, n_q, L_q, N_tot]
        n_exact_total: int,
        mass: torch.Tensor,    # [N_b]
    ) -> torch.Tensor:
        gate = self.config.laplace_gate
        if gate == "none":
            return lap
        if gate == "mag":
            return torch.where(lap > self.config.gate_mag_thresh, lap, torch.zeros_like(lap))
        do_mass = gate in ("mass", "mass+center")
        do_center = gate in ("center", "mass+center")
        keep = torch.ones_like(lap)
        if do_mass:
            w0 = F.softmax(logits_all, dim=-1)
            share = w0[..., n_exact_total:]
            keep = (share > self.config.gate_mass_thresh).to(lap.dtype)
            lap = lap * keep
        if do_center:
            m_b = mass.view(1, 1, 1, -1)
            wm = keep * m_b
            denom = wm.sum(dim=-1, keepdim=True).clamp_min(1e-9)
            mean_lap = (lap * m_b).sum(dim=-1, keepdim=True) / denom
            lap = (lap - mean_lap) * keep
        return lap

    def attend_chunk(
        self,
        q_lab: torch.Tensor,   # [B, n_q, L_q, d_h]
        q_pre: torch.Tensor,   # [B, n_q, L_q, d_h]
        k_new_pre: torch.Tensor,  # [B, n_kv, L_q, d_h]
        v_new: torch.Tensor,   # [B, n_kv, L_q, d_h]
        pos_new: torch.Tensor, # [L_q] float32
        *,
        scaling: float,
    ) -> torch.Tensor:
        """Causal attention over ``[prior_exact | unfolded | new_chunk | live_O(log T)_bins]``.

        All prior exact rows, unfolded rows, and summary bins strictly precede ``pos_new``.
        """
        B_batch, n_q, L_q, d_h = q_lab.shape
        n_kv = int(k_new_pre.shape[1])
        n_g = max(1, n_q // n_kv)
        dev, dt = q_lab.device, q_lab.dtype

        if self.config.auto_unfold_k > 0 and self.n_retained > 0:
            self._auto_unfold_for_query(q_pre, float(pos_new[-1].item()))

        # 1. Assemble exact entries: [sinks | exact_window | unfolded | new_chunk]
        ex_k_parts: list[torch.Tensor] = []
        ex_v_parts: list[torch.Tensor] = []
        ex_p_parts: list[torch.Tensor] = []
        if self.k_sink_pre is not None and self.v_sink is not None and self.pos_sink is not None:
            ex_k_parts.append(self.k_sink_pre)
            ex_v_parts.append(self.v_sink)
            ex_p_parts.append(self.pos_sink)
        if self.k_win_pre is not None and self.v_win is not None and self.pos_win is not None:
            ex_k_parts.append(self.k_win_pre)
            ex_v_parts.append(self.v_win)
            ex_p_parts.append(self.pos_win)
        if self.unf_k_pre is not None and self.unf_v is not None and self.unf_pos is not None:
            ex_k_parts.append(self.unf_k_pre)
            ex_v_parts.append(self.unf_v)
            ex_p_parts.append(self.unf_pos)
        n_prior_exact = sum(int(p.shape[0]) for p in ex_p_parts)

        ex_k_parts.append(k_new_pre)
        ex_v_parts.append(v_new)
        ex_p_parts.append(pos_new)

        k_ex_pre = torch.cat(ex_k_parts, dim=2).float()
        v_ex = torch.cat(ex_v_parts, dim=2).float()
        p_ex = torch.cat(ex_p_parts, dim=0).to(device=dev, dtype=torch.float32)
        n_exact_total = int(p_ex.shape[0])

        # 2. Assemble live binary-counter summary bins (mass > 0)
        live_bins = [b for b in self.bins if b.mass > 0]
        n_bins = len(live_bins)
        if n_bins > 0:
            mass_t = torch.tensor([float(b.mass) for b in live_bins], device=dev, dtype=torch.float32)
            mean_k_b = torch.stack([b.sum_k.to(dev) for b in live_bins], dim=2) / mass_t.view(1, 1, n_bins, 1)
            mean_v_b = torch.stack([b.sum_v.to(dev) for b in live_bins], dim=2) / mass_t.view(1, 1, n_bins, 1)
            rep_pos_b = torch.tensor([b.sum_pos / b.mass for b in live_bins], device=dev, dtype=torch.float32)
            log_mass_b = torch.log(mass_t)

            k_all_pre = torch.cat([k_ex_pre, mean_k_b], dim=2)
            v_all = torch.cat([v_ex, mean_v_b], dim=2)
            p_all = torch.cat([p_ex, rep_pos_b], dim=0)
        else:
            k_all_pre = k_ex_pre
            v_all = v_ex
            p_all = p_ex
            mass_t = rep_pos_b = log_mass_b = None

        # 3. Rotate content-frame keys to their lab positions (handles full & partial RoPE)
        if self.inv_freq is not None:
            cos_all, sin_all = rope_cos_sin(self.inv_freq.to(dev), p_all)
            rot_d = int(cos_all.shape[-1])
            k_all_lab = apply_rope(
                k_all_pre,
                cos_all.view(1, 1, p_all.shape[0], rot_d),
                sin_all.view(1, 1, p_all.shape[0], rot_d),
            )
        else:
            k_all_lab = k_all_pre

        if n_g > 1:
            k_all_lab = k_all_lab.repeat_interleave(n_g, dim=1)
            v_all = v_all.repeat_interleave(n_g, dim=1)

        logits = torch.matmul(q_lab.float(), k_all_lab.transpose(-2, -1)) * scaling  # [B, n_q, L_q, N_tot]

        # Exact causal mask within the new chunk [n_prior_exact : n_exact_total]
        if L_q > 1:
            causal = torch.triu(
                torch.full((L_q, L_q), float("-inf"), device=dev, dtype=torch.float32),
                diagonal=1,
            )
            logits[:, :, :, n_prior_exact:n_exact_total] = logits[:, :, :, n_prior_exact:n_exact_total] + causal

        # Exact softmax mass-preserving +log(mass) bias on summary bins
        if n_bins > 0:
            assert log_mass_b is not None and mass_t is not None and rep_pos_b is not None
            logits[:, :, :, n_exact_total:] = logits[:, :, :, n_exact_total:] + log_mass_b.view(1, 1, 1, n_bins)

            # Optional C3-L second-moment Laplace curvature (+ optional value) correction
            if self.config.rung != "floor":
                if self.inv_freq is not None:
                    cos_b, sin_b = rope_cos_sin(self.inv_freq.to(dev), rep_pos_b)
                    rot_d = int(cos_b.shape[-1])
                    # Unrope each query at each bin's rep_pos: q_tilde [B, n_q, L_q, N_b, d_h]
                    q_exp = q_lab.float().unsqueeze(3).expand(B_batch, n_q, L_q, n_bins, d_h)
                    q_t = invert_rope(
                        q_exp,
                        cos_b.view(1, 1, 1, n_bins, rot_d),
                        sin_b.view(1, 1, 1, n_bins, rot_d),
                    )
                else:
                    q_t = q_lab.float().unsqueeze(3).expand(B_batch, n_q, L_q, n_bins, d_h)

                if self.config.rung == "c3l-full":
                    m2 = torch.stack([b.sum_kkT.to(dev) for b in live_bins if b.sum_kkT is not None], dim=2) / mass_t.view(1, 1, n_bins, 1, 1)
                    sigma = m2 - torch.einsum("bhnd,bhne->bhnde", mean_k_b, mean_k_b)
                    sigma = 0.5 * (sigma + sigma.transpose(-1, -2))
                    if n_g > 1:
                        sigma = sigma.repeat_interleave(n_g, dim=1)
                    quad = torch.einsum("bhlnd,bhnde,bhlne->bhln", q_t, sigma, q_t)
                else:
                    m2 = torch.stack([b.sum_k2.to(dev) for b in live_bins if b.sum_k2 is not None], dim=2) / mass_t.view(1, 1, n_bins, 1)
                    sigma = (m2 - mean_k_b * mean_k_b).clamp_min(0.0)
                    if n_g > 1:
                        sigma = sigma.repeat_interleave(n_g, dim=1)
                    quad = (sigma.unsqueeze(2) * q_t * q_t).sum(dim=-1)

                lap = 0.5 * (scaling ** 2) * quad.clamp_min(0.0)
                lap = self._gate_laplace(lap, logits, n_exact_total, mass_t)
                logits[:, :, :, n_exact_total:] = logits[:, :, :, n_exact_total:] + lap

                if self.config.value_corr:
                    sum_kv = torch.stack([b.sum_kv.to(dev) for b in live_bins if b.sum_kv is not None], dim=2)
                    c_kv = sum_kv / mass_t.view(1, 1, n_bins, 1) - mean_k_b * mean_v_b
                    if n_g > 1:
                        c_kv = c_kv.repeat_interleave(n_g, dim=1)
                    dv = scaling * c_kv.unsqueeze(2) * q_t  # [B, n_q, L_q, N_b, d_h]
                    probs = F.softmax(logits, dim=-1)
                    out = torch.matmul(probs, v_all) + torch.einsum("bhln,bhlnd->bhld", probs[:, :, :, n_exact_total:], dv)
                    return out.to(dtype=dt)

        probs = F.softmax(logits, dim=-1)
        out = torch.matmul(probs, v_all)
        return out.to(dtype=dt)

    def update(
        self,
        key_states: torch.Tensor,
        value_states: torch.Tensor,
        cache_kwargs: dict[str, Any] | None = None,
        **kwargs: Any,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        """Standard HF CacheLayerMixin.update fallback (returns exact + bin mean K/V)."""
        dev = key_states.device
        L_new = int(key_states.shape[2])
        pos = torch.arange(self.total_tokens, self.total_tokens + L_new, device=dev, dtype=torch.float32)
        if self.inv_freq is not None:
            c, s = rope_cos_sin(self.inv_freq.to(dev), pos)
            rot_d = int(c.shape[-1])
            k_pre = invert_rope(key_states.float(), c.view(1, 1, L_new, rot_d), s.view(1, 1, L_new, rot_d)).to(key_states.dtype)
        else:
            k_pre = key_states
        self.append_tokens(k_pre, value_states, positions=pos)

        # Materialize current live entries for bare HF attention
        parts_k, parts_v, parts_p = [], [], []
        if self.k_sink_pre is not None and self.v_sink is not None and self.pos_sink is not None:
            parts_k.append(self.k_sink_pre.float())
            parts_v.append(self.v_sink.float())
            parts_p.append(self.pos_sink)
        if self.k_win_pre is not None and self.v_win is not None and self.pos_win is not None:
            parts_k.append(self.k_win_pre.float())
            parts_v.append(self.v_win.float())
            parts_p.append(self.pos_win)
        if self.unf_k_pre is not None and self.unf_v is not None and self.unf_pos is not None:
            parts_k.append(self.unf_k_pre.float())
            parts_v.append(self.unf_v.float())
            parts_p.append(self.unf_pos)
        live = [b for b in self.bins if b.mass > 0]
        if live:
            m = torch.tensor([float(b.mass) for b in live], device=dev, dtype=torch.float32)
            parts_k.append(torch.stack([b.sum_k.to(dev) for b in live], dim=2) / m.view(1, 1, -1, 1))
            parts_v.append(torch.stack([b.sum_v.to(dev) for b in live], dim=2) / m.view(1, 1, -1, 1))
            parts_p.append(torch.tensor([b.sum_pos / b.mass for b in live], device=dev, dtype=torch.float32))
        k_cat = torch.cat(parts_k, dim=2)
        v_cat = torch.cat(parts_v, dim=2).to(value_states.dtype)
        p_cat = torch.cat(parts_p, dim=0)
        if self.inv_freq is not None:
            c, s = rope_cos_sin(self.inv_freq.to(dev), p_cat)
            rot_d = int(c.shape[-1])
            k_cat = apply_rope(k_cat, c.view(1, 1, p_cat.shape[0], rot_d), s.view(1, 1, p_cat.shape[0], rot_d))
        return k_cat.to(key_states.dtype), v_cat


class MonoidFoldCache(Cache):
    """Multi-layer HuggingFace ``Cache`` implementing flat ``W + S + O(log T)`` real-time folding."""

    def __init__(
        self,
        *,
        num_layers: int,
        head_dim: int,
        config: MonoidFoldConfig | None = None,
        inv_freq: torch.Tensor | None = None,
        global_layer_indices: Sequence[int] | None = None,
    ) -> None:
        self.fold_config = config if config is not None else MonoidFoldConfig()
        self.head_dim = int(head_dim)
        self.inv_freq = inv_freq.detach().float().clone() if inv_freq is not None else None
        glob_set = set(global_layer_indices) if global_layer_indices is not None else set(range(num_layers))
        layers = [
            MonoidFoldLayer(
                layer_idx=li,
                head_dim=head_dim,
                config=self.fold_config,
                inv_freq=self.inv_freq,
                is_global=(li in glob_set) if self.fold_config.global_layers_only else True,
            )
            for li in range(num_layers)
        ]
        super().__init__(layers=layers)

    @classmethod
    def from_model(
        cls,
        model: nn.Module,
        config: MonoidFoldConfig | None = None,
        **kwargs: Any,
    ) -> "MonoidFoldCache":
        cfg = config if config is not None else MonoidFoldConfig(**kwargs)
        spec = inspect_model(model, block_size=cfg.ir_block_size)
        inv_freq = extract_inv_freq(model)
        return cls(
            num_layers=spec.num_layers,
            head_dim=spec.head_dim,
            config=cfg,
            inv_freq=inv_freq,
            global_layer_indices=spec.global_layer_indices,
        )

    def get_layer(self, layer_idx: int) -> MonoidFoldLayer:
        layer = self.layers[layer_idx]
        assert isinstance(layer, MonoidFoldLayer)
        return layer

    def refold_all(self) -> int:
        return sum(self.get_layer(i).refold_all() for i in range(len(self.layers)))

    def memory_stats(self) -> dict[str, Any]:
        glob_layers = [self.get_layer(i) for i in range(len(self.layers)) if self.get_layer(i).is_global]
        ref = glob_layers[0] if glob_layers else self.get_layer(0)
        seq_len = ref.total_tokens
        live_entries = ref.n_live_entries
        return {
            "seq_len": seq_len,
            "evicted_tokens": ref.evicted_tokens,
            "n_sinks": ref.n_sinks,
            "n_window": ref.n_window,
            "n_unfolded": ref.n_unfolded,
            "n_live_bins": ref.n_live_bins,
            "n_live_entries": live_entries,
            "conserved_mass": ref.conserved_mass,
            "slot_compression_ratio": (seq_len / max(live_entries, 1)) if seq_len > 0 else 1.0,
            "rung": self.fold_config.rung,
            "laplace_gate": self.fold_config.laplace_gate,
            "retain_evicted": self.fold_config.retain_evicted,
            "n_retained_per_layer": ref.n_retained,
        }


def _apply_norm_tensor(norm: nn.Module, x: torch.Tensor) -> torch.Tensor:
    """Apply either per-head QK-Norm (Qwen3/Gemma4: dim=d_h) or full-width QK-Norm (OLMo-2: dim=n_h*d_h)."""
    w = getattr(norm, "weight", None)
    if w is not None and w.ndim >= 1 and int(w.shape[-1]) != int(x.shape[-1]):
        B_sz, n_h, L_c, d_h = x.shape
        if int(w.shape[-1]) == n_h * d_h:
            return norm(x.transpose(1, 2).reshape(B_sz, L_c, n_h * d_h)).reshape(B_sz, L_c, n_h, d_h).transpose(1, 2)
    return norm(x)


def _apply_optional_qk_norm(attn: nn.Module, q: torch.Tensor, k: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    if hasattr(attn, "q_norm") and attn.q_norm is not None:
        q = _apply_norm_tensor(attn.q_norm, q)
    elif hasattr(attn, "q_layernorm") and attn.q_layernorm is not None:
        q = _apply_norm_tensor(attn.q_layernorm, q)
    if hasattr(attn, "k_norm") and attn.k_norm is not None:
        k = _apply_norm_tensor(attn.k_norm, k)
    elif hasattr(attn, "k_layernorm") and attn.k_layernorm is not None:
        k = _apply_norm_tensor(attn.k_layernorm, k)
    return q, k


def _make_monoid_attention_forward(
    orig_forward: Any,
    layer_idx: int,
    bound_cache: MonoidFoldCache | None,
):
    def monoid_forward(
        self: nn.Module,
        hidden_states: torch.Tensor,
        position_embeddings: tuple[torch.Tensor, torch.Tensor] | None = None,
        attention_mask: torch.Tensor | None = None,
        past_key_values: Any = None,
        past_key_value: Any = None,
        cache: Any = None,
        cache_position: torch.Tensor | None = None,
        **kwargs: Any,
    ):
        pkv = cache if cache is not None else (past_key_values if past_key_values is not None else past_key_value)
        if pkv is None:
            pkv = bound_cache
        if not isinstance(pkv, MonoidFoldCache):
            fwd_kwargs = dict(
                position_embeddings=position_embeddings,
                attention_mask=attention_mask,
                cache_position=cache_position,
                **kwargs,
            )
            if cache is not None:
                fwd_kwargs["cache"] = cache
            if past_key_values is not None:
                fwd_kwargs["past_key_values"] = past_key_values
            return orig_forward(hidden_states, **fwd_kwargs)

        layer_cache = pkv.get_layer(layer_idx)
        if not layer_cache.is_global:
            fwd_kwargs = dict(
                position_embeddings=position_embeddings,
                attention_mask=attention_mask,
                cache_position=cache_position,
                **kwargs,
            )
            if cache is not None:
                fwd_kwargs["cache"] = cache
            if past_key_values is not None:
                fwd_kwargs["past_key_values"] = past_key_values
            return orig_forward(hidden_states, **fwd_kwargs)

        B_batch, L_q, _ = hidden_states.shape
        dev, dt = hidden_states.device, hidden_states.dtype
        d_h = int(getattr(self, "head_dim", pkv.head_dim))
        scaling = float(getattr(self, "scaling", 1.0 / math.sqrt(d_h)))

        q_pre = self.q_proj(hidden_states).view(B_batch, L_q, -1, d_h)
        k_pre = self.k_proj(hidden_states).view(B_batch, L_q, -1, d_h)
        v_raw = self.v_proj(hidden_states).view(B_batch, L_q, -1, d_h)
        q_pre, k_pre = _apply_optional_qk_norm(self, q_pre, k_pre)

        q_pre = q_pre.transpose(1, 2)
        k_pre = k_pre.transpose(1, 2)
        v_raw = v_raw.transpose(1, 2)
        n_q = int(q_pre.shape[1])

        start_pos = layer_cache.total_tokens
        if cache_position is not None and int(cache_position.numel()) == L_q:
            pos_all = cache_position.detach().to(device=dev, dtype=torch.float32).reshape(-1)
        else:
            pos_all = torch.arange(start_pos, start_pos + L_q, device=dev, dtype=torch.float32)

        if position_embeddings is not None:
            cos, sin = position_embeddings
            cos_4 = cos.unsqueeze(1) if cos.ndim == 3 else cos
            sin_4 = sin.unsqueeze(1) if sin.ndim == 3 else sin
            q_lab = apply_rope(q_pre, cos_4, sin_4)
        elif layer_cache.inv_freq is not None:
            c, s = rope_cos_sin(layer_cache.inv_freq.to(dev), pos_all)
            rot_d = int(c.shape[-1])
            q_lab = apply_rope(q_pre, c.view(1, 1, L_q, rot_d).to(dt), s.view(1, 1, L_q, rot_d).to(dt))
        else:
            q_lab = q_pre

        # Stream in chunks <= exact_window so peak KV width stays bounded by S + 2*W + U + O(log T)
        chunk_w = layer_cache.config.exact_window
        out_parts: list[torch.Tensor] = []
        for c0 in range(0, L_q, chunk_w):
            c1 = min(L_q, c0 + chunk_w)
            out_c = layer_cache.attend_chunk(
                q_lab[:, :, c0:c1, :],
                q_pre[:, :, c0:c1, :],
                k_pre[:, :, c0:c1, :],
                v_raw[:, :, c0:c1, :],
                pos_all[c0:c1],
                scaling=scaling,
            )
            layer_cache.append_tokens(
                k_pre[:, :, c0:c1, :],
                v_raw[:, :, c0:c1, :],
                positions=pos_all[c0:c1],
            )
            out_parts.append(out_c)

        attn_out = torch.cat(out_parts, dim=2) if len(out_parts) > 1 else out_parts[0]
        attn_out = attn_out.transpose(1, 2).contiguous().reshape(B_batch, L_q, n_q * d_h)
        proj = self.o_proj(attn_out)
        return proj, None

    return monoid_forward


class MonoidFoldHandle:
    """Reversible handle attaching ``MonoidFoldCache`` to a HuggingFace CausalLM."""

    def __init__(self, model: nn.Module, cache: MonoidFoldCache) -> None:
        self.model = model
        self.cache = cache
        self._originals: list[tuple[nn.Module, Any]] = []
        self._attached = False

    def attach(self) -> MonoidFoldCache:
        if self._attached:
            return self.cache
        layers = get_transformer_layers(self.model)
        for li, layer in enumerate(layers):
            attn = get_attention_module(layer)
            orig_fwd = attn.forward
            self._originals.append((attn, orig_fwd))
            wrapped = _make_monoid_attention_forward(orig_fwd, li, self.cache)
            attn.forward = types.MethodType(wrapped, attn)  # type: ignore[method-assign]
        self._attached = True
        return self.cache

    def detach(self) -> None:
        if not self._attached:
            return
        for attn, orig_fwd in self._originals:
            attn.forward = orig_fwd  # type: ignore[method-assign]
        self._originals.clear()
        self._attached = False

    def __enter__(self) -> MonoidFoldCache:
        return self.attach()

    def __exit__(self, exc_type, exc_val, exc_tb) -> None:
        self.detach()


def attach_monoid_fold(
    model: nn.Module,
    cache_or_config: MonoidFoldCache | MonoidFoldConfig | None = None,
    *,
    cache: MonoidFoldCache | None = None,
    config: MonoidFoldConfig | None = None,
    **kwargs: Any,
) -> MonoidFoldHandle:
    """Attach real-time binary-counter monoid folding (W + O(log T)) to any HF RoPE CausalLM.

    Example::

        with attach_monoid_fold(model, exact_window=256, rung="c3l-gated") as cache:
            out = model.generate(**inputs, past_key_values=cache, max_new_tokens=64)
            print(cache.memory_stats())
    """
    if cache is not None:
        resolved = cache
    elif isinstance(cache_or_config, MonoidFoldCache):
        resolved = cache_or_config
    else:
        cfg = config if config is not None else cache_or_config
        resolved = MonoidFoldCache.from_model(model, config=cfg, **kwargs)
    return MonoidFoldHandle(model, resolved)
