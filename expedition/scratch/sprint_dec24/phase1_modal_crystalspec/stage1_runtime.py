"""CrystalSpec Stage-1 runtime: real training, real 2x2, real KV-cached benches.

Torch-only (NO modal import): every function here is importable by the R4 CPU
suite and exercised on a toy causal LM; the Modal worker (modal_stage1_app.py)
calls run_stage1 on H200 with the real Qwen3-4B. No oracle self-drafts, no
hardcoded taus, no fake-quant STE inside timed loops (P0 #1/#2).

Pipeline (full run):
  frozen BF16 + packed W4A16_g128 targets -> 4096 WT2/C4 train tokens + 64
  disjoint held-out prompts -> Astra Rank-4 shared-E_0 head (200 AdamW steps)
  + draft_q/draft_f manifold drafters (200 steps each, identical hyperparams)
  -> real 2x2 Delta_lock + Wilson 99% LCB -> Opus 5.6 global lambda* stopping
  -> KV-cached CUDA-graph decode benches (B=1/16, rotated 3-round NVML windows)
  -> strict STAGE1_VERDICT promotion gates.

R4: zero bare asserts; explicit RuntimeError on every violation.
"""
from __future__ import annotations

import json
import math
import threading
import time
from pathlib import Path
from typing import Callable, Optional, Sequence

import numpy as np
import torch
from torch import nn
import torch.nn.functional as Fn

from preflight_gate import require
import preflight_gate as pg
import astra_rank4_head as astra
import w4_manifold_drafter as w4m
import triton_w4_h200 as tw4

SEED = 325241
MODEL_ID = "Qwen/Qwen3-4B"
DELTA_LOCK_BAR = 0.25
RANK4_LCB_BAR = 0.45
PPL_RATIO_BAR = 1.10
E2E_VS_W4_BAR = 1.80
E2E_VS_BF16_BAR = 4.0
TOKJ_VS_BF16_BAR = 4.0
HARD_USD_CAP = 0.40


def _log_phase(watchdog, phase: str, detail: str = "") -> None:
    """Enforce watchdog deadline/cap and emit timestamped progress marker."""
    if watchdog is None:
        return
    watchdog.check(phase)
    suffix = f" {detail}" if detail else ""
    print(f"[stage1] {phase} elapsed={watchdog.elapsed_s():.1f}s "
          f"spent=${watchdog.spent_usd():.4f}{suffix}", flush=True)


def wilson_lcb(successes: int, trials: int, z: float = 2.326348) -> float:
    """One-sided 99% Wilson lower bound (z=2.326348)."""
    require(trials > 0, "lcb: zero trials")
    p = successes / trials
    denom = 1.0 + z * z / trials
    center = p + z * z / (2 * trials)
    spread = z * math.sqrt(p * (1 - p) / trials + z * z / (4 * trials * trials))
    return (center - spread) / denom


# ---------------------------------------------------------------------------
# Toy causal LM (smoke + R4 CPU tests). Strictly causal, query-sensitive, tied E_0.
# ---------------------------------------------------------------------------

class ToyCausalLM:
    def __init__(self, seed: int = SEED, vocab: int = 512, hidden: int = 64,
                 layers: int = 2, device: str = "cpu"):
        self.vocab = vocab
        self.hidden = hidden
        g = torch.Generator(device="cpu").manual_seed(seed)
        self.E0 = (torch.randn(vocab, hidden, generator=g) * 0.05).to(device)
        self.blocks = []
        for _ in range(layers):
            blk = {k: (torch.randn(hidden, hidden, generator=g)
                       * (0.05 if k != "wd" else 0.02)).to(device)
                   for k in ("wg", "wu", "wd")}
            self.blocks.append(blk)

    def _body(self, ids):
        x = self.E0[list(ids)]
        t = x.shape[0]
        for blk in self.blocks:
            mix = torch.cumsum(x, dim=0) / torch.arange(1, t + 1, device=x.device).unsqueeze(-1)
            h = Fn.silu(mix @ blk["wg"]) * (mix @ blk["wu"])
            x = x + h @ blk["wd"]
        return x

    def logits(self, ids):
        with torch.no_grad():
            return self._body(ids) @ self.E0.transpose(0, 1)

    def next_greedy(self, prefix) -> int:
        return int(self.logits(prefix)[-1].argmax().item())

    def taps(self, ids):
        with torch.no_grad():
            x = self._body(ids)
            h = astra.rms(x)
            u = torch.cat([h, h, h], dim=-1)
        return u, h

    def forward_with_taps(self, ids):
        """Single forward returning (logits, u, h) with zero extra passes."""
        with torch.no_grad():
            x = self._body(ids)
            lg = x @ self.E0.transpose(0, 1)
            h = astra.rms(x)
            u = torch.cat([h, h, h], dim=-1)
        return lg, u, h

    def quantized_clone(self, group: int = 32) -> "ToyCausalLM":
        """W4-dequantized frozen copy (the 'quant target' for toy 2x2 studies)."""
        q = ToyCausalLM.__new__(ToyCausalLM)
        q.vocab, q.hidden = self.vocab, self.hidden

        def w4(t):
            codes, scales = w4m.quantize_w4_g128(t, group)
            return w4m.dequantize_w4(codes, scales).to(t.dtype)

        q.E0 = w4(self.E0)
        q.blocks = [{k: w4(v) for k, v in blk.items()} for blk in self.blocks]
        return q


# ---------------------------------------------------------------------------
# Target adapters: uniform KV + cached-tap interface over toy and HF models
# ---------------------------------------------------------------------------

class AdapterState:
    """KV cache plus target 3-tap (u, h) buffer strictly aligned to committed length."""
    __slots__ = ("cache", "u", "h")

    def __init__(self, cache, u: torch.Tensor, h: torch.Tensor):
        self.cache = cache
        self.u = u
        self.h = h


class RecomputeAdapter:
    """KV + cached-tap interface over ToyCausalLM (CPU parity; 0 extra taps calls)."""

    def __init__(self, target):
        self.target = target

    def prefill(self, ids):
        lg, u, h = self.target.forward_with_taps(list(ids))
        state = AdapterState(tuple(ids), u, h)
        return lg[-1].float().cpu().numpy(), state

    def extend(self, ids, state: AdapterState):
        old_n = len(state.cache)
        full = state.cache + tuple(ids)
        lg, u, h = self.target.forward_with_taps(list(full))
        state.cache = full
        state.u = u
        state.h = h
        return lg[old_n:].float().cpu().numpy(), state

    def crop(self, state: AdapterState, n: int) -> AdapterState:
        cur = len(state.cache)
        require(0 <= n <= cur, f"adapter[crop]: bad length n={n} cur={cur}")
        state.cache = state.cache[:n]
        state.u = state.u[:n]
        state.h = state.h[:n]
        require(state.u.shape[0] == n and state.h.shape[0] == n,
                "adapter[crop]: tap buffer length mismatch")
        return state

    def cached_taps(self, state: AdapterState) -> tuple:
        return state.u, state.h

    def cache_len(self, state: AdapterState) -> int:
        return len(state.cache)

    def logits_fn(self, ctx):
        return self.target.logits(list(ctx)).float().cpu().numpy()

    def next_fn(self, ctx):
        return int(self.target.next_greedy(ctx))

    def taps_fn(self, ctx):
        return self.target.taps(list(ctx))

    def remove_hooks(self) -> None:
        return None


ToyAdapter = RecomputeAdapter


class HFAdapter:
    """KV-cached HF adapter (DynamicCache) + zero-overhead hook-cached 3-tap extraction.

    Lightweight forward hooks capture ONLY the 3 tap_layers + final norm during
    prefill() and extend() — zero extra target forward passes and zero allocation
    of all 36 layer hidden states. crop(state, n) slices both KV cache and (u, h).
    """

    def __init__(self, model, device: str, tap_layers: Optional[Sequence[int]] = None):
        self.model = model
        self.device = device
        n_layers = model.config.num_hidden_layers
        self.tap_layers = (tuple(tap_layers) if tap_layers is not None
                           else (2, n_layers // 2, n_layers - 1))
        self._capture_active = False
        self._buf: dict = {}
        self._hooks: list = []
        base = getattr(model, "model", None)
        if base is not None and hasattr(base, "layers") and hasattr(base, "norm"):
            self._install_tap_hooks(base, n_layers)

    @staticmethod
    def _unpack_out(out):
        return out[0] if isinstance(out, tuple) else out

    def _install_tap_hooks(self, base, n_layers: int) -> None:
        def make_hook(key):
            def hook(_mod, _inp, out):
                if self._capture_active:
                    self._buf[key] = self._unpack_out(out).detach()
            return hook

        for idx in sorted(set(self.tap_layers)):
            if idx == 0:
                mod = base.embed_tokens
            elif idx == n_layers:
                mod = base.norm
            else:
                mod = base.layers[idx - 1]
            self._hooks.append(mod.register_forward_hook(make_hook(idx)))
        self._hooks.append(base.norm.register_forward_hook(make_hook("final")))

    def remove_hooks(self) -> None:
        for hk in self._hooks:
            hk.remove()
        self._hooks.clear()
        self._buf.clear()

    def _ids(self, ids):
        return torch.tensor([list(ids)], dtype=torch.long, device=self.device)

    def _run_with_taps(self, ids, cache):
        if self._hooks:
            self._buf.clear()
            self._capture_active = True
            try:
                with torch.no_grad():
                    out = self.model(self._ids(ids), cache=cache, use_cache=True)
                u_new = torch.cat([self._buf[i][0] for i in self.tap_layers], dim=-1)
                h_new = self._buf["final"][0]
            finally:
                self._capture_active = False
                self._buf.clear()
            return out.logits[0], u_new, h_new
        with torch.no_grad():
            out = self.model(self._ids(ids), cache=cache, use_cache=True,
                             output_hidden_states=True)
        hs = out.hidden_states
        u_new = torch.cat([hs[i][0] for i in self.tap_layers], dim=-1)
        return out.logits[0], u_new, hs[-1][0]

    def prefill(self, ids):
        from transformers import DynamicCache
        cache = DynamicCache()
        logits, u, h = self._run_with_taps(ids, cache)
        return logits[-1].float().cpu().numpy(), AdapterState(cache, u, h)

    def extend(self, ids, state: AdapterState):
        logits, u_new, h_new = self._run_with_taps(ids, state.cache)
        state.u = torch.cat([state.u, u_new], dim=0)
        state.h = torch.cat([state.h, h_new], dim=0)
        return logits.float().cpu().numpy(), state

    def crop(self, state: AdapterState, n: int) -> AdapterState:
        cache = state.cache
        cur = int(cache.get_seq_length())
        require(0 <= n <= cur, f"adapter[crop]: bad length n={n} cur={cur}")
        drop = cur - n
        if drop > 0:
            try:
                cache.crop(-drop)
            except ValueError:
                cache.crop(n)
        require(int(cache.get_seq_length()) == n,
                f"adapter[crop]: expected len {n}, got {int(cache.get_seq_length())}")
        state.u = state.u[:n]
        state.h = state.h[:n]
        require(state.u.shape[0] == n and state.h.shape[0] == n,
                f"adapter[crop]: tap len {state.u.shape[0]}/{state.h.shape[0]} != {n}")
        return state

    def cached_taps(self, state: AdapterState) -> tuple:
        return state.u, state.h

    def cache_len(self, state: AdapterState) -> int:
        return int(state.cache.get_seq_length())

    def logits_fn(self, ctx):
        with torch.no_grad():
            return self.model(self._ids(ctx)).logits[0].float().cpu().numpy()

    def next_fn(self, ctx):
        return int(np.argmax(self.logits_fn(ctx)[-1]))

    def taps_fn(self, ctx):
        with torch.no_grad():
            out = self.model(self._ids(ctx), output_hidden_states=True)
        hs = out.hidden_states
        u = torch.cat([hs[i][0] for i in self.tap_layers], dim=-1)
        return u, hs[-1][0]


# ---------------------------------------------------------------------------
# KV-cached greedy / speculative rollouts (real verification, 0 extra passes)
# ---------------------------------------------------------------------------

def kv_greedy_rollout(adapter, prefix: Sequence[int], n_new: int) -> list:
    require(n_new >= 0, "kv[greedy]: negative n_new")
    if n_new == 0:
        return []
    last, state = adapter.prefill(prefix)
    out = []
    for i in range(n_new):
        y = int(np.argmax(last))
        out.append(y)
        if i + 1 < n_new:
            rows, state = adapter.extend([y], state)
            last = rows[-1]
    return out


def kv_spec_rollout(adapter, chain_fn: Callable, prefix: Sequence[int],
                    n_new: int, k: int) -> tuple:
    """Real KV-cached speculative decode with cached target taps (0 extra forwards).

    chain_fn(ctx_incl_x, k[, cached_taps=(u, h)]) -> k draft ids.
    Every draft row is verified against the target's own greedy row; rejected
    tokens are cropped from BOTH KV cache and cached tap buffers (0 leakage).
    """
    require(n_new >= 1 and k >= 1, "kv[spec]: need n_new >= 1, k >= 1")
    last, state = adapter.prefill(prefix)
    x = int(np.argmax(last))
    out = [x]
    committed = list(prefix)
    reached = [0] * k
    accepted = [0] * k
    cycles = 0
    uses_cached = bool(getattr(chain_fn, "accepts_cached_taps", False))
    while len(out) < n_new:
        ctx = tuple(committed) + (x,)
        if uses_cached and hasattr(adapter, "cached_taps"):
            drafts = [int(d) for d in chain_fn(ctx, k, cached_taps=adapter.cached_taps(state))]
        else:
            drafts = [int(d) for d in chain_fn(ctx, k)]
        require(len(drafts) == k, "kv[spec]: chain returned wrong draft count")
        rows, state = adapter.extend([x] + drafts, state)
        a = 0
        for j in range(k):
            reached[j] += 1
            if int(np.argmax(rows[j])) != drafts[j]:
                break
            accepted[j] += 1
            a += 1
        bonus = int(np.argmax(rows[a]))
        state = adapter.crop(state, len(committed) + 1 + a)
        committed.extend([x] + drafts[:a])
        out.extend(drafts[:a] + [bonus])
        cycles += 1
        x = bonus
    return out[:n_new], {"reached": reached, "accepted": accepted, "cycles": cycles,
                         "emitted": min(len(out), n_new)}


def astra_chain_fn(head, E0: torch.Tensor,
                   taps_fn: Optional[Callable] = None) -> Callable:
    """Astra late-conditioned chain: ONE shared-E_0 projection, 0 extra target forwards.

    Consumes cached target (u, h) at the last verified position (ctx[:-1], already
    computed by prefill/extend), projects [h, b_0..b_3] through E_0 once, stores Z
    in FP16, and contracts c(y) in FP32 across the k-token chain.
    """
    E0f = E0.detach().to(torch.float32)

    def chain(ctx: tuple, k: int, cached_taps: Optional[tuple] = None) -> list:
        with torch.no_grad():
            if cached_taps is not None:
                u, h = cached_taps
            else:
                require(taps_fn is not None, "astra[chain]: missing taps_fn and cached_taps")
                u, h = taps_fn(ctx[:-1])
            b = head.basis(u[-1:].to(torch.float32), h[-1:].to(torch.float32))
            _, Z = head.project_once(E0f, h[-1:].to(torch.float32), b.to(torch.float32))
            Z = Z.to(torch.float16).to(torch.float32)
            y = int(ctx[-1])
            drafts = []
            for _ in range(k):
                c = head.coeffs(E0f[y])
                scores = head.projection_logits(Z, c)[0]
                y = head.draft_token(scores)
                drafts.append(y)
            return drafts

    chain.accepts_cached_taps = True
    return chain


def manifold_chain_fn(drafter, taps_fn: Optional[Callable] = None) -> Callable:
    """Manifold 1-layer W4 drafter chain consuming cached target taps (0 extra forwards)."""
    def chain(ctx: tuple, k: int, cached_taps: Optional[tuple] = None) -> list:
        if cached_taps is not None:
            u, _ = cached_taps
        else:
            require(taps_fn is not None, "manifold[chain]: missing taps_fn and cached_taps")
            u, _ = taps_fn(ctx[:-1])
        return drafter.chain_draft(u, ctx, k)

    chain.accepts_cached_taps = True
    return chain


def single_proposer(chain_fn: Callable) -> Callable:
    """propose(ctx, x) for the preflight greedy/coupled identity harnesses."""
    def propose(ctx, x):
        return int(chain_fn(tuple(ctx) + (int(x),), 1)[0])
    return propose


def _draw_from_logits(logits: np.ndarray, seed: int, index: int) -> int:
    rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence([seed, index])))
    p = pg._softmax(logits)
    return int(rng.choice(len(p), p=p))


def kv_sampled_ar_rollout(adapter, prefix: Sequence[int], n_new: int, seed: int,
                          eos: frozenset = frozenset()) -> list:
    require(n_new >= 0, "kv[coupled_ar]: negative n_new")
    if n_new == 0:
        return []
    last, state = adapter.prefill(prefix)
    out = []
    for i in range(n_new):
        y = _draw_from_logits(last, seed, i)
        out.append(y)
        if y in eos or i + 1 == n_new:
            break
        rows, state = adapter.extend([y], state)
        last = rows[-1]
    return out


def kv_sampled_spec_rollout(adapter, chain_fn: Callable, prefix: Sequence[int],
                            n_new: int, seed: int,
                            eos: frozenset = frozenset()) -> list:
    require(n_new >= 0, "kv[coupled_spec]: negative n_new")
    if n_new == 0:
        return []
    last, state = adapter.prefill(prefix)
    x = _draw_from_logits(last, seed, 0)
    out = [x]
    committed = list(prefix)
    if x in eos:
        return out
    uses_cached = bool(getattr(chain_fn, "accepts_cached_taps", False))
    while len(out) < n_new:
        ctx = tuple(committed) + (x,)
        if uses_cached and hasattr(adapter, "cached_taps"):
            d = int(chain_fn(ctx, 1, cached_taps=adapter.cached_taps(state))[0])
        else:
            d = int(chain_fn(ctx, 1)[0])
        rows, state = adapter.extend([x, d], state)
        y0 = _draw_from_logits(rows[0], seed, len(out))
        if y0 != d:
            state = adapter.crop(state, len(committed) + 1)
            committed.append(x)
            out.append(y0)
            if y0 in eos:
                break
            x = y0
        else:
            committed.append(x)
            committed.append(d)
            out.append(d)
            if d in eos:
                break
            if len(out) < n_new:
                y1 = _draw_from_logits(rows[1], seed, len(out))
                out.append(y1)
                if y1 in eos:
                    break
                x = y1
    return out[:n_new]


def kv_verify_coupled_identity(adapter, chain_fn: Callable,
                               cases: Sequence[tuple], seed: int,
                               watchdog=None) -> dict:
    """KV-cached RNG-coupled sampling identity (0 uncached prefills, 0 weakening)."""
    mismatches = 0
    decisions = 0
    streams = 0
    for idx, (prefix, n_new, eos) in enumerate(cases):
        if watchdog is not None:
            watchdog.check(f"coupled-{idx}")
        gold = kv_sampled_ar_rollout(adapter, prefix, n_new, seed, eos)
        got = kv_sampled_spec_rollout(adapter, chain_fn, prefix, n_new, seed, eos)
        if got != gold:
            mismatches += 1
        decisions += len(gold)
        streams += 1
    return {"coupled_mismatches": mismatches, "decisions": decisions,
            "streams_checked": streams}


# ---------------------------------------------------------------------------
# Real training (Astra head + manifold drafters), cosine LR, logged loss curves
# ---------------------------------------------------------------------------

def _cosine_lr(optimizer, step: int, total: int, base_lr: float) -> None:
    lr = base_lr * 0.5 * (1.0 + math.cos(math.pi * step / total))
    for group in optimizer.param_groups:
        group["lr"] = lr


def _kl_ce_loss(student: torch.Tensor, teacher: torch.Tensor) -> torch.Tensor:
    log_p = Fn.log_softmax(teacher, dim=-1)
    log_q = Fn.log_softmax(student, dim=-1)
    kl = (log_p.exp() * (log_p - log_q)).sum(dim=-1).mean()
    ce = Fn.cross_entropy(student, teacher.argmax(dim=-1))
    return kl + 0.3 * ce


def train_astra_head(head, E0: torch.Tensor, u: torch.Tensor, h: torch.Tensor,
                     teacher_logits: torch.Tensor, exit_ids: torch.Tensor,
                     steps: int = 200, lr: float = 3e-4, batch: int = 512,
                     seed: int = SEED, log_every: int = 20) -> dict:
    """Late-conditioned distillation on FROZEN target taps (contract-first path)."""
    require(u.shape[0] == h.shape[0] == teacher_logits.shape[0] == exit_ids.shape[0],
            "astra[train]: position count mismatch")
    require(steps >= 2 and batch >= 1, "astra[train]: bad steps/batch")
    E0f = E0.detach().to(torch.float32)
    opt = torch.optim.AdamW(head.parameters(), lr=lr, weight_decay=0.01)
    g = torch.Generator(device="cpu").manual_seed(seed)
    m = u.shape[0]
    losses = []
    for step in range(steps):
        _cosine_lr(opt, step, steps, lr)
        idx = torch.randperm(m, generator=g)[:batch].to(u.device)
        b = head.basis(u[idx].float(), h[idx].float())
        c = head.coeffs(E0f[exit_ids[idx]])
        logits = head.contract_first_logits(E0f, b, c)
        loss = _kl_ce_loss(logits, teacher_logits[idx].float())
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(head.parameters(), 1.0)
        opt.step()
        if step == 0 or step == steps - 1 or (step + 1) % log_every == 0:
            losses.append({"step": step, "loss": float(loss.detach().item())})
    return {"losses": losses, "initial": losses[0]["loss"], "final": losses[-1]["loss"],
            "steps": steps}


def train_manifold_drafter(drafter, taps: torch.Tensor, ids: Sequence[int],
                           teacher_logits: torch.Tensor, steps: int = 200,
                           lr: float = 1e-3, window: int = 32, seed: int = SEED,
                           log_every: int = 20) -> dict:
    """Real KD on frozen target taps: taps[t] + token ids[t+1] -> teacher logits[t+1]."""
    t_total = len(ids)
    require(taps.shape[0] == t_total == teacher_logits.shape[0] and t_total > window + 1,
            "drafter[train]: sequence length mismatch")
    opt = torch.optim.AdamW(drafter.parameters(), lr=lr, weight_decay=0.01)
    g = torch.Generator(device="cpu").manual_seed(seed)
    losses = []
    for step in range(steps):
        _cosine_lr(opt, step, steps, lr)
        s = int(torch.randint(0, t_total - window - 1, (1,), generator=g).item())
        tw = taps[s:s + window].float().unsqueeze(0)
        toks = torch.tensor([list(ids[s + 1:s + window + 1])], dtype=torch.long,
                            device=taps.device)
        teach = teacher_logits[s + 1:s + window + 1].float().unsqueeze(0)
        loss = w4m.distill_step(drafter, tw, toks, teach, opt)
        if step == 0 or step == steps - 1 or (step + 1) % log_every == 0:
            losses.append({"step": step, "loss": loss})
    return {"losses": losses, "initial": losses[0]["loss"], "final": losses[-1]["loss"],
            "steps": steps}


# ---------------------------------------------------------------------------
# Real held-out evaluation: identity, acceptance profiles, tau, 2x2
# ---------------------------------------------------------------------------

def eval_spec_arm(adapter, chain_fn: Callable, prompts: Sequence[Sequence[int]],
                  n_new: int, k: int, seed: int = SEED,
                  coupled_prompts: int = 4,
                  golds: Optional[Sequence[Sequence[int]]] = None,
                  watchdog=None, label: str = "eval") -> dict:
    """Greedy + KV-cached RNG-coupled identity (0 mismatches required), tau, Wilson LCB."""
    require(len(prompts) >= 1 and n_new >= 2 and k >= 1, "eval[arm]: bad config")
    if golds is not None:
        require(len(golds) == len(prompts), "eval[arm]: golds/prompts length mismatch")
    mismatches = 0
    reached = [0] * k
    accepted = [0] * k
    cycles = 0
    taus = []
    profiles = []
    for idx, prefix in enumerate(prompts):
        if watchdog is not None:
            watchdog.check(f"{label}[{idx}/{len(prompts)}]")
        gold = (kv_greedy_rollout(adapter, prefix, n_new)
                if golds is None else golds[idx])
        got, stats = kv_spec_rollout(adapter, chain_fn, prefix, n_new, k)
        if got != gold:
            mismatches += 1
        for j in range(k):
            reached[j] += stats["reached"][j]
            accepted[j] += stats["accepted"][j]
        cycles += stats["cycles"]
        taus.append(sum(stats["accepted"]) / stats["cycles"] + 1.0)
        profiles.append([stats["accepted"][j] / stats["reached"][j]
                         if stats["reached"][j] else 0.0 for j in range(k)])
        if watchdog is not None and ((idx + 1) % 16 == 0 or idx + 1 == len(prompts)):
            _log_phase(watchdog, f"{label}:{idx + 1}/{len(prompts)}",
                       f"tau={sum(taus)/len(taus):.3f} mm={mismatches}")
    if coupled_prompts > 0:
        cases = [(tuple(p), min(n_new, 24), frozenset()) for p in prompts[:coupled_prompts]]
        coupled = kv_verify_coupled_identity(adapter, chain_fn, cases, seed,
                                             watchdog=watchdog)
        _log_phase(watchdog, f"{label}:coupled",
                   f"n={len(cases)} mm={coupled['coupled_mismatches']}")
    else:
        coupled = {"coupled_mismatches": 0, "decisions": 0, "streams_checked": 0}
    total_acc, total_reach = sum(accepted), sum(reached)
    lcb = wilson_lcb(total_acc, max(1, total_reach))
    return {"greedy_mismatches": mismatches,
            "coupled_mismatches": coupled["coupled_mismatches"],
            "acceptance_profile": [accepted[j] / reached[j] if reached[j] else 0.0
                                   for j in range(k)],
            "profiles": profiles, "tau_mean": sum(taus) / len(taus),
            "acceptance_lcb99": lcb, "draft_attempts": total_reach,
            "draft_accepted": total_acc, "cycles": cycles, "n_prompts": len(prompts)}


def measure_2x2(adapter_q, adapter_f, chain_q: Callable, chain_f: Callable,
                prompts: Sequence[Sequence[int]], n_new: int, k: int,
                golds_q: Optional[Sequence[Sequence[int]]] = None,
                golds_f: Optional[Sequence[Sequence[int]]] = None,
                watchdog=None) -> dict:
    """Real 4-cell (tau_qq, tau_fq, tau_qf, tau_ff) on held-out prompts."""
    cells = {}
    for name, adapter, chain, golds in (("tau_qq", adapter_q, chain_q, golds_q),
                                        ("tau_fq", adapter_q, chain_f, golds_q),
                                        ("tau_qf", adapter_f, chain_q, golds_f),
                                        ("tau_ff", adapter_f, chain_f, golds_f)):
        _log_phase(watchdog, f"2x2:{name}:start")
        ev = eval_spec_arm(adapter, chain, prompts, n_new, k, coupled_prompts=0,
                           golds=golds, watchdog=watchdog, label=f"2x2:{name}")
        cells[name] = {"value": ev["tau_mean"], "n_prompts": ev["n_prompts"],
                       "source": "measured", "greedy_mismatches": ev["greedy_mismatches"]}
        _log_phase(watchdog, f"2x2:{name}:done", f"tau={ev['tau_mean']:.3f}")
    dl = w4m.delta_lock_2x2(cells["tau_qq"]["value"], cells["tau_fq"]["value"],
                            cells["tau_qf"]["value"], cells["tau_ff"]["value"],
                            bar=DELTA_LOCK_BAR)
    return {"cells": cells, "delta_lock": dl}


# ---------------------------------------------------------------------------
# Data: 4096 WT2/C4 train tokens + 64 disjoint held-out prompts + PPL windows
# ---------------------------------------------------------------------------

def prepare_data(cache_dir: str, tokenizer, n_train: int = 4096, n_prompts: int = 64,
                 prompt_len: int = 24, n_windows: int = 8, window: int = 256) -> dict:
    """Train tokens: WT2 train + C4 train stream. Prompts/PPL: validation splits
    (disjoint by construction). Cached on the Modal volume."""
    cache = Path(cache_dir)
    cache.mkdir(parents=True, exist_ok=True)
    path = cache / "stage1_data.json"
    if path.exists():
        data = json.loads(path.read_text())
        if data.get("n_train") == n_train and data.get("n_prompts") == n_prompts:
            return data
    from datasets import load_dataset
    wt2 = load_dataset("Salesforce/wikitext", "wikitext-2-raw-v1")
    train_text = "\n".join(t for t in wt2["train"]["text"] if t.strip())
    c4_train = load_dataset("allenai/c4", "en", split="train", streaming=True)
    c4_chunks = []
    n_c4 = 0
    for row in c4_train:
        c4_chunks.append(row["text"])
        n_c4 += len(row["text"])
        if n_c4 > 200000:
            break
    train_ids = tokenizer(train_text + "\n" + "\n".join(c4_chunks),
                          return_tensors=None)["input_ids"][:n_train]
    require(len(train_ids) == n_train, "data: not enough train tokens")
    val_text = "\n".join(t for t in wt2["validation"]["text"] if t.strip())
    wt2_val = tokenizer(val_text)["input_ids"]
    c4_val = load_dataset("allenai/c4", "en", split="validation", streaming=True)
    c4_ids = []
    for row in c4_val:
        c4_ids.extend(tokenizer(row["text"])["input_ids"])
        if len(c4_ids) > (n_prompts // 2) * prompt_len + n_windows * window + 64:
            break
    half = n_prompts // 2
    prompts = [wt2_val[i * prompt_len:(i + 1) * prompt_len] for i in range(half)]
    prompts += [c4_ids[i * prompt_len:(i + 1) * prompt_len] for i in range(half)]
    wt2_off = half * prompt_len
    c4_off = half * prompt_len
    windows = {"wt2": [wt2_val[wt2_off + i * window: wt2_off + (i + 1) * window]
                       for i in range(n_windows)],
               "c4": [c4_ids[c4_off + i * window: c4_off + (i + 1) * window]
                      for i in range(n_windows)]}
    require(all(len(p) == prompt_len for p in prompts), "data: short prompt")
    require(all(len(w) == window for ws in windows.values() for w in ws),
            "data: short PPL window")
    data = {"n_train": n_train, "n_prompts": n_prompts, "train_ids": train_ids,
            "prompts": prompts, "ppl_windows": windows,
            "provenance": "train=WT2-train+C4-train; eval=WT2-val+C4-val (disjoint)"}
    path.write_text(json.dumps(data))
    return data


def eval_ppl(model, device: str, windows: Sequence[Sequence[int]]) -> float:
    total_nll, total_tok = 0.0, 0
    for ids in windows:
        t = torch.tensor([list(ids)], dtype=torch.long, device=device)
        with torch.no_grad():
            logits = model(t).logits[0].float()
        logp = Fn.log_softmax(logits[:-1], dim=-1)
        nll = -logp.gather(1, t[0, 1:, None]).sum().item()
        total_nll += nll
        total_tok += len(ids) - 1
    require(total_tok > 0, "ppl: zero tokens")
    return math.exp(total_nll / total_tok)


def extract_training_tensors(model, device: str, train_ids: Sequence[int],
                             tap_layers: Sequence[int], block: int = 256) -> dict:
    """Frozen target forward over train tokens: 3-tap u, final h, teacher logits."""
    us, hs, lgs = [], [], []
    for s in range(0, len(train_ids), block):
        ids = train_ids[s:s + block]
        t = torch.tensor([ids], dtype=torch.long, device=device)
        with torch.no_grad():
            out = model(t, output_hidden_states=True)
        hidden = out.hidden_states
        us.append(torch.cat([hidden[i][0] for i in tap_layers], dim=-1).half())
        hs.append(hidden[-1][0].half())
        lgs.append(out.logits[0].half())
    u = torch.cat(us, 0)
    h = torch.cat(hs, 0)
    logits = torch.cat(lgs, 0)
    exit_ids = torch.tensor(list(train_ids[1:]) + [int(train_ids[-1])],
                            dtype=torch.long, device=device)
    return {"u": u, "h": h, "teacher_logits": logits, "exit_ids": exit_ids}


# ---------------------------------------------------------------------------
# NVML telemetry (real nvmlDeviceGetTotalEnergyConsumption windows)
# ---------------------------------------------------------------------------

class NvmlTelemetry:
    """Board power/temperature sampling + energy counter (mJ) with trapezoid fallback."""

    def __init__(self, interval_s: float = 0.1):
        self.interval_s = interval_s
        self.samples: list = []
        self._stop = threading.Event()
        self._thread = None
        self._pynvml = None
        self._handle = None
        self._energy0 = None
        self._energy1 = None
        self.faults: list = []

    def _energy_mj(self):
        try:
            return int(self._pynvml.nvmlDeviceGetTotalEnergyConsumption(self._handle))
        except Exception:
            return None

    def start(self) -> None:
        import pynvml
        self._pynvml = pynvml
        pynvml.nvmlInit()
        self._handle = pynvml.nvmlDeviceGetHandleByIndex(0)
        self._energy0 = self._energy_mj()

        def loop():
            while not self._stop.is_set():
                try:
                    w = pynvml.nvmlDeviceGetPowerUsage(self._handle) / 1000.0
                    t = pynvml.nvmlDeviceGetTemperature(self._handle, pynvml.NVML_TEMPERATURE_GPU)
                    self.samples.append((time.monotonic(), w, t))
                    if t >= 85:
                        self.faults.append(f"thermal:{t}C")
                except Exception as exc:
                    self.faults.append(f"nvml:{exc!r}")
                self._stop.wait(self.interval_s)

        self._thread = threading.Thread(target=loop, daemon=True)
        self._thread.start()

    def energy_j_now(self) -> Optional[float]:
        mj = self._energy_mj()
        return None if mj is None else mj / 1000.0

    def stop(self) -> dict:
        self._stop.set()
        if self._thread is not None:
            self._thread.join(timeout=2.0)
        self._energy1 = self._energy_mj()
        energy_j = None
        if self._energy0 is not None and self._energy1 is not None:
            energy_j = (self._energy1 - self._energy0) / 1000.0
        elif len(self.samples) >= 2:
            energy_j = 0.0
            for (t0, w0, _), (t1, w1, _) in zip(self.samples, self.samples[1:]):
                energy_j += 0.5 * (w0 + w1) * (t1 - t0)
        peak_temp = max((s[2] for s in self.samples), default=None)
        mean_w = (sum(s[1] for s in self.samples) / len(self.samples)) if self.samples else None
        try:
            self._pynvml.nvmlShutdown()
        except Exception:
            pass
        return {"energy_j": energy_j, "peak_temp_c": peak_temp, "mean_power_w": mean_w,
                "n_samples": len(self.samples), "faults": self.faults,
                "energy_method": "counter" if energy_j is not None and self._energy0 is not None
                else "trapezoid"}

    @staticmethod
    def j_per_tok(energy_j, tokens: int) -> float:
        require(energy_j is not None and energy_j >= 0.0, "telemetry: missing/negative energy")
        require(tokens > 0, "telemetry: zero tokens for J/tok")
        return energy_j / tokens


# ---------------------------------------------------------------------------
# KV-cached CUDA-graph decode benchmark (BF16 cuBLAS / packed W4 Triton)
# ---------------------------------------------------------------------------

def graph_decode_bench(model, device: str, B: int, prefill: int = 256,
                       steps: int = 64, seed: int = SEED) -> dict:
    """StaticCache + CUDA-graph single-token decode: 256-tok prefill, 64 replays."""
    require(torch.cuda.is_available(), "bench[graph]: CUDA required")
    from transformers import StaticCache
    g = torch.Generator(device="cpu").manual_seed(seed + B)
    vocab = model.config.vocab_size
    ids = torch.randint(0, vocab, (B, prefill), generator=g).to(device)
    max_len = prefill + steps + 16
    cache = StaticCache(config=model.config, max_cache_len=max_len)
    with torch.no_grad():
        out = model(ids, cache=cache, use_cache=True)
    next_tok = out.logits[:, -1].argmax(-1)
    static_in = torch.zeros(B, 1, dtype=torch.long, device=device)
    warm = torch.cuda.Stream()
    warm.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(warm):
        for _ in range(3):
            static_in.copy_(next_tok[:, None])
            with torch.no_grad():
                model(static_in, cache=cache, use_cache=True)
    torch.cuda.current_stream().wait_stream(warm)
    torch.cuda.synchronize()
    graph = torch.cuda.CUDAGraph()
    static_in.copy_(next_tok[:, None])
    with torch.cuda.graph(graph):
        with torch.no_grad():
            static_logits = model(static_in, cache=cache, use_cache=True).logits
    torch.cuda.synchronize()
    t0 = time.perf_counter()
    for _ in range(steps):
        graph.replay()
        tok = static_logits[:, -1].argmax(-1)
        static_in.copy_(tok[:, None])
    torch.cuda.synchronize()
    wall = time.perf_counter() - t0
    tokens = B * steps
    del graph, cache
    return {"tokens": tokens, "wall_s": wall, "tok_per_s": tokens / wall,
            "ms_per_tok": 1000.0 * wall / steps, "B": B, "prefill": prefill,
            "steps": steps}


def spec_decode_bench(adapter, chain_fn: Callable, depths: Sequence[int],
                      prompts: Sequence[Sequence[int]], n_new: int = 64,
                      golds: Sequence[Sequence[int]] | None = None,
                      watchdog=None) -> dict:
    """Real end-to-end KV-cached speculative decode with lambda* per-type depths.

    Reference greedy rollouts (`golds`) are computed OUTSIDE the timed window so
    wall time and NVML energy measure only speculative decoding, never double-
    counting autoregressive target decode.
    """
    require(len(depths) == len(prompts) and all(d >= 1 for d in depths),
            "bench[spec]: depths/prompts mismatch")
    if golds is None:
        golds = [kv_greedy_rollout(adapter, prefix, n_new) for prefix in prompts]
    require(len(golds) == len(prompts), "bench[spec]: golds/prompts mismatch")
    if torch.cuda.is_available():
        torch.cuda.synchronize()
    t0 = time.perf_counter()
    got_list, tokens, cycles = [], 0, 0
    for idx, (prefix, k) in enumerate(zip(prompts, depths)):
        if watchdog is not None:
            watchdog.check(f"bench-spec[{idx}/{len(prompts)}]")
        got, stats = kv_spec_rollout(adapter, chain_fn, prefix, n_new, k)
        got_list.append(got)
        tokens += len(got)
        cycles += stats["cycles"]
    if torch.cuda.is_available():
        torch.cuda.synchronize()
    wall = time.perf_counter() - t0
    mismatches = sum(1 for got, gold in zip(got_list, golds) if got != gold)
    return {"tokens": tokens, "wall_s": wall, "tok_per_s": tokens / wall,
            "ms_per_tok": 1000.0 * wall / tokens, "mismatches": mismatches,
            "cycles": cycles}


def timed_window(fn, telemetry: NvmlTelemetry) -> dict:
    """One rotated timing window: wall + real NVML energy counter delta."""
    if torch.cuda.is_available():
        torch.cuda.synchronize()
    e0 = telemetry.energy_j_now()
    t0 = time.perf_counter()
    result = fn()
    if torch.cuda.is_available():
        torch.cuda.synchronize()
    wall = time.perf_counter() - t0
    e1 = telemetry.energy_j_now()
    energy_j = None if e0 is None or e1 is None else e1 - e0
    tokens = result.get("tokens", 0)
    out = dict(result)
    out["window_wall_s"] = wall
    out["energy_j"] = energy_j
    if energy_j is not None and tokens > 0:
        out["j_per_tok"] = energy_j / tokens
        out["tok_per_j"] = tokens / energy_j if energy_j > 0 else float("inf")
        out["avg_power_w"] = energy_j / wall
    return out


def rotated_bench_windows(engines: dict, telemetry: NvmlTelemetry,
                          rounds: int = 3, watchdog=None) -> dict:
    """Rotated 3-round windows: engine order rotates each round; median reported."""
    names = list(engines)
    samples: dict = {name: [] for name in names}
    for r in range(rounds):
        order = names[r % len(names):] + names[:r % len(names)]
        for name in order:
            _log_phase(watchdog, f"bench:r{r}:{name}:start")
            win = timed_window(engines[name], telemetry)
            samples[name].append(win)
            _log_phase(watchdog, f"bench:r{r}:{name}:done",
                       f"tok/s={win.get('tok_per_s', 0.0):.1f} wall={win['window_wall_s']:.2f}s")
    out = {}
    for name, wins in samples.items():
        med = sorted(wins, key=lambda w: w["window_wall_s"])[len(wins) // 2]
        out[name] = {"median": med, "windows": wins}
    return out


# ---------------------------------------------------------------------------
# Strict fail-closed promotion gates (STAGE1_VERDICT.json)
# ---------------------------------------------------------------------------

def compute_verdict_gates(m: dict) -> dict:
    """ALL gates must pass for PROMOTE_TO_PHASE2. Fail-closed on missing provenance."""
    gates = {}

    def gate(name, ok, value, bar):
        gates[name] = {"pass": bool(ok), "value": value, "bar": bar}

    try:
        require(m.get("zero_target_mismatch") is True, "zero_target_mismatch != True")
        require(m.get("greedy_mismatches") == 0 and m.get("coupled_mismatches") == 0,
                "identity mismatches present")
        gate("zero_target_mismatch", True, 0, 0)
    except RuntimeError as exc:
        gate("zero_target_mismatch", False, str(exc), 0)
    try:
        ratios = {ds: m["w4_ppl"][ds] / m["bf16_ppl"][ds] for ds in ("wt2", "c4")}
        ok = all(r <= PPL_RATIO_BAR for r in ratios.values())
        gate("w4_ppl_ratio", ok, ratios, PPL_RATIO_BAR)
    except (KeyError, TypeError, ZeroDivisionError) as exc:
        gate("w4_ppl_ratio", False, repr(exc), PPL_RATIO_BAR)
    try:
        e2e = m["e2e_tok_per_s"]
        best_spec = max(e2e["spec_rank4"], e2e["spec_manifold"])
        vs_w4 = best_spec / e2e["w4"]
        vs_bf16 = best_spec / e2e["bf16"]
        gate("spec_e2e_vs_w4", vs_w4 >= E2E_VS_W4_BAR, vs_w4, E2E_VS_W4_BAR)
        gate("spec_e2e_vs_bf16", vs_bf16 >= E2E_VS_BF16_BAR, vs_bf16, E2E_VS_BF16_BAR)
    except (KeyError, TypeError, ZeroDivisionError) as exc:
        gate("spec_e2e_vs_w4", False, repr(exc), E2E_VS_W4_BAR)
        gate("spec_e2e_vs_bf16", False, repr(exc), E2E_VS_BF16_BAR)
    try:
        tokj = m["tok_per_j"]
        ratio = max(tokj["spec_rank4"], tokj["spec_manifold"]) / tokj["bf16"]
        gate("nvml_tokj_vs_bf16", ratio >= TOKJ_VS_BF16_BAR, ratio, TOKJ_VS_BF16_BAR)
    except (KeyError, TypeError, ZeroDivisionError) as exc:
        gate("nvml_tokj_vs_bf16", False, repr(exc), TOKJ_VS_BF16_BAR)
    try:
        cells = m["tau_2x2"]["cells"]
        taus = {}
        for name in ("tau_qq", "tau_fq", "tau_qf", "tau_ff"):
            cell = cells[name]
            require(cell["source"] == "measured" and cell["n_prompts"] >= 64,
                    f"{name}: missing measured provenance (placeholder tau)")
            require(cell["greedy_mismatches"] == 0, f"{name}: identity mismatch")
            taus[name] = float(cell["value"])
        dl = w4m.delta_lock_2x2(taus["tau_qq"], taus["tau_fq"], taus["tau_qf"],
                                taus["tau_ff"], bar=DELTA_LOCK_BAR)
        gate("delta_lock_2x2", dl["pass"], dl["delta_lock"], DELTA_LOCK_BAR)
    except (KeyError, TypeError, RuntimeError) as exc:
        gate("delta_lock_2x2", False, repr(exc), DELTA_LOCK_BAR)
    try:
        lcb = m["rank4"]["acceptance_lcb99"]
        require(m["rank4"]["n_prompts"] >= 64, "rank4: fewer than 64 held-out prompts")
        gate("rank4_lcb99", lcb >= RANK4_LCB_BAR, lcb, RANK4_LCB_BAR)
    except (KeyError, TypeError, RuntimeError) as exc:
        gate("rank4_lcb99", False, repr(exc), RANK4_LCB_BAR)
    try:
        for key in ("astra_loss", "draft_q_loss", "draft_f_loss"):
            curve = m["loss_curves"][key]
            require(curve["steps"] >= 200 and len(curve["losses"]) >= 2,
                    f"{key}: missing real training curve")
        gate("real_training", True, "200-step curves x3", 200)
    except (KeyError, TypeError, RuntimeError) as exc:
        gate("real_training", False, repr(exc), 200)
    spent = m.get("spent_usd")
    gate("budget", isinstance(spent, (int, float)) and spent <= HARD_USD_CAP,
         spent, HARD_USD_CAP)
    all_pass = all(g["pass"] for g in gates.values())
    return {"gates": gates, "status": "PASS" if all_pass else "FAIL",
            "promotion": "PROMOTE_TO_PHASE2" if all_pass else "HOLD"}


# ---------------------------------------------------------------------------
# Optional secondary Q2 arm: T1 block-hessian calibration + O(L) W4-restore-in-Q2
# screen (pinned L0) + top-12 QPBO islands. Speed timing stays gated behind the
# local 3080 BN=128 striped + G3 fix (SOP-27 section 1.2); this arm reports PPL
# and identity only. Never invoked by the default --target-mode w4 primary run.
# ---------------------------------------------------------------------------

def collect_diag_hessians(model, device: str, calib_ids: Sequence[int],
                          block: int = 256) -> dict:
    """Per-Linear diagonal activation second moments E[x_j^2] (K,) in chunks.

    Empirically beats off-diagonal Block-128 GPTQ on Qwen2.5-1.5B WT2+C4
    (1.0852x/1.0895x vs 1.1317x-2.3309x) by avoiding rank-8 token-0 sink
    covariance overfitting while protecting 4800x loud down_proj channels.
    """
    acc: dict = {}
    counts: dict = {}
    hooks = []

    def make_hook(name):
        def hook(module, args):
            x = args[0].detach().reshape(-1, module.in_features).float()
            d2 = (x * x).sum(dim=0).cpu()
            if name not in acc:
                acc[name] = d2
                counts[name] = x.shape[0]
            else:
                acc[name] += d2
                counts[name] += x.shape[0]
        return hook

    for name, module in model.named_modules():
        if isinstance(module, nn.Linear) and "lm_head" not in name \
                and module.in_features % 128 == 0 and module.out_features % 128 == 0:
            hooks.append(module.register_forward_pre_hook(make_hook(name)))
    try:
        for s in range(0, len(calib_ids), block):
            chunk = calib_ids[s:s + block]
            if not chunk:
                continue
            t = torch.tensor([list(chunk)], dtype=torch.long, device=device)
            with torch.no_grad():
                model(t)
    finally:
        for h in hooks:
            h.remove()
    for name in acc:
        acc[name] /= max(1, counts[name])
    return acc


def collect_block_hessians(model, device: str, calib_ids: Sequence[int],
                           block: int = 256) -> dict:
    """Per-Linear block-diagonal activation second moments (nb, 128, 128) in chunks."""
    acc: dict = {}
    counts: dict = {}
    hooks = []

    def make_hook(name):
        def hook(module, args):
            x = args[0].detach().reshape(-1, module.in_features).float()
            if x.shape[1] % 128 != 0:
                return
            xb = x.view(-1, x.shape[1] // 128, 128)
            g = torch.einsum("tbi,tbj->bij", xb, xb).cpu()
            if name not in acc:
                acc[name] = g
                counts[name] = x.shape[0]
            else:
                acc[name] += g
                counts[name] += x.shape[0]
        return hook

    for name, module in model.named_modules():
        if isinstance(module, nn.Linear) and "lm_head" not in name \
                and module.in_features % 128 == 0:
            hooks.append(module.register_forward_pre_hook(make_hook(name)))
    try:
        for s in range(0, len(calib_ids), block):
            chunk = calib_ids[s:s + block]
            if not chunk:
                continue
            t = torch.tensor([list(chunk)], dtype=torch.long, device=device)
            with torch.no_grad():
                model(t)
    finally:
        for h in hooks:
            h.remove()
    for name in acc:
        acc[name] /= max(1, counts[name])
    return acc


def install_q2_banks(model, banks: dict) -> int:
    replaced = 0
    for name, module in list(model.named_modules()):
        for child_name, child in list(module.named_children()):
            full = f"{name}.{child_name}" if name else child_name
            if full not in banks:
                continue
            codes, scales = banks[full]
            new = w4m.Q2TuringLinear(codes.to(child.weight.device),
                                     scales.to(child.weight.device))
            setattr(module, child_name, new)
            replaced += 1
    require(replaced == len(banks), "install_q2_banks: count mismatch")
    return replaced


def _layer_id(name: str):
    parts = name.split(".")
    return int(parts[parts.index("layers") + 1]) if "layers" in parts else None


def _kl_vs_bf16(model, ref_logits: torch.Tensor, device: str,
                calib_ids: Sequence[int]) -> float:
    t = torch.tensor([list(calib_ids)], dtype=torch.long, device=device)
    with torch.no_grad():
        lg = model(t).logits[0].float()
    logp = Fn.log_softmax(ref_logits, dim=-1)
    logq = Fn.log_softmax(lg, dim=-1)
    return float((logp.exp() * (logp - logq)).sum(-1).mean().item())


def run_q2_arm(model_f, device: str, data: dict, prompts: Sequence[Sequence[int]],
               k: int, seed: int, watchdog) -> dict:
    """Real O(L) restore screen + QPBO island selection + T1 Q2 PPL/identity."""
    import copy
    calib_ids = data["train_ids"][:256]
    _log_phase(watchdog, "q2-hess")
    hess = collect_block_hessians(model_f, device, calib_ids)
    frozen = {name: m.weight.detach().clone()
              for name, m in model_f.named_modules() if isinstance(m, nn.Linear)}
    t = torch.tensor([list(calib_ids)], dtype=torch.long, device=device)
    with torch.no_grad():
        ref_logits = model_f(t).logits[0].float()
    _log_phase(watchdog, "q2-all")
    model_q2 = copy.deepcopy(model_f)
    all_q2 = w4m.build_q2_banks(model_q2, islands=(), hessians=hess)
    install_q2_banks(model_q2, all_q2)
    base_kl = _kl_vs_bf16(model_q2, ref_logits, device, calib_ids)
    layer_names: dict = {}
    for name in all_q2:
        lid = _layer_id(name)
        if lid is not None:
            layer_names.setdefault(lid, []).append(name)
    layers = sorted(layer_names)
    unary = [0.0] * (max(layers) + 1)
    _log_phase(watchdog, "q2-screen")
    for lid in layers:
        watchdog.check(f"q2-screen-{lid}")
        saved = {}
        for name in layer_names[lid]:
            parent = model_q2.get_submodule(name.rsplit(".", 1)[0])
            child_name = name.rsplit(".", 1)[1]
            saved[name] = getattr(parent, child_name)
            lin = nn.Linear(frozen[name].shape[1], frozen[name].shape[0], bias=False)
            lin.weight.data.copy_(frozen[name])
            setattr(parent, child_name, lin.to(device))
        restored_kl = _kl_vs_bf16(model_q2, ref_logits, device, calib_ids)
        unary[lid] = max(0.0, base_kl - restored_kl)
        for name, mod in saved.items():
            parent = model_q2.get_submodule(name.rsplit(".", 1)[0])
            setattr(parent, name.rsplit(".", 1)[1], mod)
    top = sorted(range(len(unary)), key=lambda i: (-unary[i], i))[:12]
    cand = sorted(set([0] + top))
    pairwise = {}
    _log_phase(watchdog, "q2-pairs")
    for a in range(len(cand)):
        for b in range(a + 1, len(cand)):
            watchdog.check(f"q2-pair-{a}-{b}")
            li, lj = cand[a], cand[b]
            saved = {}
            for lid in (li, lj):
                for name in layer_names.get(lid, []):
                    parent = model_q2.get_submodule(name.rsplit(".", 1)[0])
                    child_name = name.rsplit(".", 1)[1]
                    saved[name] = getattr(parent, child_name)
                    lin = nn.Linear(frozen[name].shape[1], frozen[name].shape[0], bias=False)
                    lin.weight.data.copy_(frozen[name])
                    setattr(parent, child_name, lin.to(device))
            pair_kl = _kl_vs_bf16(model_q2, ref_logits, device, calib_ids)
            gain_pair = max(0.0, base_kl - pair_kl)
            pairwise[(li, lj)] = gain_pair - unary[li] - unary[lj]
            for name, mod in saved.items():
                parent = model_q2.get_submodule(name.rsplit(".", 1)[0])
                setattr(parent, name.rsplit(".", 1)[1], mod)
    sel = w4m.select_q2_islands(unary, pairwise, k=5, pinned=(0,), screen_top=12)
    _log_phase(watchdog, "q2-final", f"islands={sel['islands']}")
    model_isl = copy.deepcopy(model_f)
    q2banks = w4m.build_q2_banks(model_isl, islands=sel["islands"], hessians=hess)
    install_q2_banks(model_isl, q2banks)
    w4banks = {name: tw4.build_w4_op(frozen[name].float(), hessian=hess.get(name))
               for name in frozen if _layer_id(name) in sel["islands"]
               and frozen[name].shape[1] % 128 == 0 and frozen[name].shape[0] % 128 == 0}
    tw4.install_banks(model_isl, w4banks)
    ppl = {ds: eval_ppl(model_isl, device, ws) for ds, ws in data["ppl_windows"].items()}
    adapter = HFAdapter(model_isl, device)
    arm = eval_spec_arm(adapter, astra_chain_fn(
        astra.AstraRank4Head(model_f.config.hidden_size, n_taps=3, z_dim=256).to(device),
        model_f.get_output_embeddings().weight.detach(), adapter.taps_fn),
        prompts[:8], 24, k, seed=seed, coupled_prompts=0, watchdog=watchdog, label="q2-eval")
    adapter.remove_hooks()
    del model_q2, model_isl
    return {"islands": sel["islands"], "qpbo_gap": sel["gap"], "base_kl": base_kl,
            "unary_top": top, "ppl": ppl, "identity_mismatches": arm["greedy_mismatches"],
            "note": "Q2 speed timing gated behind local 3080 BN=128 + G3 fix (SOP-27)"}


# ---------------------------------------------------------------------------
# Orchestrator (called by the Modal worker; smoke path runs the same pipeline tiny)
# ---------------------------------------------------------------------------

def run_stage1(cfg: dict, watchdog) -> dict:
    """Full Stage-1 pipeline. cfg: smoke, target_mode, draft_mode, seed, steps, ..."""
    smoke = bool(cfg.get("smoke", False))
    seed = int(cfg.get("seed", SEED))
    device = "cuda" if torch.cuda.is_available() else "cpu"
    require(smoke or device == "cuda", "stage1: full run requires CUDA")
    torch.manual_seed(seed)
    verdict: dict = {"status": "RUNNING", "smoke": smoke, "seed": seed,
                     "target_mode": cfg.get("target_mode", "w4"),
                     "draft_mode": cfg.get("draft_mode", "both"), "gates": {}}
    steps = 20 if smoke else int(cfg.get("steps", 200))
    n_prompts = 8 if smoke else 64
    n_new = 16 if smoke else 48
    k = 5
    hidden = 64 if smoke else 2560
    telemetry = NvmlTelemetry()
    if device == "cuda":
        telemetry.start()
    adapter_f = None
    adapter_q = None
    try:
        _log_phase(watchdog, "load")
        if smoke:
            target_f = ToyCausalLM(seed=seed, device=device)
            target_q = target_f.quantized_clone(group=32)
            adapter_f = RecomputeAdapter(target_f)
            adapter_q = RecomputeAdapter(target_q)
            rng = np.random.default_rng(seed)
            train_ids = [int(x) for x in rng.integers(0, target_f.vocab, size=512)]
            prompts = [[int(x) for x in rng.integers(0, target_f.vocab, size=12)]
                       for _ in range(n_prompts)]
            E0 = target_f.E0
            tap_layers = (0, 1, 2)
            u_q, h_q = target_q.taps(train_ids)
            u_f, h_f = target_f.taps(train_ids)
            logits_q = target_q.logits(train_ids).half()
            logits_f = target_f.logits(train_ids).half()
            ppl = None
        else:
            from transformers import AutoModelForCausalLM, AutoTokenizer
            tokenizer = AutoTokenizer.from_pretrained(MODEL_ID)
            model_f = AutoModelForCausalLM.from_pretrained(
                MODEL_ID, dtype=torch.bfloat16, device_map=device)
            model_f.eval()
            data = prepare_data(cfg["cache_dir"], tokenizer)
            train_ids = data["train_ids"]
            prompts = data["prompts"]
            _log_phase(watchdog, "data")
            import copy
            w4_hess = collect_diag_hessians(model_f, device, train_ids, block=256)
            _log_phase(watchdog, "w4-calib", f"layers={len(w4_hess)} tokens={len(train_ids)}")
            model_q = copy.deepcopy(model_f)
            banks = tw4.build_w4_banks(model_q, hessians=w4_hess)
            del w4_hess
            n_repl = tw4.install_banks(model_q, banks)
            verdict["w4_linears_replaced"] = n_repl
            verdict["w4_quant_method"] = "h_diag_clip_ls"
            verdict["triton_w4_self_check"] = tw4.verify_triton_parity(
                next(iter(banks.values())))
            verdict["g6_split_table"] = tw4.qwen3_4b_split_table()
            _log_phase(watchdog, "w4-build", f"replaced={n_repl}")
            adapter_f = HFAdapter(model_f, device)
            adapter_q = HFAdapter(model_q, device)
            tap_layers = adapter_q.tap_layers
            E0 = model_f.get_output_embeddings().weight.detach()
            _log_phase(watchdog, "ppl:start")
            ppl = {"bf16": {ds: eval_ppl(model_f, device, ws)
                            for ds, ws in data["ppl_windows"].items()},
                   "w4": {ds: eval_ppl(model_q, device, ws)
                          for ds, ws in data["ppl_windows"].items()}}
            verdict["ppl"] = ppl
            _log_phase(watchdog, "ppl:done",
                       f"wt2={ppl['w4']['wt2']/ppl['bf16']['wt2']:.4f}x "
                       f"c4={ppl['w4']['c4']/ppl['bf16']['c4']:.4f}x")
            tq = extract_training_tensors(model_q, device, train_ids, tap_layers)
            tf = extract_training_tensors(model_f, device, train_ids, tap_layers)
            u_q, h_q, logits_q = tq["u"], tq["h"], tq["teacher_logits"]
            u_f, h_f, logits_f = tf["u"], tf["h"], tf["teacher_logits"]
            _log_phase(watchdog, "taps:done")
        _log_phase(watchdog, "train-astra:start")
        E0_q = target_q.E0 if smoke else E0
        head = astra.AstraRank4Head(hidden, n_taps=3, z_dim=64 if smoke else 256).to(device)
        astra_exit = torch.tensor(list(train_ids[1:]), dtype=torch.long, device=device)
        astra_curve = train_astra_head(head, E0_q, u_q[:-1], h_q[:-1], logits_q[1:],
                                       astra_exit, steps=steps,
                                       batch=128 if smoke else 512, seed=seed)
        head.eval()
        verdict["loss_curves"] = {"astra_loss": astra_curve}
        _log_phase(watchdog, "train-astra:done",
                   f"loss={astra_curve['initial']:.3f}->{astra_curve['final']:.3f}")
        counts = torch.bincount(torch.tensor(train_ids, dtype=torch.long),
                                minlength=E0.shape[0])
        draft_size = 256 if smoke else 16384
        vocab_map = w4m.build_draft_vocab(counts, draft_size)
        p0 = w4m.good_turing_p0(counts.tolist())
        verdict["good_turing_p0"] = p0
        emb_q = nn.Embedding(E0.shape[0], hidden)
        emb_q.weight.data.copy_(E0.to(emb_q.weight.dtype))
        emb_f = nn.Embedding(E0.shape[0], hidden)
        emb_f.weight.data.copy_(E0.to(emb_f.weight.dtype))
        group = 32 if smoke else 128
        torch.manual_seed(seed + 1)
        draft_q = w4m.ManifoldTreeDrafter(hidden, emb_q, draft_size, vocab_map,
                                          group=group, inter=2 * hidden).to(device)
        torch.manual_seed(seed + 1)
        draft_f = w4m.ManifoldTreeDrafter(hidden, emb_f, draft_size, vocab_map,
                                          group=group, inter=2 * hidden).to(device)
        verdict["loss_curves"]["draft_q_loss"] = train_manifold_drafter(
            draft_q, u_q, train_ids, logits_q, steps=steps, window=16 if smoke else 32,
            seed=seed + 2)
        verdict["loss_curves"]["draft_f_loss"] = train_manifold_drafter(
            draft_f, u_f, train_ids, logits_f, steps=steps, window=16 if smoke else 32,
            seed=seed + 2)
        draft_q.eval()
        draft_f.eval()
        draft_q.freeze_w4(use_triton=(device == "cuda"))
        draft_f.freeze_w4(use_triton=(device == "cuda"))
        _log_phase(watchdog, "train-drafters:done",
                   f"dq={verdict['loss_curves']['draft_q_loss']['final']:.3f} "
                   f"df={verdict['loss_curves']['draft_f_loss']['final']:.3f}")
        chain_astra_q = astra_chain_fn(head, E0_q, adapter_q.taps_fn)
        chain_q = manifold_chain_fn(draft_q, adapter_q.taps_fn)
        chain_f = manifold_chain_fn(draft_f, adapter_f.taps_fn)
        _log_phase(watchdog, "golds:start")
        golds_q = []
        for idx, p in enumerate(prompts):
            watchdog.check(f"golds_q[{idx}/{len(prompts)}]")
            golds_q.append(kv_greedy_rollout(adapter_q, p, n_new))
        _log_phase(watchdog, "golds_q:done", f"n={len(golds_q)}")
        golds_f = []
        for idx, p in enumerate(prompts):
            watchdog.check(f"golds_f[{idx}/{len(prompts)}]")
            golds_f.append(kv_greedy_rollout(adapter_f, p, n_new))
        _log_phase(watchdog, "golds_f:done", f"n={len(golds_f)}")
        arm_a = eval_spec_arm(adapter_q, chain_astra_q, prompts, n_new, k, seed=seed,
                              coupled_prompts=4, golds=golds_q, watchdog=watchdog,
                              label="eval-rank4")
        verdict["rank4"] = arm_a
        two = measure_2x2(adapter_q, adapter_f, chain_q, chain_f, prompts, n_new, k,
                          golds_q=golds_q, golds_f=golds_f, watchdog=watchdog)
        verdict["tau_2x2"] = two
        _log_phase(watchdog, "stopping:start")
        t_ver = 1.0
        t_draft = 0.12
        delta_t_ver = 0.02
        if not smoke:
            probe = graph_decode_bench(model_q, device, B=1, prefill=64, steps=16)
            t_ver = probe["ms_per_tok"] / 1000.0
            t_draft = t_ver * 0.12
            delta_t_ver = t_ver * 0.02
        profiles = arm_a["profiles"]
        weights = [1.0 / len(profiles)] * len(profiles)
        bakeoff = w4m.stopping_bakeoff(profiles, weights, t_draft, t_ver, delta_t_ver)
        verdict["stopping_bakeoff"] = bakeoff
        _log_phase(watchdog, "bench:warmup")
        # 1-prompt JIT warmup OUTSIDE timed/NVML windows; golds_q already precomputed.
        _w_new = min(4, n_new)
        kv_spec_rollout(adapter_q, chain_astra_q, prompts[0], _w_new, max(1, k))
        kv_spec_rollout(adapter_q, chain_q, prompts[0], _w_new, max(1, k))
        if torch.cuda.is_available():
            torch.cuda.synchronize()
        if smoke:
            bench = {"smoke": True,
                     "spec_rank4": spec_decode_bench(adapter_q, chain_astra_q,
                                                     [k] * len(prompts), prompts, n_new,
                                                     golds=golds_q, watchdog=watchdog),
                     "spec_manifold": spec_decode_bench(adapter_q, chain_q,
                                                        [k] * len(prompts), prompts, n_new,
                                                        golds=golds_q, watchdog=watchdog)}
            verdict["bench"] = bench
            verdict["zero_target_mismatch"] = (
                arm_a["greedy_mismatches"] == 0 and arm_a["coupled_mismatches"] == 0
                and all(c["greedy_mismatches"] == 0 for c in two["cells"].values())
                and bench["spec_rank4"]["mismatches"] == 0
                and bench["spec_manifold"]["mismatches"] == 0)
            verdict["status"] = "PASS" if verdict["zero_target_mismatch"] else "FAIL"
        else:
            bench_n = min(16, len(prompts))
            bench_prompts = prompts[:bench_n]
            bench_golds_q = golds_q[:bench_n]
            depths = [max(1, bakeoff["global_depths"][i % len(bakeoff["global_depths"])])
                      for i in range(bench_n)]
            engines = {
                "bf16_b1": lambda: graph_decode_bench(model_f, device, 1),
                "w4_b1": lambda: graph_decode_bench(model_q, device, 1),
                "bf16_b16": lambda: graph_decode_bench(model_f, device, 16),
                "w4_b16": lambda: graph_decode_bench(model_q, device, 16),
                "spec_rank4": lambda: spec_decode_bench(adapter_q, chain_astra_q,
                                                        depths, bench_prompts, n_new,
                                                        golds=bench_golds_q,
                                                        watchdog=watchdog),
                "spec_manifold": lambda: spec_decode_bench(adapter_q, chain_q,
                                                           depths, bench_prompts, n_new,
                                                           golds=bench_golds_q,
                                                           watchdog=watchdog),
            }
            bench = rotated_bench_windows(engines, telemetry, rounds=3, watchdog=watchdog)
            verdict["bench"] = bench
            med = {name: b["median"] for name, b in bench.items()}
            metrics = {
                "zero_target_mismatch": (
                    arm_a["greedy_mismatches"] == 0 and arm_a["coupled_mismatches"] == 0
                    and all(c["greedy_mismatches"] == 0 for c in two["cells"].values())
                    and med["spec_rank4"]["mismatches"] == 0
                    and med["spec_manifold"]["mismatches"] == 0),
                "greedy_mismatches": arm_a["greedy_mismatches"],
                "coupled_mismatches": arm_a["coupled_mismatches"],
                "bf16_ppl": ppl["bf16"], "w4_ppl": ppl["w4"],
                "e2e_tok_per_s": {"bf16": med["bf16_b1"]["tok_per_s"],
                                  "w4": med["w4_b1"]["tok_per_s"],
                                  "spec_rank4": med["spec_rank4"]["tok_per_s"],
                                  "spec_manifold": med["spec_manifold"]["tok_per_s"]},
                "tok_per_j": {name: med[name].get("tok_per_j", 0.0)
                              for name in ("bf16_b1", "spec_rank4", "spec_manifold")},
                "tau_2x2": two, "rank4": arm_a,
                "loss_curves": verdict["loss_curves"],
                "spent_usd": watchdog.spent_usd(),
            }
            metrics["tok_per_j"]["bf16"] = metrics["tok_per_j"].pop("bf16_b1")
            gate_report = compute_verdict_gates(metrics)
            verdict["gates"] = gate_report["gates"]
            verdict["promotion"] = gate_report["promotion"]
            verdict["status"] = gate_report["status"]
            _log_phase(watchdog, "verdict",
                       f"status={verdict['status']} promotion={verdict['promotion']}")
            if verdict["target_mode"] in ("q2_islands", "both"):
                _log_phase(watchdog, "q2-arm")
                verdict["q2_arm"] = run_q2_arm(model_f, device, data, prompts, k,
                                               seed, watchdog)
    except Exception as exc:
        verdict["status"] = "FAIL"
        verdict["error"] = repr(exc)
    finally:
        if adapter_f is not None:
            adapter_f.remove_hooks()
        if adapter_q is not None:
            adapter_q.remove_hooks()
        verdict["elapsed_s"] = watchdog.elapsed_s()
        verdict["spent_usd"] = watchdog.spent_usd()
        if device == "cuda":
            verdict["telemetry"] = telemetry.stop()
    return verdict
