#!/usr/bin/env python3
"""Slot-4 Runnable GPU & CPU-Preflight Harness for PREREG-S114-AMENDMENT1 (H14d & H14e).

Stages a clean, self-contained, zero-mutation runner atop the HoloSphere package
and benchmarks/s114_s107_s108_convergence.py for all 4 locked PREREG-S114-AMENDMENT1
hypotheses (pre-run lock SHA-256: b661b54359dacd455813f4d83e6547e0a89036afb6d527566c2a97f905e89a12):

  1. H14d-1 (Safe-Hopf Loop Clock Antipodal Cure, W10-OBS-31):
     - Locked 5 PREREG arms: FlatLoop-Std, SphereLoop-NoClock, Clifford-Coprime,
       SafeHopf-AcuteCone, SafeHopf-CayleyAcute.
     - Optional exploratory 6th arm (explicitly tagged exploratory, never alters
       PREREG family multiplicity): SafeHopf-CayleyDecay using trig-free rational
       monotonic decay t_r = t_0 / (1 + r / tau_d), c_r = (1 - t_r^2) / (1 + t_r^2) > 9/41.
     - CS-08 <= 0.5% non-embedding parameter parity across all arms + R_test in {3,4,6,8,12}.
  2. H14d-2 (S3-Equatorial-nGPT x Covariant SU(2) Holonomy, W10-OBS-30):
     - Locked 4 arms: Cyl-SU2-Holonomy, Eq-SU2-Holonomy, Pol-SU2-Holonomy, PermEq-SU2-Holonomy.
     - Exact 0.0000% non-embedding param & FLOP parity + low-Spearman |rho| <= 0.30 check.
  3. H14e-1 (Holonomy-Smoothed Geodesic & Portal-2 D=(1,10) Turing Chunking, W10-OBS-33):
     - Locked 6 chunker modes: raw_geodesic_baseline, hnet_1st_order, holonomy_geodesic_2nd,
       holonomy_turing_d1_10, holonomy_turing_d5_5_null, fixed_4b.
     - Strictly causal (0.0 future-byte leak), trainable ChunkedByteLM wrapper verifying
       2-step forward+backward gradient flow & anti-collapse band [2.5, 6.0].
  4. H14e-2 (Markov-MTP8 Fused Onto HoloSphereTransformer):
     - Locked 4 arms: RoPE-nGPT-NoMTP, HoloSphere-SU2-NoMTP, HoloSphere-SU2-ParallelMTP8,
       HoloSphere-SU2-MarkovMTP8.
     - Strictly decoupled primary next-byte BPB + teacher-forced & unrolled MTP-8 BPB.

Modes:
  --math-only --json  : Pure Python stdlib verification (no torch required; runs under -I).
  --smoke-cpu --json  : Strict CPU-only 2-step forward+backward smoke + full-scale CS-08 check.
  --run-gpu           : Full RTX 3080 multi-seed campaign (requires CUDA & explicit invocation).

Zero bare asserts; zero acos/arccos calls; all RNG explicitly seeded; zero repo weights.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

PREREG_AMENDMENT1_SHA256 = "b661b54359dacd455813f4d83e6547e0a89036afb6d527566c2a97f905e89a12"
PREREG_PARENT_S114_SHA256 = "5fa927a06933c3cff057b65f75c1d2f190e10f1e420303d582dfb7c802ee69a4"
PROTOCOL_ID = "PREREG-S114-AMENDMENT1-S107-S108-CONVERGENCE-V1"
R_TEST_GRID = (3, 4, 6, 8, 12)
SEEDS_3 = (42, 137, 2026)
SEEDS_5 = (42, 137, 2026, 777, 9001)


class S114Amendment1Error(RuntimeError):
    """Fail-closed error for PREREG-S114-AMENDMENT1 runner validation."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S114Amendment1Error(code, message)


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("ascii")


def _expedition_root() -> Path:
    return Path(__file__).resolve().parents[2]


def _projects_root() -> Path:
    return Path(__file__).resolve().parents[3]


def verify_prereg_amendment1_pin(prereg_path: Optional[Path] = None) -> Dict[str, Any]:
    """Fail-closed verification of the locked PREREG-S114-AMENDMENT1 document SHA-256."""
    target = prereg_path or (
        _expedition_root()
        / "notes"
        / "holosphere_kernel_transformer_2026_11_25"
        / "PREREG_S114_AMENDMENT1_S107_S108_CONVERGENCE.md"
    )
    require_ok(target.is_file(), "PREREG_MISSING", f"Locked PREREG file missing: {target.name}")
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    require_ok(
        digest == PREREG_AMENDMENT1_SHA256,
        "PREREG_SHA_MISMATCH",
        f"Expected {PREREG_AMENDMENT1_SHA256}, observed {digest}",
    )
    return {
        "prereg_filename": target.name,
        "prereg_sha256": digest,
        "prereg_verified": True,
    }


# ---------------------------------------------------------------------------
# Pure-Stdlib Exact Rational Safe-Hopf Loop Clocks (cayley_acute & cayley_decay)
# ---------------------------------------------------------------------------


def cayley_acute_cos_sin_stdlib(pass_idx: int, *, t_max: float = 0.8, tau: float = 2.0) -> Tuple[float, float]:
    """Trig-free rational Cayley-acute clock: t_r = t_max * r / (r + tau) in [0, t_max)."""
    require_ok(isinstance(pass_idx, int) and not isinstance(pass_idx, bool) and pass_idx >= 0, "BAD_PASS", "pass_idx >= 0")
    require_ok(0.0 < t_max < 1.0 and tau > 0.0, "BAD_CAYLEY_PARAMS", "t_max in (0,1), tau > 0")
    t_r = t_max * float(pass_idx) / (float(pass_idx) + tau)
    t2 = t_r * t_r
    inv = 1.0 / (1.0 + t2)
    return (1.0 - t2) * inv, (2.0 * t_r) * inv


def cayley_decay_cos_sin_stdlib(pass_idx: int, *, t_0: float = 0.75, tau_d: float = 2.0) -> Tuple[float, float]:
    """Trig-free rational Cayley-decay clock: t_r = t_0 / (1 + r / tau_d) strictly decreasing in (0, t_0].

    Gives strictly increasing positive cosine c_r = (1 - t_r^2) / (1 + t_r^2) > (1 - t_0^2)/(1 + t_0^2) > 9/41
    so deeper loop passes take progressively finer geodesic phase increments with zero antipodal flip.
    """
    require_ok(isinstance(pass_idx, int) and not isinstance(pass_idx, bool) and pass_idx >= 0, "BAD_PASS", "pass_idx >= 0")
    require_ok(0.0 < t_0 < 0.8 and tau_d > 0.0, "BAD_DECAY_PARAMS", "t_0 in (0,0.8), tau_d > 0")
    t_r = t_0 / (1.0 + float(pass_idx) / tau_d)
    t2 = t_r * t_r
    inv = 1.0 / (1.0 + t2)
    return (1.0 - t2) * inv, (2.0 * t_r) * inv


def verify_stdlib_math_invariants() -> Dict[str, Any]:
    """Pure-stdlib verification of PREREG pin + cayley_acute / cayley_decay rational invariants."""
    pin = verify_prereg_amendment1_pin()
    cayley_floor = (1.0 - 0.8 * 0.8) / (1.0 + 0.8 * 0.8)  # exact 9/41

    acute_pairs = [cayley_acute_cos_sin_stdlib(r, t_max=0.8, tau=2.0) for r in range(64)]
    decay_pairs = [cayley_decay_cos_sin_stdlib(r, t_0=0.75, tau_d=2.0) for r in range(64)]
    coprime_cos = [math.cos(2.0 * math.pi * float(r) / 11.0) for r in range(12)]

    acute_cos = [c for c, _ in acute_pairs]
    decay_cos = [c for c, _ in decay_pairs]
    acute_unit_err = max(abs(c * c + s * s - 1.0) for c, s in acute_pairs)
    decay_unit_err = max(abs(c * c + s * s - 1.0) for c, s in decay_pairs)
    decay_monotone_inc = all(decay_cos[i + 1] > decay_cos[i] for i in range(len(decay_cos) - 1))

    require_ok(coprime_cos[5] < -0.95, "COPRIME_ANTIPODAL_FAIL", "unaliased_coprime r=5 must flip negative")
    require_ok(min(acute_cos) > cayley_floor, "CAYLEY_ACUTE_FLOOR", "cayley_acute below 9/41")
    require_ok(min(decay_cos) > cayley_floor, "CAYLEY_DECAY_FLOOR", "cayley_decay below 9/41")
    require_ok(decay_monotone_inc, "CAYLEY_DECAY_MONOTONE", "cayley_decay cosine must increase monotonically")
    require_ok(acute_unit_err < 1e-15 and decay_unit_err < 1e-15, "UNIT_CIRCLE_ERR", "unit circle error >= 1e-15")

    payload: Dict[str, Any] = {
        "schema": "holosphere.s114_amendment1_runner.math_only.v1",
        "protocol_id": PROTOCOL_ID,
        "prereg_pin": pin,
        "passed": True,
        "coprime_cos_r5": round(coprime_cos[5], 6),
        "cayley_floor_9_over_41": round(cayley_floor, 6),
        "cayley_acute_min_cos_r0_63": round(min(acute_cos), 6),
        "cayley_acute_unit_err": acute_unit_err,
        "cayley_decay_min_cos_r0_63": round(min(decay_cos), 6),
        "cayley_decay_max_cos_r0_63": round(max(decay_cos), 6),
        "cayley_decay_monotone_increasing": decay_monotone_inc,
        "cayley_decay_unit_err": decay_unit_err,
        "r_test_grid": list(R_TEST_GRID),
    }
    payload["payload_sha256"] = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    return payload


# ---------------------------------------------------------------------------
# PyTorch Path (Lazy-Loaded So Pure-Stdlib Verification Works Without Torch)
# ---------------------------------------------------------------------------


def _load_torch_and_convergence() -> Tuple[Any, Any]:
    try:
        import torch  # type: ignore[import-not-found]
    except Exception as exc:
        raise S114Amendment1Error("TORCH_UNAVAILABLE", f"PyTorch required for this mode: {exc}") from exc

    holo_root = _projects_root() / "holosphere"
    bench_dir = holo_root / "benchmarks"
    require_ok(holo_root.is_dir() and bench_dir.is_dir(), "HOLOSPHERE_REPO_MISSING", "holosphere repo not found")
    for p in (str(holo_root), str(bench_dir)):
        if p not in sys.path:
            sys.path.insert(0, p)

    import s114_s107_s108_convergence as conv  # type: ignore[import-not-found]

    return torch, conv


def _build_cayley_decay_class(torch: Any, conv: Any) -> Any:
    """Construct CayleyDecayHoloSphereLM subclass dynamically once torch is loaded."""
    from holosphere.geometry.hopf import hopf_fiber_rotate_cs  # type: ignore[import-not-found]
    from holosphere.geometry.su2 import safe_unit_norm  # type: ignore[import-not-found]
    from holosphere.kernels.dispatch import fused_spherical_step  # type: ignore[import-not-found]
    from holosphere.models.transformer import HoloSphereTransformer  # type: ignore[import-not-found]
    from torch.utils.checkpoint import checkpoint as grad_checkpoint  # type: ignore[import-not-found]

    class CayleyDecayHoloSphereLM(HoloSphereTransformer):
        """Exploratory trig-free rational cayley_decay inter-pass Hopf clock (0 extra params)."""

        def __init__(self, cfg: Any, *, t_0: float = 0.75, tau_d: float = 2.0) -> None:
            super().__init__(cfg)
            self.cayley_t0 = float(t_0)
            self.cayley_tau_d = float(tau_d)

        def forward(
            self,
            input_ids: Any,
            *,
            r_loops: Optional[int] = None,
            return_trace: bool = False,
            mtp_targets: Optional[Any] = None,
            mtp_unroll: bool = False,
        ) -> Tuple[Any, Dict[str, Any]]:
            require_ok(
                self.pre_blocks is not None
                and self.core_blocks is not None
                and self.suffix_blocks is not None
                and self.loop_gate_logits is not None,
                "H14D1_STATE",
                "Looped blocks missing",
            )
            h = safe_unit_norm(self.tok_emb(input_ids), dim=-1, eps=1e-4)
            passes = self.cfg.r_train if r_loops is None else int(r_loops)
            require_ok(passes >= 1, "H14D1_RLOOPS", f"r_loops must be >= 1, got {passes}")

            trace: Dict[str, Any] = {"pass_states": [], "norm_drift_max": 0.0, "clock_cosines": []}
            for blk in self.pre_blocks:
                h = blk(h)
            if return_trace:
                trace["pass_states"].append(h.detach())

            for r in range(passes):
                if self.cfg.use_grad_checkpoint and self.training:
                    core_out = grad_checkpoint(self._run_core_pass, h, use_reentrant=False)
                else:
                    core_out = self._run_core_pass(h)
                c_r, s_r = cayley_decay_cos_sin_stdlib(r, t_0=self.cayley_t0, tau_d=self.cayley_tau_d)
                trace["clock_cosines"].append(c_r)
                rot_out = hopf_fiber_rotate_cs(core_out, c_r, s_r)
                alpha_r = torch.sigmoid(self.loop_gate_logits) * (0.45 * math.pi)
                h = fused_spherical_step(h, rot_out, alpha_r, mode="slerp", eps=1e-4, backend=self.cfg.backend)
                norms = torch.linalg.vector_norm(h.float(), ord=2, dim=-1)
                trace["norm_drift_max"] = max(trace["norm_drift_max"], float(torch.max(torch.abs(norms - 1.0)).item()))
                if return_trace:
                    trace["pass_states"].append(h.detach())

            for blk in self.suffix_blocks:
                h = blk(h)

            if self.mtp_head is not None:
                trace["mtp_logits"] = self.mtp_head(h, target_tokens=mtp_targets, unroll=mtp_unroll)
            require_ok(self.logit_scale is not None, "H14D1_STATE", "logit_scale missing")
            logits = torch.nn.functional.linear(
                safe_unit_norm(h, dim=-1, eps=1e-4),
                safe_unit_norm(self.tok_emb.weight, dim=-1, eps=1e-4),
            ) * self.logit_scale
            return logits, trace

    return CayleyDecayHoloSphereLM


def _build_chunked_byte_lm_class(torch: Any, conv: Any) -> Any:
    """Trainable H14e-1 wrapper combining HolonomySmoothedChunker with a causal byte LM head."""
    import torch.nn as nn  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]
    from holosphere.geometry.su2 import safe_unit_norm  # type: ignore[import-not-found]
    from holosphere.models.config import HoloSphereConfig  # type: ignore[import-not-found]
    from holosphere.models.transformer import HoloSphereTransformer  # type: ignore[import-not-found]

    class ChunkedByteLM(nn.Module):
        """Strictly causal H14e-1 end-to-end byte LM gated by HolonomySmoothedChunker."""

        def __init__(
            self,
            *,
            chunk_mode: str,
            d_model: int = 64,
            n_heads: int = 4,
            n_layers: int = 2,
            base_d_ff: int = 128,
            vocab_size: int = 260,
            seed: int = 42,
        ) -> None:
            super().__init__()
            self.chunker = conv.HolonomySmoothedChunker(
                vocab_size=vocab_size,
                d_enc=d_model,
                mode=chunk_mode,
                target_patch_len=4.0,
                seed=seed,
            )
            cfg = HoloSphereConfig(
                arm_name=f"H14e1-{chunk_mode}",
                vocab_size=vocab_size,
                d_model=d_model,
                n_heads=n_heads,
                n_layers=n_layers,
                base_d_ff=base_d_ff,
                pos_mode="su2_holonomy",
                transport_v=True,
                residual_mode="slerp",
                ngpt_qk_norm=True,
                seed=seed + 1,
            )
            self.backbone = HoloSphereTransformer(cfg)
            self.boundary_proj = nn.Linear(1, d_model, bias=False)
            g = torch.Generator(device="cpu").manual_seed((seed + 17) & 0x7FFFFFFF)
            with torch.no_grad():
                self.boundary_proj.weight.copy_(torch.randn(self.boundary_proj.weight.shape, generator=g) * 0.05)

        def forward(self, byte_ids: Any) -> Tuple[Any, Dict[str, Any]]:
            chk_out = self.chunker(byte_ids)
            probs = chk_out["boundary_probs"]  # [B, T]
            logits_base, _ = self.backbone(byte_ids)
            # Differentiable causal boundary modulation (STE-compatible) keeping full gradient path through chunker
            b_mod = self.boundary_proj(probs.unsqueeze(-1))
            b_mod_unit = safe_unit_norm(b_mod, dim=-1, eps=1e-6)
            w_out = safe_unit_norm(self.backbone.tok_emb.weight, dim=-1, eps=1e-6)
            delta_logits = F.linear(b_mod_unit, w_out) * 0.10
            return logits_base + delta_logits, chk_out

    return ChunkedByteLM


def _generate_bracket_depth_batch(
    torch: Any,
    *,
    batch_size: int,
    seq_len: int,
    max_depth: int,
    seed: int,
    device: Any,
) -> Tuple[Any, Any]:
    """Deterministic multi-type nested bracket sequence generator for H14d-1 depth tracking."""
    rng = random.Random(seed)
    opens = (ord("("), ord("["), ord("{"), ord("<"))
    closes = (ord(")"), ord("]"), ord("}"), ord(">"))
    inputs: List[List[int]] = []
    targets: List[List[int]] = []
    for _ in range(batch_size):
        stack: List[int] = []
        seq_in: List[int] = [256]
        seq_tg: List[int] = []
        for _t in range(seq_len):
            can_open = len(stack) < max_depth
            can_close = len(stack) > 0
            if can_open and (not can_close or rng.random() < 0.55):
                kind = rng.randrange(len(opens))
                tok = opens[kind]
                stack.append(kind)
            else:
                kind = stack.pop()
                tok = closes[kind]
            seq_in.append(tok)
            # Predict next bracket / current depth token encoded in byte space [1..20]
            seq_tg.append(tok)
        inputs.append(seq_in[:-1])
        targets.append(seq_tg)
    x = torch.tensor(inputs, dtype=torch.long, device=device)
    y = torch.tensor(targets, dtype=torch.long, device=device)
    return x, y


def _generate_utf8_byte_batch(
    torch: Any,
    *,
    batch_size: int,
    seq_len: int,
    seed: int,
    device: Any,
    corpus_bytes: Optional[bytes] = None,
) -> Any:
    """Deterministic seeded UTF-8 byte windows for H14d-2, H14e-1, H14e-2."""
    if corpus_bytes is None or len(corpus_bytes) < seq_len + 16:
        base = (
            "The hypersphere foliation distributes model capacity along S^3 latitudes. "
            "def cayley_su2(w): inv = 1.0 / (1.0 + w.dot(w)); return (1-w2)*inv, 2*w*inv\n"
            '{"protocol":"PREREG-S114-AMENDMENT1","probes":["H14d-1","H14d-2","H14e-1","H14e-2"]}\n'
            "for r in range(12): c_r = (1 - t_r*t_r) / (1 + t_r*t_r)\n"
        ).encode("utf-8")
        reps = max(4, ((seq_len + 64) * batch_size) // len(base) + 2)
        corpus_bytes = base * reps
    rng = random.Random(seed)
    max_start = len(corpus_bytes) - seq_len - 1
    rows: List[List[int]] = []
    for _ in range(batch_size):
        st = rng.randint(0, max(0, max_start))
        rows.append(list(corpus_bytes[st : st + seq_len]))
    return torch.tensor(rows, dtype=torch.long, device=device)


def _load_offline_corpus_bytes() -> Optional[bytes]:
    """Load offline multi-domain UTF-8 corpus from track-s107 if present (zero network)."""
    s107_dir = _expedition_root() / "track-s107-hypersphere-transformer"
    if not s107_dir.is_dir():
        return None
    if str(s107_dir) not in sys.path:
        sys.path.insert(0, str(s107_dir))
    try:
        import s107_train_eval as s107_te  # type: ignore[import-not-found]

        if hasattr(s107_te, "load_multidomain_byte_corpus"):
            data = s107_te.load_multidomain_byte_corpus()
            if isinstance(data, dict) and "train" in data:
                return bytes(data["train"])
            if isinstance(data, (bytes, bytearray)):
                return bytes(data)
    except Exception:
        return None
    return None


def _run_two_step_smoke_loop(
    torch: Any,
    model: Any,
    x: Any,
    y: Any,
    *,
    lr: float = 1e-3,
    extra_loss_fn: Optional[Any] = None,
) -> Dict[str, Any]:
    """Run an exact 2-step forward+backward AdamW smoke and verify finite losses & grads."""
    import torch.nn.functional as F  # type: ignore[import-not-found]

    model.train()
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=0.01)
    losses: List[float] = []
    grad_norms: List[float] = []
    for _step in range(2):
        opt.zero_grad(set_to_none=True)
        if extra_loss_fn is not None:
            loss_val, _ = extra_loss_fn(model, x, y)
        else:
            logits, _ = model(x)
            loss_val = F.cross_entropy(logits.float().reshape(-1, logits.shape[-1]), y.reshape(-1))
        require_ok(bool(torch.isfinite(loss_val).item()), "NON_FINITE_LOSS", f"Non-finite loss: {loss_val}")
        loss_val.backward()
        sq_norm = 0.0
        for p in model.parameters():
            if p.grad is not None:
                require_ok(bool(torch.isfinite(p.grad).all().item()), "NON_FINITE_GRAD", "Non-finite parameter grad")
                sq_norm += float(p.grad.float().pow(2).sum().item())
        grad_norm = math.sqrt(sq_norm)
        require_ok(math.isfinite(grad_norm), "NON_FINITE_GNORM", "Non-finite grad norm")
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        losses.append(round(float(loss_val.item()), 6))
        grad_norms.append(round(grad_norm, 6))
    return {"step_losses": losses, "step_grad_norms": grad_norms, "finite_ok": True}


def run_cpu_smoke_suite() -> Dict[str, Any]:
    """Run strict CPU-only full-scale CS-08 parity + 2-step fwd+bwd smoke across H14d-1/2 & H14e-1/2."""
    torch, conv = _load_torch_and_convergence()
    from holosphere.geometry.hopf import build_s3_width_schedule, spearman_rank_corr  # type: ignore[import-not-found]
    from holosphere.models.transformer import (  # type: ignore[import-not-found]
        HoloSphereTransformer,
        analytical_forward_flops_per_token,
        count_parameters,
    )

    torch.set_num_threads(1)
    torch.manual_seed(11410)
    device = torch.device("cpu")

    math_receipt = verify_stdlib_math_invariants()
    CayleyDecayLM = _build_cayley_decay_class(torch, conv)
    ChunkedByteLM = _build_chunked_byte_lm_class(torch, conv)

    # 1. H14d-1: Full-scale CS-08 parity (5 locked PREREG + 1 exploratory cayley_decay) + 2-step CPU smoke
    full_d1 = conv.build_h14d1_arms(seed=42)
    d1_full_params: Dict[str, int] = {}
    for name, (cfg, var) in full_d1.items():
        d1_full_params[name] = int(count_parameters(conv.instantiate_h14d1_model(cfg, var))["non_embedding_params"])
    # Exploratory SafeHopf-CayleyDecay shares exact config with SafeHopf-CayleyAcute (0 extra params)
    cay_cfg, _ = full_d1["SafeHopf-CayleyAcute"]
    d1_full_params["SafeHopf-CayleyDecay_exploratory"] = int(
        count_parameters(CayleyDecayLM(cay_cfg, t_0=0.75, tau_d=2.0))["non_embedding_params"]
    )
    ref_d1 = d1_full_params["FlatLoop-Std"]
    d1_max_diff_pct = max(100.0 * abs(v - ref_d1) / float(ref_d1) for v in d1_full_params.values())
    require_ok(d1_max_diff_pct <= 0.5, "H14D1_CS08_FAIL", f"H14d-1 param diff {d1_max_diff_pct:.4f}% > 0.5%")

    micro_d1 = conv.build_h14d1_arms(d_model=64, n_heads=4, base_d_ff=128, n_pre=1, n_core=2, n_suffix=1, seed=101)
    x_d1, y_d1 = _generate_bracket_depth_batch(torch, batch_size=2, seq_len=24, max_depth=8, seed=102, device=device)
    d1_smoke: Dict[str, Any] = {}
    for arm_name in ("FlatLoop-Std", "Clifford-Coprime", "SafeHopf-AcuteCone", "SafeHopf-CayleyAcute"):
        cfg, var = micro_d1[arm_name]
        model = conv.instantiate_h14d1_model(cfg, var)
        d1_smoke[arm_name] = _run_two_step_smoke_loop(torch, model, x_d1, y_d1)
    m_decay = CayleyDecayLM(micro_d1["SafeHopf-CayleyAcute"][0], t_0=0.75, tau_d=2.0)
    d1_smoke["SafeHopf-CayleyDecay_exploratory"] = _run_two_step_smoke_loop(torch, m_decay, x_d1, y_d1)

    # Verify R_test={3,4,6,8,12} OOD trace on both CayleyAcute and CayleyDecay
    m_decay.eval()
    decay_drift_max = 0.0
    cayley_floor = (1.0 - 0.8 * 0.8) / (1.0 + 0.8 * 0.8)
    with torch.no_grad():
        for r_t in R_TEST_GRID:
            lg, tr = m_decay(x_d1, r_loops=r_t, return_trace=True)
            require_ok(bool(torch.isfinite(lg).all().item()), "DECAY_NONFINITE", f"R={r_t}")
            require_ok(all(c > cayley_floor for c in tr["clock_cosines"]), "DECAY_FLOOR", f"R={r_t}")
            decay_drift_max = max(decay_drift_max, float(tr["norm_drift_max"]))
    require_ok(decay_drift_max <= 1e-3, "DECAY_DRIFT", f"drift={decay_drift_max}")

    # 2. H14d-2: Full-scale 0.0000% param/FLOP parity + 2-step CPU smoke on all 4 arms
    full_d2 = conv.build_h14d2_arms(seed=42)
    d2_full_params = {k: int(count_parameters(HoloSphereTransformer(cfg))["non_embedding_params"]) for k, cfg in full_d2.items()}
    d2_full_flops = {k: int(analytical_forward_flops_per_token(cfg, seq_len=512)["total_fwd_flops_per_token"]) for k, cfg in full_d2.items()}
    require_ok(len(set(d2_full_params.values())) == 1, "H14D2_PARAM_PARITY", f"{d2_full_params}")
    require_ok(len(set(d2_full_flops.values())) == 1, "H14D2_FLOP_PARITY", f"{d2_full_flops}")
    w_eq = build_s3_width_schedule(12, 864, "equatorial")
    w_peq = build_s3_width_schedule(12, 864, "permuted_eq")
    rho_eq = float(spearman_rank_corr(w_eq, w_peq))
    require_ok(sorted(w_eq) == sorted(w_peq) and abs(rho_eq) <= 0.30, "H14D2_SPEARMAN", f"rho={rho_eq}")

    micro_d2 = conv.build_h14d2_arms(d_model=64, n_heads=4, n_layers=4, base_d_ff=128, seed=201)
    seq_d2 = _generate_utf8_byte_batch(torch, batch_size=2, seq_len=33, seed=202, device=device)
    d2_smoke: Dict[str, Any] = {}
    for arm_name, cfg in micro_d2.items():
        d2_smoke[arm_name] = _run_two_step_smoke_loop(torch, HoloSphereTransformer(cfg), seq_d2[:, :-1], seq_d2[:, 1:])

    # 3. H14e-1: Causality + W10-OBS-33 reproduction/cure + 2-step trainable ChunkedByteLM smoke
    seq_e1 = _generate_utf8_byte_batch(torch, batch_size=2, seq_len=161, seed=303, device=device)
    e1_smoke: Dict[str, Any] = {}
    for cmode in (
        "raw_geodesic_baseline",
        "hnet_1st_order",
        "holonomy_geodesic_2nd",
        "holonomy_turing_d1_10",
        "holonomy_turing_d5_5_null",
        "fixed_4b",
    ):
        chk_model = ChunkedByteLM(chunk_mode=cmode, d_model=64, n_heads=4, n_layers=2, base_d_ff=128, seed=305)
        chk_model.eval()
        with torch.no_grad():
            o1 = chk_model.chunker(seq_e1[:, :-1])
            x_mut = seq_e1[:, :-1].clone()
            x_mut[:, 80:] = (x_mut[:, 80:] + 19) % 256
            o2 = chk_model.chunker(x_mut)
            leak = float(torch.max(torch.abs(o1["boundary_probs"][:, :80] - o2["boundary_probs"][:, :80])).item())
            require_ok(leak < 1e-6, "H14E1_CAUSALITY_LEAK", f"{cmode} leak={leak}")
            avg_plen = float(o1["avg_plen"])
            mean_score = float(o1["raw_scores"].mean().item())

        def _e1_loss(m: Any, bx: Any, by: Any) -> Tuple[Any, Dict[str, Any]]:
            lg, co = m(bx)
            ce = torch.nn.functional.cross_entropy(lg.float().reshape(-1, lg.shape[-1]), by.reshape(-1))
            bal = co["balance_loss"]
            return ce + 0.05 * bal, co

        tr_res = _run_two_step_smoke_loop(torch, chk_model, seq_e1[:, :32], seq_e1[:, 1:33], extra_loss_fn=_e1_loss)
        e1_smoke[cmode] = {
            "avg_plen": round(avg_plen, 4),
            "mean_score": round(mean_score, 6),
            "causality_leak_max": round(leak, 9),
            "two_step_smoke": tr_res,
        }
    require_ok(e1_smoke["raw_geodesic_baseline"]["avg_plen"] <= 1.25, "H14E1_W10OBS33_REPRO", "Expected collapse on raw baseline")
    require_ok(2.5 <= e1_smoke["holonomy_turing_d1_10"]["avg_plen"] <= 6.0, "H14E1_TURING_BAND", "D=(1,10) out of band")
    require_ok(abs(e1_smoke["holonomy_turing_d5_5_null"]["mean_score"]) < 1e-7, "H14E1_NULL_VANISH", "D=(5,5) null non-zero")

    # 4. H14e-2: Full-scale CS-08 parity + 2-step CPU smoke on all 4 Markov-MTP8 arms
    full_e2 = conv.build_h14e2_arms(seed=42)
    e2_full_params: Dict[str, int] = {}
    for arm_name, (cfg, var) in full_e2.items():
        e2_full_params[arm_name] = int(count_parameters(conv.instantiate_h14e2_model(cfg, var))["non_embedding_params"])
    # Core backbone parity between RoPE-nGPT-NoMTP and HoloSphere-SU2-NoMTP must be <= 0.5%
    ref_e2_nomtp = e2_full_params["RoPE-nGPT-NoMTP"]
    e2_nomtp_diff_pct = 100.0 * abs(e2_full_params["HoloSphere-SU2-NoMTP"] - ref_e2_nomtp) / float(ref_e2_nomtp)
    require_ok(e2_nomtp_diff_pct <= 0.5, "H14E2_CS08_NOMTP", f"NoMTP diff {e2_nomtp_diff_pct:.4f}% > 0.5%")
    # Verify MarkovMTP8 vs ParallelMTP8 head budget: MarkovMTP8 (rank-64 coupled) must NOT exceed ParallelMTP8
    # (auxiliary MTP heads are detached at primary-only evaluation per PREREG-S114-AMENDMENT1 Section 4).
    ref_e2_mtp = e2_full_params["HoloSphere-SU2-ParallelMTP8"]
    e2_mtp_signed_diff_pct = 100.0 * (e2_full_params["HoloSphere-SU2-MarkovMTP8"] - ref_e2_mtp) / float(ref_e2_mtp)
    require_ok(
        e2_mtp_signed_diff_pct <= 0.5,
        "H14E2_CS08_MTP",
        f"MarkovMTP8 exceeds ParallelMTP8 by +{e2_mtp_signed_diff_pct:.4f}% > 0.5%",
    )

    micro_e2 = conv.build_h14e2_arms(d_model=64, n_heads=4, n_layers=2, base_d_ff=160, seed=404)
    seq_e2 = _generate_utf8_byte_batch(torch, batch_size=2, seq_len=40, seed=405, device=device)
    e2_smoke: Dict[str, Any] = {}
    for arm_name, (cfg, var) in micro_e2.items():
        m_e2 = conv.instantiate_h14e2_model(cfg, var)

        def _e2_loss(m: Any, bx: Any, _by: Any) -> Tuple[Any, Dict[str, Any]]:
            res = conv.compute_h14e2_loss_and_metrics(m, bx, block_size=8, lambda_mtp=0.2)
            return res["total_loss"], res

        tr_e2 = _run_two_step_smoke_loop(torch, m_e2, seq_e2, seq_e2, extra_loss_fn=_e2_loss)
        m_e2.eval()
        with torch.no_grad():
            eval_res = conv.compute_h14e2_loss_and_metrics(m_e2, seq_e2, block_size=8, lambda_mtp=0.2)
        e2_smoke[arm_name] = {
            "two_step_smoke": tr_e2,
            "primary_bpb": eval_res["primary_bpb"],
            "mtp_tf_bpb": eval_res["mtp_tf_bpb"],
            "mtp_unroll_bpb": eval_res["mtp_unroll_bpb"],
        }

    payload: Dict[str, Any] = {
        "schema": "holosphere.s114_amendment1_runner.cpu_smoke.v1",
        "protocol_id": PROTOCOL_ID,
        "device": "cpu",
        "cuda_used": False,
        "passed": True,
        "math_invariants": math_receipt,
        "h14d1": {
            "full_scale_non_emb_params": d1_full_params,
            "max_cs08_diff_pct": round(d1_max_diff_pct, 4),
            "cs08_pass_le_0_5pct": d1_max_diff_pct <= 0.5,
            "cayley_decay_r3_to_r12_drift_max": round(decay_drift_max, 7),
            "two_step_cpu_smoke": d1_smoke,
        },
        "h14d2": {
            "full_scale_non_emb_params": d2_full_params,
            "full_scale_fwd_flops_t512": d2_full_flops,
            "exact_zero_param_and_flop_diff": True,
            "spearman_eq_vs_permuted_eq": round(rho_eq, 4),
            "two_step_cpu_smoke": d2_smoke,
        },
        "h14e1": {
            "chunker_modes_smoke": e1_smoke,
        },
        "h14e2": {
            "full_scale_non_emb_params": e2_full_params,
            "nomtp_cs08_diff_pct": round(e2_nomtp_diff_pct, 4),
            "markov_vs_parallel_mtp8_signed_diff_pct": round(e2_mtp_signed_diff_pct, 4),
            "cs08_pass_le_0_5pct": (e2_nomtp_diff_pct <= 0.5 and e2_mtp_signed_diff_pct <= 0.5),
            "two_step_cpu_smoke": e2_smoke,
        },
    }
    payload["payload_sha256"] = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    return payload


def run_gpu_campaign(
    *,
    probes: Sequence[str],
    steps_h14d1: int = 800,
    steps_h14d2: int = 800,
    steps_h14e1: int = 600,
    steps_h14e2: int = 600,
    batch_size: int = 8,
    seq_len: int = 512,
    out_json: Optional[Path] = None,
) -> Dict[str, Any]:
    """Full RTX 3080 Zone-B runnable campaign for PREREG-S114-AMENDMENT1 (Slot 4)."""
    torch, conv = _load_torch_and_convergence()
    from holosphere.models.transformer import HoloSphereTransformer, count_parameters  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    require_ok(bool(torch.cuda.is_available()), "CUDA_REQUIRED", "--run-gpu requires an active CUDA GPU")
    pin = verify_prereg_amendment1_pin()
    device = torch.device("cuda:0")
    corpus = _load_offline_corpus_bytes()
    CayleyDecayLM = _build_cayley_decay_class(torch, conv)
    ChunkedByteLM = _build_chunked_byte_lm_class(torch, conv)

    t0_wall = time.perf_counter()
    results: Dict[str, Any] = {
        "schema": "holosphere.s114_amendment1_runner.gpu_results.v1",
        "protocol_id": PROTOCOL_ID,
        "prereg_pin": pin,
        "gpu_name": str(torch.cuda.get_device_name(0)),
        "probes_run": list(probes),
        "probe_results": {},
    }

    if "H14d-1" in probes:
        d1_runs: Dict[str, List[Dict[str, Any]]] = {}
        for seed in SEEDS_3:
            arms = conv.build_h14d1_arms(seed=seed)
            arm_list: List[Tuple[str, Any]] = [(k, conv.instantiate_h14d1_model(cfg, var)) for k, (cfg, var) in arms.items()]
            arm_list.append(("SafeHopf-CayleyDecay_exploratory", CayleyDecayLM(arms["SafeHopf-CayleyAcute"][0], t_0=0.75, tau_d=2.0)))
            for arm_name, model in arm_list:
                model = model.to(device)
                opt = torch.optim.AdamW(model.parameters(), lr=6e-4, weight_decay=0.01)
                model.train()
                for st in range(steps_h14d1):
                    bx, by = _generate_bracket_depth_batch(torch, batch_size=batch_size, seq_len=128, max_depth=8, seed=seed * 10000 + st, device=device)
                    opt.zero_grad(set_to_none=True)
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        lg, _ = model(bx, r_loops=4)
                        loss = F.cross_entropy(lg.float().reshape(-1, lg.shape[-1]), by.reshape(-1))
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                    opt.step()
                model.eval()
                r_metrics: Dict[str, float] = {}
                with torch.no_grad():
                    ex, ey = _generate_bracket_depth_batch(torch, batch_size=16, seq_len=128, max_depth=12, seed=90000 + seed, device=device)
                    for r_t in R_TEST_GRID:
                        lg, _ = model(ex, r_loops=r_t)
                        acc = float((lg.argmax(dim=-1) == ey).float().mean().item())
                        r_metrics[f"R{r_t}_acc"] = round(acc, 6)
                d1_runs.setdefault(arm_name, []).append({"seed": seed, "non_emb_params": int(count_parameters(model)["non_embedding_params"]), "metrics": r_metrics})
                del model, opt
                torch.cuda.empty_cache()
        results["probe_results"]["H14d-1"] = d1_runs

    if "H14d-2" in probes:
        d2_runs: Dict[str, List[Dict[str, Any]]] = {}
        for seed in SEEDS_5:
            arms = conv.build_h14d2_arms(seed=seed)
            for arm_name, cfg in arms.items():
                model = HoloSphereTransformer(cfg).to(device)
                opt = torch.optim.AdamW(model.parameters(), lr=6e-4, weight_decay=0.01)
                model.train()
                for st in range(steps_h14d2):
                    seq = _generate_utf8_byte_batch(torch, batch_size=batch_size, seq_len=seq_len + 1, seed=seed * 10000 + st, device=device, corpus_bytes=corpus)
                    opt.zero_grad(set_to_none=True)
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        lg, _ = model(seq[:, :-1])
                        loss = F.cross_entropy(lg.float().reshape(-1, lg.shape[-1]), seq[:, 1:].reshape(-1))
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                    opt.step()
                model.eval()
                with torch.no_grad():
                    ev = _generate_utf8_byte_batch(torch, batch_size=8, seq_len=seq_len + 1, seed=80000 + seed, device=device, corpus_bytes=corpus)
                    lg, _ = model(ev[:, :-1])
                    bpb = float(F.cross_entropy(lg.float().reshape(-1, lg.shape[-1]), ev[:, 1:].reshape(-1)).item()) / math.log(2.0)
                d2_runs.setdefault(arm_name, []).append({"seed": seed, "non_emb_params": int(count_parameters(model)["non_embedding_params"]), "eval_bpb": round(bpb, 6)})
                del model, opt
                torch.cuda.empty_cache()
        results["probe_results"]["H14d-2"] = d2_runs

    if "H14e-1" in probes:
        e1_runs: Dict[str, List[Dict[str, Any]]] = {}
        for seed in SEEDS_3:
            for cmode in ("raw_geodesic_baseline", "hnet_1st_order", "holonomy_geodesic_2nd", "holonomy_turing_d1_10", "holonomy_turing_d5_5_null", "fixed_4b"):
                model = ChunkedByteLM(chunk_mode=cmode, d_model=256, n_heads=8, n_layers=6, base_d_ff=512, seed=seed).to(device)
                opt = torch.optim.AdamW(model.parameters(), lr=6e-4, weight_decay=0.01)
                model.train()
                for st in range(steps_h14e1):
                    seq = _generate_utf8_byte_batch(torch, batch_size=batch_size, seq_len=seq_len + 1, seed=seed * 20000 + st, device=device, corpus_bytes=corpus)
                    opt.zero_grad(set_to_none=True)
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        lg, co = model(seq[:, :-1])
                        loss = F.cross_entropy(lg.float().reshape(-1, lg.shape[-1]), seq[:, 1:].reshape(-1)) + 0.05 * co["balance_loss"]
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                    opt.step()
                model.eval()
                with torch.no_grad():
                    ev = _generate_utf8_byte_batch(torch, batch_size=8, seq_len=seq_len + 1, seed=85000 + seed, device=device, corpus_bytes=corpus)
                    lg, co = model(ev[:, :-1])
                    bpb = float(F.cross_entropy(lg.float().reshape(-1, lg.shape[-1]), ev[:, 1:].reshape(-1)).item()) / math.log(2.0)
                e1_runs.setdefault(cmode, []).append({"seed": seed, "eval_bpb": round(bpb, 6), "avg_plen": float(co["avg_plen"])})
                del model, opt
                torch.cuda.empty_cache()
        results["probe_results"]["H14e-1"] = e1_runs

    if "H14e-2" in probes:
        e2_runs: Dict[str, List[Dict[str, Any]]] = {}
        for seed in SEEDS_3:
            arms = conv.build_h14e2_arms(seed=seed)
            for arm_name, (cfg, var) in arms.items():
                model = conv.instantiate_h14e2_model(cfg, var).to(device)
                opt = torch.optim.AdamW(model.parameters(), lr=6e-4, weight_decay=0.01)
                model.train()
                for st in range(steps_h14e2):
                    seq = _generate_utf8_byte_batch(torch, batch_size=batch_size, seq_len=seq_len + 8, seed=seed * 30000 + st, device=device, corpus_bytes=corpus)
                    opt.zero_grad(set_to_none=True)
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        step_res = conv.compute_h14e2_loss_and_metrics(model, seq, block_size=8, lambda_mtp=0.2)
                    step_res["total_loss"].backward()
                    torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                    opt.step()
                model.eval()
                with torch.no_grad():
                    ev = _generate_utf8_byte_batch(torch, batch_size=8, seq_len=seq_len + 8, seed=88000 + seed, device=device, corpus_bytes=corpus)
                    ev_res = conv.compute_h14e2_loss_and_metrics(model, ev, block_size=8, lambda_mtp=0.2)
                e2_runs.setdefault(arm_name, []).append({
                    "seed": seed,
                    "non_emb_params": int(count_parameters(model)["non_embedding_params"]),
                    "primary_bpb": ev_res["primary_bpb"],
                    "mtp_tf_bpb": ev_res["mtp_tf_bpb"],
                    "mtp_unroll_bpb": ev_res["mtp_unroll_bpb"],
                })
                del model, opt
                torch.cuda.empty_cache()
        results["probe_results"]["H14e-2"] = e2_runs

    results["wall_seconds"] = round(time.perf_counter() - t0_wall, 3)
    results["payload_sha256"] = hashlib.sha256(_canonical_json_bytes(results)).hexdigest()
    if out_json is not None:
        out_json.write_text(json.dumps(results, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="utf-8")
    return results


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Slot-4 PREREG-S114-AMENDMENT1 GPU/CPU Runner (H14d & H14e)")
    parser.add_argument("--math-only", action="store_true", help="Pure-stdlib PREREG pin + rational clock verification.")
    parser.add_argument("--smoke-cpu", action="store_true", help="Strict CPU-only 2-step fwd+bwd smoke + full CS-08 check.")
    parser.add_argument("--run-gpu", action="store_true", help="Run full RTX 3080 multi-seed campaign (requires CUDA).")
    parser.add_argument("--probes", nargs="+", default=["H14d-1", "H14d-2", "H14e-1", "H14e-2"], help="Probes to execute in --run-gpu.")
    parser.add_argument("--out-json", type=Path, default=None, help="Optional JSON output path.")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON to stdout.")
    args = parser.parse_args(argv)

    if args.run_gpu:
        res = run_gpu_campaign(probes=args.probes, out_json=args.out_json)
    elif args.smoke_cpu:
        res = run_cpu_smoke_suite()
        if args.out_json is not None:
            args.out_json.write_text(json.dumps(res, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="utf-8")
    else:
        res = verify_stdlib_math_invariants()
        if args.out_json is not None:
            args.out_json.write_text(json.dumps(res, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="utf-8")

    if args.json:
        sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n")
    else:
        sys.stdout.write(f"OK {res['schema']} payload_sha256={res['payload_sha256']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
