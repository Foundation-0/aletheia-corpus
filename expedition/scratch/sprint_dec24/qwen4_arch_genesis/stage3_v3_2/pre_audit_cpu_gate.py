#!/usr/bin/env python3
"""Stage-3 v3.2 CPU pre-audit gate (G1..G6).

Prevents wasting GPU slots or multi-round wrapper audits on dynamical/task/seal bugs:
  - G1 (lag_var > 0): Empirical copy-lag recovery on L in {256, 1024} requires
    std(dt) >= 0.15 * L AND unique(dt) >= min(32, L // 4) (kills Stage-2 dt=192 shortcut!).
  - G2 (step0_entropy): 1 CPU forward+backward step at init across every attention layer
    requires per-head norm_H = mean(H(p0)/ln(t+1)) >= 0.65 (t>=32), mean(p_max) <= 0.35,
    frac(p_max > 0.99) <= 0.01, and finite non-zero ||grad(W_q,W_k,W_v)||_F in (1e-6, 1e2)
    (kills Stage-2 init_log_temp=+2.5 Step-0 softmax freeze!).
  - G3 (PREREG == SHA256SUMS): Exact bijection between tracked files in SHA256SUMS,
    live disk bytes, and 64-hex digests cited in FC_NET_V3_2_PREREG.md.
  - G4 (mtime <= PASS): Enforces max(mtime(f) for f in SHA256SUMS) <= mtime(PASS_report)
    to block unlogged post-PASS edits before GPU launch.
  - G5 (FP64 causal leak): Deterministic FP64 causal-leak check across ALL Stage-3 arms
    including qwen4_mini (exact 0.0, eliminating CUDA FP32 index_add_ noise!).
  - G6 checks the HD chunk limit, sparse logit precision and ALiBi decode.
"""

from __future__ import annotations

import argparse
import hashlib
import hmac
import math
import os
import pathlib
import re
import sys
import time
from typing import Any

import torch
import torch.nn.functional as F

if __package__:
    from .architecture_v3_2 import (
        ClusteredCertifiedArchiveV3,
        FCStaticDeepV3,
        FCStaticDeepV3Stream,
        STAGE3_ARMS,
        StaticFCStaticDeepV3Decoder,
        build_arm_v3,
        check_hopper_triton_guard,
        chunk_householder_delta,
        register_sparse_gather_kernel,
        verify_bf16_causal_leak,
        verify_fp64_causal_leak,
    )
    from .fused_bf16_alibi_decode import verify_triton_interpret_parity
    from .tasks_v3 import gen_copy_v3, lag_distribution_stats
    from .vram_monitor import require
else:
    _hdir = str(pathlib.Path(__file__).resolve().parent)
    if _hdir not in sys.path:
        sys.path.insert(0, _hdir)
    from architecture_v3_2 import (
        ClusteredCertifiedArchiveV3,
        FCStaticDeepV3,
        FCStaticDeepV3Stream,
        STAGE3_ARMS,
        StaticFCStaticDeepV3Decoder,
        build_arm_v3,
        check_hopper_triton_guard,
        chunk_householder_delta,
        register_sparse_gather_kernel,
        verify_bf16_causal_leak,
        verify_fp64_causal_leak,
    )
    from fused_bf16_alibi_decode import verify_triton_interpret_parity
    from tasks_v3 import gen_copy_v3, lag_distribution_stats
    from vram_monitor import require

HEX64_RE = re.compile(r"\b([0-9a-f]{64})\b")
VERDICT_PASS_RE = re.compile(r"(?m)^\s*(?:\*\*)?VERDICT:\s*PASS(?:\*\*)?\s*$")
VERDICT_FAIL_RE = re.compile(r"(?m)^\s*(?:\*\*)?VERDICT:\s*FAIL(?:\*\*)?\s*$")
REQUIRED_HARNESS_FILES = (
    "fused_householder_delta.py",
    "fused_sparse_gather_attn.py",
    "fused_bf16_alibi_decode.py",
    "roofline.py",
    "vram_monitor.py",
    "finalizer.py",
    "kg_validator_v3_2.py",
    "tasks_v3.py",
    "baselines_v3.py",
    "architecture_v3_2.py",
    "pre_audit_cpu_gate.py",
    "train_and_falsify_stage3_v3_2.py",
    "test_stage3_v3_2_cpu.py",
    "run_stage3_v3_2_gpu.sh",
    "FC_NET_V3_2_PREREG.md",
    "test_kg_validator.py",
    "test_v32_proofs.py",
    "test_kernel_cpu.py",
    "verify_cpu.sh",
)


def check_g1_lag_variance(
    gen_fn: Any = None,
    lengths: tuple[int, ...] = (256, 1024),
    n_samples: int = 64,
    seed: int = 370,
    min_std_frac: float = 0.15,
) -> tuple[bool, dict[str, Any]]:
    """G1: Empirical source->target lag variance & uniqueness gate (zero generator trust)."""
    tasks = (
        [("custom", gen_fn)]
        if gen_fn is not None
        else [
            ("copy_uniform", lambda r, l: gen_copy_v3(r, l, structured=False)),
            ("copy_struct", lambda r, l: gen_copy_v3(r, l, structured=True)),
        ]
    )
    all_ok = True
    details: dict[str, Any] = {}
    for tname, fn in tasks:
        for L in lengths:
            st = lag_distribution_stats(fn, length=L, n_samples=n_samples, seed=seed)
            min_u = min(32, L // 4)
            ok = (st["std_over_L"] >= min_std_frac) and (st["unique_dt"] >= min_u)
            st["min_std_frac"] = min_std_frac
            st["min_unique"] = min_u
            st["pass"] = ok
            details[f"{tname}@{L}"] = st
            if not ok:
                all_ok = False
    return all_ok, details


def probe_step0_attention_health(
    model: torch.nn.Module,
    seq_len: int = 256,
    batch_size: int = 2,
    seed: int = 370,
    min_norm_h: float = 0.65,
    max_pmax_mean: float = 0.35,
    max_pmax_peak: float = 0.65,
    max_pmax_99_frac: float = 0.01,
) -> tuple[bool, dict[str, Any]]:
    """G2: Single CPU forward+backward Step-0 attention entropy & gradient-norm probe."""
    gen = torch.Generator(device="cpu").manual_seed(seed)
    x = torch.randint(0, 256, (batch_size, seq_len), dtype=torch.long, generator=gen)
    y = torch.randint(0, 256, (batch_size, seq_len), dtype=torch.long, generator=gen)
    model.zero_grad(set_to_none=True)
    model.train()

    # P1.6: Extract live attention distributions on ALL arms (FCStaticDeepV3, LlamaRoPE, Qwen4Mini — zero vacuous passes!)
    logits, aux, probs_list = model(x, targets=y, return_attn_probs=True)

    loss = F.cross_entropy(logits.reshape(-1, 256), y.reshape(-1)) + aux
    loss.backward()

    head_reports: list[dict[str, Any]] = []
    ok = bool(torch.isfinite(loss).item()) and (len(probs_list) >= 1)

    t_idx = torch.arange(seq_len, dtype=torch.float32)
    t_mask = t_idx >= 32

    for li, p in enumerate(probs_list):
        # p: (B, H, T, S) where S is T (llama/qwen4) or T+1 (FCStaticDeepV3 incl. null)
        p_f = p.detach().float()
        log_p = torch.where(p_f > 0.0, p_f.clamp_min(1e-30).log(), torch.zeros_like(p_f))
        ent = -(p_f * log_p).sum(dim=-1)  # (B, H, T)
        # Exact active causal support size per (B, H, t) so QSA top-k budget, Llama T, & FC T+1 are all exact!
        support_cnt = (p_f > 0.0).float().sum(dim=-1).clamp_min(2.0)
        norm_ent = ent / torch.log(support_cnt)
        p_max = p_f.amax(dim=-1)  # (B, H, T)

        for h in range(int(p_f.shape[1])):
            nh_h = float(norm_ent[:, h, t_mask].mean().item())
            pm_h = float(p_max[:, h, t_mask].mean().item())
            pp_h = float(p_max[:, h, t_mask].max().item())
            f99_h = float((p_max[:, h, t_mask] > 0.99).float().mean().item())
            h_ok = (
                math.isfinite(nh_h) and nh_h >= min_norm_h
                and math.isfinite(pm_h) and pm_h <= max_pmax_mean
                and math.isfinite(pp_h) and pp_h <= max_pmax_peak
                and math.isfinite(f99_h) and f99_h <= max_pmax_99_frac
            )
            if not h_ok:
                ok = False
            head_reports.append(
                {
                    "layer": li,
                    "head": h,
                    "norm_H": nh_h,
                    "p_max_mean": pm_h,
                    "p_max_peak": pp_h,
                    "frac_gt_099": f99_h,
                    "pass": h_ok,
                }
            )
    if len(head_reports) == 0:
        ok = False

    # Check finite non-zero Q/K/V projection gradient norms
    grad_norms: dict[str, float] = {}
    for name, param in model.named_parameters():
        if any(tok in name for tok in ("q_proj", "k_proj", "v_proj", "qkv")):
            if param.grad is None or not bool(torch.isfinite(param.grad).all().item()):
                grad_norms[name] = float("nan")
                ok = False
            else:
                gn = float(param.grad.float().norm().item())
                grad_norms[name] = gn
                if not (1e-6 < gn < 1e2):
                    ok = False

    model.zero_grad(set_to_none=True)
    return ok, {
        "loss": float(loss.detach().item()),
        "heads": head_reports,
        "min_norm_H": min((r["norm_H"] for r in head_reports), default=float("nan")),
        "max_p_max_mean": max((r["p_max_mean"] for r in head_reports), default=float("nan")),
        "max_frac_gt_099": max((r["frac_gt_099"] for r in head_reports), default=float("nan")),
        "grad_norms": grad_norms,
        "pass": ok,
    }


def check_g2_step0_entropy(
    arms: tuple[str, ...] = STAGE3_ARMS,
    seq_len: int = 256,
    batch_size: int = 1,
    seed: int = 370,
    min_norm_h: float = 0.65,
) -> tuple[bool, dict[str, Any]]:
    """G2 across all requested Stage-3 arms."""
    all_ok = True
    details: dict[str, Any] = {}
    for arm in arms:
        torch.manual_seed(seed)
        m = build_arm_v3(arm, hd_backend="ref").float()
        ok_a, rep_a = probe_step0_attention_health(m, seq_len=seq_len, batch_size=batch_size, seed=seed, min_norm_h=min_norm_h)
        details[arm] = rep_a
        if not ok_a:
            all_ok = False
    return all_ok, details


def check_g3_prereg_sha_bijection(
    sums_path: pathlib.Path,
    prereg_path: pathlib.Path,
    required_files: tuple[str, ...] | None = REQUIRED_HARNESS_FILES,
    require_parent_sums: bool = False,
) -> tuple[bool, dict[str, Any]]:
    """G3: Exact self-contained bijection between SHA256SUMS, live disk bytes, and PREREG doc."""
    errors: list[str] = []
    if not sums_path.is_file():
        return False, {"errors": [f"Missing SHA256SUMS: {sums_path}"], "pass": False}
    if not prereg_path.is_file():
        return False, {"errors": [f"Missing PREREG doc: {prereg_path}"], "pass": False}

    tracked: dict[str, str] = {}
    base_dir = sums_path.resolve().parent
    for raw_line in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2 or not HEX64_RE.fullmatch(parts[0]):
            errors.append(f"Malformed SHA256SUMS line: {line}")
            continue
        exp_sha, fname = parts[0], parts[1].strip()
        if fname in tracked or pathlib.Path(fname).name != fname or (base_dir / fname).is_symlink():
            errors.append(f"Duplicate or unsafe manifest path: {fname}")
            continue
        fp = base_dir / fname
        if not fp.is_file():
            errors.append(f"Missing tracked file: {fname}")
            continue
        got_sha = hashlib.sha256(fp.read_bytes()).hexdigest()
        if got_sha != exp_sha:
            errors.append(f"Disk mismatch for {fname}: disk={got_sha} != SHA256SUMS={exp_sha}")
        tracked[fname] = exp_sha

    if required_files is not None:
        if set(tracked) - set(required_files):
            errors.append("Unexpected manifest entries")
        for req_f in required_files:
            if req_f not in tracked:
                errors.append(f"SHA256SUMS missing required snapshot file: {req_f}")

    prereg_name = prereg_path.name
    if required_files is not None and (
        prereg_name != "FC_NET_V3_2_PREREG.md" or prereg_path.resolve() != base_dir / prereg_name
    ):
        errors.append("PREREG must be the tracked snapshot document")
    cited: dict[str, list[str]] = {}
    for line in prereg_path.read_text(encoding="utf-8").splitlines():
        if any(tag in line for tag in ("POST_PASS_ADDENDUM", "PRE_EDIT", "STDOUT_SHA256")):
            continue
        hexes = HEX64_RE.findall(line)
        if not hexes:
            continue
        for fname in tracked:
            if fname == prereg_name:
                continue
            if fname in line:
                cited.setdefault(fname, []).extend(hexes)

    for fname, exp_sha in tracked.items():
        if fname == prereg_name:
            continue
        if fname not in cited:
            errors.append(f"PREREG missing digest citation for tracked file: {fname}")
        elif exp_sha not in cited[fname] or any(h != exp_sha for h in cited[fname]):
            errors.append(f"PREREG stale/mismatched digest for {fname}: cited={cited[fname]} != {exp_sha}")

    non_prereg = [f for f in tracked if f != prereg_name]
    if len(non_prereg) == 0:
        errors.append("SHA256SUMS contains no code/artifact files besides PREREG")
    ok = (len(tracked) > 0) and (len(non_prereg) > 0) and (len(errors) == 0)
    return ok, {"tracked_count": len(tracked), "cited_count": len(cited), "errors": errors, "pass": ok}


def check_g4_mtime_seal(
    file_mtimes: dict[str, float],
    pass_report_mtime: float,
) -> tuple[bool, dict[str, Any]]:
    """G4 timestamp check: Reject any tracked file modified strictly after the signed PASS report."""
    offenders = [f"{fn} (+{mt - pass_report_mtime:.3f}s)" for fn, mt in sorted(file_mtimes.items()) if mt > pass_report_mtime]
    ok = (len(file_mtimes) > 0) and (len(offenders) == 0)
    return ok, {"checked_files": len(file_mtimes), "pass_report_mtime": pass_report_mtime, "offenders": offenders, "pass": ok}


def check_g4_signed_report(
    report_text: str,
    manifest_sums_sha: str,
    file_mtimes: dict[str, float],
    pass_report_mtime: float,
    hmac_key: str | None = None,
) -> tuple[bool, dict[str, Any]]:
    """G4 audit binding: VERDICT: PASS + self-contained SHA256SUMS digest + mtime seal (+ optional HMAC-SHA256)."""
    errors: list[str] = []
    if not VERDICT_PASS_RE.search(report_text):
        errors.append("PASS report missing explicit 'VERDICT: PASS' line")
    if VERDICT_FAIL_RE.search(report_text):
        errors.append("PASS report contains contradictory 'VERDICT: FAIL' line")
    if not HEX64_RE.fullmatch(manifest_sums_sha) or manifest_sums_sha not in report_text:
        errors.append(f"PASS report does not bind SHA256SUMS digest {manifest_sums_sha}")
    if hmac_key is not None and len(hmac_key) > 0:
        expected_sig = hmac.new(
            hmac_key.encode("utf-8"),
            f"VERDICT: PASS\n{manifest_sums_sha}\n".encode("utf-8"),
            hashlib.sha256,
        ).hexdigest()
        if expected_sig not in report_text:
            errors.append("PASS report missing valid HMAC-SHA256 signature for STAGE3_G4_HMAC_KEY")
    ok_mt, mt_rep = check_g4_mtime_seal(file_mtimes, pass_report_mtime)
    if not ok_mt:
        errors.append(f"Files modified after PASS report: {mt_rep.get('offenders', [])}")
    ok = len(errors) == 0
    return ok, {"checked_files": len(file_mtimes), "hmac_checked": bool(hmac_key), "errors": errors, "pass": ok}


def check_g4_mtime_seal_from_disk(sums_path: pathlib.Path, pass_report_path: pathlib.Path) -> tuple[bool, dict[str, Any]]:
    """Bind VERDICT: PASS, self-contained SHA256SUMS digest, and all tracked file mtimes."""
    if not sums_path.is_file() or not pass_report_path.is_file():
        return False, {"errors": ["Missing SHA256SUMS or PASS report"], "pass": False}
    sums_res = sums_path.resolve()
    rep_res = pass_report_path.resolve()
    if rep_res == sums_res or pass_report_path.name == "SHA256SUMS":
        return False, {"errors": ["Refusing SHA256SUMS manifest itself as signed PASS report"], "pass": False}

    mtimes: dict[str, float] = {"SHA256SUMS": sums_res.stat().st_mtime}
    for raw_line in sums_res.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            return False, {"errors": [f"Malformed line in {sums_res}: {line}"], "pass": False}
        fn = parts[1].strip()
        fp = sums_res.parent / fn
        if not fp.is_file():
            return False, {"errors": [f"Missing tracked file: {fn}"], "pass": False}
        mtimes[fn] = fp.stat().st_mtime

    m_sha = hashlib.sha256(sums_res.read_bytes()).hexdigest()
    report_text = pass_report_path.read_text(encoding="utf-8")
    return check_g4_signed_report(
        report_text, m_sha, mtimes, pass_report_path.stat().st_mtime,
        hmac_key=os.environ.get("STAGE3_G4_HMAC_KEY"),
    )


def check_g5_fp64_causal_leak(
    arms: tuple[str, ...] = STAGE3_ARMS,
    seq_len: int = 24,
    bf16_seq_len: int = 520,
    seed: int = 370,
    tol: float = 0.,
) -> tuple[bool, dict[str, Any]]:
    """G5: Deterministic FP64 + BF16 (L>=520 probing 256/257 & 512/513/514) causal-leak check across ALL arms."""
    all_ok = True
    leaks: dict[str, float] = {}
    bf16_leaks: dict[str, float] = {}
    # The six independent CPU oracles dominate the 5s preflight on non-native
    # BF16 hosts. Seed models serially. Each probe owns its inputs and weights.
    from concurrent.futures import ThreadPoolExecutor
    models = {}
    for arm in arms:
        torch.manual_seed(seed)
        models[arm] = build_arm_v3(arm, hd_backend="ref").float()

    def measure(arm):
        torch.set_num_threads(1)
        m = models[arm]
        lk = verify_fp64_causal_leak(arm, m, seq_len=seq_len, seed=seed)
        lk_bf = verify_bf16_causal_leak(arm, m, seq_len=bf16_seq_len, cuts=(257, 513, 514), seed=seed)
        return arm, lk, lk_bf

    with ThreadPoolExecutor(max_workers=3) as pool:
        for arm, lk, lk_bf in pool.map(measure, arms):
            leaks[arm] = lk
            bf16_leaks[arm] = lk_bf
            all_ok = all_ok and lk == 0.0 and lk_bf == 0.0
    return all_ok, {"leaks": leaks, "bf16_leaks": bf16_leaks, "tol": tol, "bf16_seq_len": bf16_seq_len, "pass": all_ok}


def check_g6_precision_contract(seed: int = 370) -> tuple[bool, dict[str, Any]]:
    """G6 (#8497 catch): Enforce WY C<=32 + FP32 IEEE AND FP32-logit sparse-gather precision."""
    # G6a: Reject C=64 WY chunk size fail-closed & check C=32 FP32 vs FP64 under near-reflection beta->2!
    gen = torch.Generator(device="cpu").manual_seed(seed)
    q = torch.randn(1, 32, 2, 32, dtype=torch.float64, generator=gen)
    k = torch.randn(1, 32, 2, 32, dtype=torch.float64, generator=gen)
    v = torch.randn(1, 32, 2, 32, dtype=torch.float64, generator=gen)
    g = torch.zeros(1, 32, 2, dtype=torch.float64)
    beta = torch.full((1, 32, 2), 2.0 - 2.0 ** -16, dtype=torch.float64)
    c64_rejected = False
    try:
        _ = chunk_householder_delta(q, k, v, g, beta, chunk_size=64, backend="ref")
    except RuntimeError:
        c64_rejected = True
    y64, _ = chunk_householder_delta(q, k, v, g, beta, chunk_size=32, backend="ref")
    y32, _ = chunk_householder_delta(q.float(), k.float(), v.float(), g.float(), beta.float(), chunk_size=32, backend="ref")
    hd_err = float((y64 - y32.double()).abs().max().item())
    g6a_ok = c64_rejected and math.isfinite(hd_err) and (hd_err <= 1e-4)

    # G6b (#8497 + #8508 hardened): Sharp near-tie sigma=33.05 WITH active cluster pruning (delta=1e-3):
    # FP32 logit accumulation -> BF16 output MUST satisfy certified bound, whereas BF16-rounded logit dots break it!
    q_s = torch.zeros(1, 32, dtype=torch.bfloat16)
    q_s[0, 0] = 33.0
    q_s[0, 1] = 1.0
    # 4 clusters: c0 & c1 near-tied high-score keys (opposing values +1 / -1), c2 & c3 low-score prunable keys!
    k_t = torch.zeros(1, 8, 32, dtype=torch.bfloat16)
    k_t[0, 0:2, 0] = 1.0; k_t[0, 0:2, 1] = 0.0
    k_t[0, 2:4, 0] = 1.0; k_t[0, 2:4, 1] = 0.125  # 33.0 + 0.125 -> 33.0 in BF16 round-to-even (ulp=0.25 -> 0.0624 err > 0.0462 bound!)
    k_t[0, 4:8, 0] = -1.0
    v_t = torch.zeros(1, 8, 32, dtype=torch.bfloat16)
    v_t[0, 0:2, 0] = 1.0
    v_t[0, 2:4, 0] = -1.0
    kn = torch.zeros(1, 32, dtype=torch.bfloat16)
    vn = torch.zeros(1, 32, dtype=torch.bfloat16)
    arch = ClusteredCertifiedArchiveV3(kn, vn, alibi_slopes=(0.0,), n_clusters=4)
    arch.build_prefill_clusters(k_t, v_t, chronological=True, block_size=2)
    y_sp_fp64_ref = arch.query(q_s, delta=1e-3, min_keep_clusters=2, query_pos=8)
    ok_cert_g6, _ = arch.verify_query_certificate(q_s, y_sp_fp64_ref, delta=1e-3, query_pos=8)
    # Exact FP64 dense reference on stored BF16 keys
    k_all_bf = torch.cat((kn.unsqueeze(1), k_t), dim=1)
    v_all_bf = torch.cat((vn.unsqueeze(1), v_t), dim=1)
    sc_exact = (q_s.double().unsqueeze(1) @ k_all_bf.double().transpose(-1, -2)).squeeze(1)
    y_exact = (F.softmax(sc_exact, dim=-1).unsqueeze(1) @ v_all_bf.double()).squeeze(1)
    # FP32 logit accumulation on kept clusters -> BF16 output
    kept_tok = torch.cat((torch.ones(1, 1, dtype=torch.bool), arch.last_kept_cluster_mask.repeat_interleave(2, dim=-1)), dim=-1)
    sc_f32 = (q_s.float().unsqueeze(1) @ k_all_bf.float().transpose(-1, -2)).squeeze(1).masked_fill(~kept_tok, float("-inf"))
    y_f32_out_bf16 = (F.softmax(sc_f32, dim=-1).unsqueeze(1) @ v_all_bf.float()).squeeze(1).to(torch.bfloat16)
    # Naive BF16 logit dot accumulation (anti-pattern that #8497 caught!)
    sc_bf16 = (q_s.unsqueeze(1) @ k_all_bf.transpose(-1, -2)).squeeze(1).float().masked_fill(~kept_tok, float("-inf"))
    y_bf16_logits = (F.softmax(sc_bf16, dim=-1).unsqueeze(1) @ v_all_bf.float()).squeeze(1).to(torch.bfloat16)
    bnd_bf16 = arch.certified_error_bound(
        1e-3, out_dtype=torch.bfloat16, compare_both_cast=True,
        q_scaled=q_s, logit_accum_dtype="float32", query_pos=8,
    )
    err_f32_logits = float((y_f32_out_bf16.double() - y_exact).pow(2).sum(dim=-1).sqrt().max().item())
    err_bf16_logits = float((y_bf16_logits.double() - y_exact).pow(2).sum(dim=-1).sqrt().max().item())
    g6b_ok = (
        ok_cert_g6
        and arch.last_pruned_tokens > 0
        and math.isfinite(err_f32_logits) and math.isfinite(bnd_bf16)
        and (err_f32_logits <= bnd_bf16)
        and (err_bf16_logits > bnd_bf16)
    )

    # G6c (#8508/#8509 Catch B + R1 Audit): Verify primary fc_static_deep_v3_2 dispatches with FP32 ALiBi biases,
    # preserves d=512/514 slope=1/16 cert (vs BF16 bias failure), AND fails closed when triton unavailable!
    torch.manual_seed(seed)
    m_v3 = build_arm_v3("fc_static_deep_v3_2", hd_backend="ref").to(torch.bfloat16).eval()
    st_v3 = FCStaticDeepV3Stream(m_v3, certified_delta=1e-3, sparse_backend="auto")
    st_v3.prefill(list(range(32)))
    dispatch_seen: dict[str, Any] = {"calls": 0, "all_ok": True, "per_call": []}

    def _spy_sparse_gather(q_scaled, *, k_clus, v_clus, clus_mask, kept_cluster_mask, k_base, v_base, base_bias, clus_bias, logit_accum_dtype):
        dispatch_seen["calls"] += 1
        all_contig = all(t.is_contiguous() for t in (q_scaled, k_clus, v_clus, clus_mask, kept_cluster_mask, k_base, v_base, base_bias, clus_bias))
        bias_fp32 = (base_bias.dtype == torch.float32) and (clus_bias.dtype == torch.float32)
        alibi_active = (
            (float(clus_bias[:2].min().item()) < -0.1 and float(clus_bias[2:].abs().max().item()) == 0.0)
            if clus_bias.shape[0] >= 4
            else (float(clus_bias.min().item()) < -0.1)
        )
        call_ok = bool(all_contig and bias_fp32 and alibi_active and logit_accum_dtype == "float32")
        dispatch_seen["per_call"].append(call_ok)
        dispatch_seen["all_ok"] = dispatch_seen["all_ok"] and call_ok
        H_q, C_q, M_q, D_q = k_clus.shape
        kept_tok = clus_mask & kept_cluster_mask.unsqueeze(-1)
        sc_b = (q_scaled.float().unsqueeze(1) @ k_base.float().transpose(-1, -2)).squeeze(1) + base_bias.float()
        sc_c = (
            (q_scaled.float().unsqueeze(1) @ k_clus.float().reshape(H_q, C_q * M_q, D_q).transpose(-1, -2)).squeeze(1)
            + clus_bias.float().reshape(H_q, C_q * M_q)
        ).masked_fill(~kept_tok.reshape(H_q, C_q * M_q), float("-inf"))
        probs = F.softmax(torch.cat((sc_b, sc_c), dim=-1), dim=-1)
        nb = k_base.shape[1]
        out_f32 = (probs[:, :nb].unsqueeze(1) @ v_base.float()).squeeze(1) + (probs[:, nb:].unsqueeze(1) @ v_clus.float().reshape(H_q, C_q * M_q, D_q)).squeeze(1)
        return out_f32.to(q_scaled.dtype)

    register_sparse_gather_kernel(_spy_sparse_gather)
    try:
        with torch.no_grad():
            _ = st_v3.step_tensor(torch.tensor([7], dtype=torch.long), verify_local_cert=True, sync_telemetry=True)
    finally:
        register_sparse_gather_kernel(None)
    # Fail-closed check: requesting triton on CPU without override MUST raise RuntimeError!
    triton_sparse_fc = False
    try:
        st_fc = FCStaticDeepV3Stream(m_v3, certified_delta=1e-3, sparse_backend="triton")
        st_fc.prefill(list(range(32)))
        with torch.no_grad():
            _ = st_fc.step_tensor(torch.tensor([7], dtype=torch.long))
    except RuntimeError:
        triton_sparse_fc = True
    triton_hd_fc = False
    try:
        _ = chunk_householder_delta(q.float(), k.float(), v.float(), g.float(), beta.float(), chunk_size=32, backend="triton")
    except RuntimeError:
        triton_hd_fc = True

    # Explicit d=512/514 slope=1/16 ALiBi bias cert probe: FP32 bias PASS vs BF16 bias FAIL!
    k_512 = torch.zeros(1, 4, 32, dtype=torch.bfloat16)
    v_512 = torch.zeros(1, 4, 32, dtype=torch.bfloat16)
    v_512[0, 0, 0] = 1.0; v_512[0, 2, 0] = -1.0
    kn_512 = torch.zeros(1, 32, dtype=torch.bfloat16)
    kn_512[0, 0] = -40.0
    vn_512 = torch.zeros(1, 32, dtype=torch.bfloat16)
    arch_512 = ClusteredCertifiedArchiveV3(kn_512, vn_512, alibi_slopes=(0.0625,), n_clusters=2)
    arch_512.build_prefill_clusters(k_512, v_512, chronological=True, block_size=2)
    q_512 = torch.zeros(1, 32, dtype=torch.bfloat16)
    q_512[0, 0] = 1.0
    # At query_pos=514, token 0 has dist=514 (-32.125), token 2 has dist=512 (-32.0)!
    register_sparse_gather_kernel(_spy_sparse_gather)
    try:
        y_512_fp32 = arch_512.query(q_512, delta=1e-3, min_keep_clusters=1, query_pos=514, sparse_backend="triton")
    finally:
        register_sparse_gather_kernel(None)
    ok_512_fp32, _ = arch_512.verify_query_certificate(q_512, y_512_fp32, delta=1e-3, query_pos=514)

    # Fail-closed check for v3.1 fused BF16 ALiBi decode kernel on CPU when triton explicitly requested + ref parity
    triton_alibi_fc = False
    try:
        dec_fc = StaticFCStaticDeepV3Decoder(m_v3, max_len=64, decode_attn_backend="triton")
        dec_fc.prefill(list(range(32)))
        with torch.no_grad():
            _ = dec_fc.step_tensor(torch.tensor([7], dtype=torch.long), torch.tensor([33], dtype=torch.long))
    except RuntimeError:
        triton_alibi_fc = True
    alibi_ref_info = verify_triton_interpret_parity()

    g6c_ok = (
        (dispatch_seen["calls"] == 2)
        and (len(dispatch_seen["per_call"]) == 2)
        and all(dispatch_seen["per_call"])
        and dispatch_seen["all_ok"]
        and st_v3.last_step_cert_ok
        and st_v3.last_sparse_backend_used == "triton_fused_override"
        and st_v3.archive.cluster_mode == "hybrid_alibi_joint_pos_nope_kmeans"
        and triton_sparse_fc and triton_hd_fc and triton_alibi_fc and ok_512_fp32
        and alibi_ref_info["oob_nan_ok"] and alibi_ref_info["non_contig_ok"]
    )

    ok = bool(g6a_ok and g6b_ok and g6c_ok)
    return ok, {
        "c64_rejected": c64_rejected,
        "hd_c32_fp32_vs_fp64_err": hd_err,
        "g6b_pruned_tokens": arch.last_pruned_tokens,
        "sparse_fp32_logits_err": err_f32_logits,
        "sparse_bf16_logits_err": err_bf16_logits,
        "sparse_bf16_cert_bound": bnd_bf16,
        "g6c_alibi_triton_dispatch_ok": g6c_ok,
        "pass": ok,
    }


def run_pre_audit_gate(
    sums_path: pathlib.Path | None = None,
    prereg_path: pathlib.Path | None = None,
    pass_report_path: pathlib.Path | None = None,
    require_g4: bool = False,
    max_seconds: float = 5.0,
) -> dict[str, Any]:
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", 'Pre-audit gate requires CUDA_VISIBLE_DEVICES="" (CPU-only)')
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    t0 = time.monotonic()

    ok_g1, g1 = check_g1_lag_variance()
    ok_g2, g2 = check_g2_step0_entropy()
    ok_g5, g5 = check_g5_fp64_causal_leak()
    ok_g6, g6 = check_g6_precision_contract()
    ok_h, msg_h = check_hopper_triton_guard()

    if sums_path is None and prereg_path is None:
        sums_path = pathlib.Path(__file__).with_name("SHA256SUMS")
        prereg_path = pathlib.Path(__file__).with_name("FC_NET_V3_2_PREREG.md")
    ok_g3, g3 = (False, {"errors": ["Missing G3 seal"], "pass": False})
    if sums_path is not None and prereg_path is not None:
        ok_g3, g3 = check_g3_prereg_sha_bijection(sums_path, prereg_path)

    if pass_report_path is not None:
        if sums_path is None:
            ok_g4, g4 = (False, {"errors": ["--pass-report requires --sums"], "pass": False})
        else:
            ok_g4, g4 = check_g4_mtime_seal_from_disk(sums_path, pass_report_path)
    elif require_g4:
        ok_g4, g4 = (False, {"errors": ["G4 mandatory (--require-g4) but --pass-report omitted"], "pass": False})
    else:
        ok_g4, g4 = (True, {"skipped": True, "pass": True})

    elapsed = time.monotonic() - t0
    ok_time = math.isfinite(elapsed) and (elapsed <= float(max_seconds))
    overall = bool(ok_g1 and ok_g2 and ok_g3 and ok_g4 and ok_g5 and ok_g6 and ok_h and ok_time)
    return {
        "overall_pass": overall,
        "elapsed_s": elapsed,
        "max_seconds": float(max_seconds),
        "deadline_ok": ok_time,
        "g1_lag_var": g1,
        "g2_step0_entropy": g2,
        "g3_prereg_sha": g3,
        "g4_mtime_seal": g4,
        "g5_fp64_causal_leak": g5,
        "g6_precision_contract": g6,
        "hopper_guard": {"pass": ok_h, "msg": msg_h},
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage-3 <5s CPU Pre-Audit Gate (G1..G6)")
    ap.add_argument("--sums", type=pathlib.Path, default=None, help="Path to SHA256SUMS for G3/G4")
    ap.add_argument("--prereg", type=pathlib.Path, default=None, help="Path to FC_NET_V3_2_PREREG.md for G3")
    ap.add_argument("--pass-report", type=pathlib.Path, default=None, help="Path to signed PASS report for G4")
    ap.add_argument("--require-g4", action="store_true", help="Fail closed if --pass-report is missing (mandatory for GPU launch)")
    ap.add_argument("--max-seconds", type=float, default=5.0, help="Hard wall-clock deadline in seconds")
    ap.add_argument("--stable-output", action="store_true", help="Omit elapsed seconds for R4 while enforcing the deadline")
    args = ap.parse_args()

    res = run_pre_audit_gate(
        sums_path=args.sums or pathlib.Path(__file__).with_name("SHA256SUMS"),
        prereg_path=args.prereg or pathlib.Path(__file__).with_name("FC_NET_V3_2_PREREG.md"),
        pass_report_path=args.pass_report,
        require_g4=args.require_g4,
        max_seconds=args.max_seconds,
    )
    g1_min_std = min(v["std_over_L"] for v in res["g1_lag_var"].values())
    g1_min_u = min(v["unique_dt"] for v in res["g1_lag_var"].values())
    g2_min_h = min(v["min_norm_H"] for v in res["g2_step0_entropy"].values() if math.isfinite(v["min_norm_H"]))
    g5_max_lk = max(res["g5_fp64_causal_leak"]["leaks"].values())
    g5_max_bf = max(res["g5_fp64_causal_leak"]["bf16_leaks"].values())
    g3_lbl = "SKIP" if res["g3_prereg_sha"].get("skipped") else ("PASS" if res["g3_prereg_sha"]["pass"] else "FAIL")
    g4_lbl = "SKIP" if res["g4_mtime_seal"].get("skipped") else ("PASS" if res["g4_mtime_seal"]["pass"] else "FAIL")
    timing = "OK" if res["deadline_ok"] else "OVER"
    if not args.stable_output or not res["deadline_ok"]:
        timing += f"({res['elapsed_s']:.2f}s, limit {res['max_seconds']:.1f}s)"
    print(
        f"[PRE-AUDIT GATE {'PASS' if res['overall_pass'] else 'FAIL'}] "
        f"G1(min_std/L={g1_min_std:.3f}>=0.15, min_uniq={g1_min_u}>=32) "
        f"G2(min_norm_H={g2_min_h:.4f}>=0.65) "
        f"G3={g3_lbl} "
        f"G4={g4_lbl} "
        f"G5(fp64={g5_max_lk:.1e}, bf16_520={g5_max_bf:.1e}) "
        f"G6(C<=32+FP32_bias_logits={'OK' if res['g6_precision_contract']['pass'] else 'FAIL'}) "
        f"HopperGuard={'OK' if res['hopper_guard']['pass'] else 'FAIL'} "
        f"Time={timing}"
    )
    for gate in ("g3_prereg_sha", "g4_mtime_seal"):
        for error in res[gate].get("errors", []):
            print(error, file=sys.stderr)
    return 0 if res["overall_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
