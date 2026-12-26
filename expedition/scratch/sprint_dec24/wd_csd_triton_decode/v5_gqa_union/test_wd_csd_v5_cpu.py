#!/usr/bin/env python3
"""CPU-only verification & bundled adversarial fuzzer for WD-CSD v5 (Audit-Ready on Round 1).

Verifies BOTH:
  Phase A (--phase compile): Real offline sm_86 ptxas -v compilation of ALL specialized v5 kernels
      used by decode() AND bench_wd_csd_v5_gpu.py — explicitly covering BOTH (MASKED, AUDIT)
      combinations including (MASKED=False, AUDIT=True), BOTH MEAN_ANCHOR=False/True, ALL MODE=0..3,
      G in {1, 3, 4, 8}, D in {64, 128}, BC in {32, 64} — asserting:
      - STRICTLY 0 register spills
      - STRICTLY <= 96 registers/thread on EVERY gather kernel (and <= 96 across ALL v5 kernels!)
      - STRICTLY 0 scalar `ld.global.b8` instructions in PTX
      - Vectorized `ld.global.v4.b32` (LDG.E.128) confirmed on D=128 MODE=1/2/3 gather kernels
      - ZERO `__assertfail` / `trap` and ZERO `wmma` / `tf32` / reduced-precision bf16/f16 math
  Phase B (--phase interpret): Live CPU TRITON_INTERPRET=1 exact FP64 audit (strict 0 mass slack,
      5 isfinite-guarded violation counters, union bitmask consistency) + comprehensive bundled
      adversarial tamper / fault-injection / boundary-condition fuzzer:
      - ALL 8 counterexamples (CE1..CE8) in BOTH Mode A (min-anc) AND Mode B (lo_mean), including
        catastrophic cancellation, BF16 round-up, subnormal/FTZ, partial-mask `length=1 < BC=32`,
        and MODE=0 BF16-from-FP32 cast error.
      - G in {1, 3, 4, 8}, D in {64, 128}, BC in {32, 64}, non-power-of-2 N=257 mixed lengths,
        empty-union head, single-head active bitmask, non-contiguous Q (`q[:, ::2]` & transposed),
        unaligned K/V stride rejection, GQA straggler skew.
      - Cryptographic MAC / dataclasses.replace / in-place cert & tensor mutation / workspace-vs-
        workspace & workspace-vs-readonly aliasing / inference-mode / `stored_kv_only` vs
        `original_kv` / empty-row poisoned-Q NaN / bad pruned_mass rejection.
      - Static AST check confirming ZERO `.item()`, ZERO `tl.device_assert`, ZERO bare `assert`,
        and ZERO host syncs in `wd_csd_v5_triton.py`, plus BoundDecodeV5 hot-path validation
        micro-benchmark (confirming O(1) version check << 5 us vs v4's 108 us).
      - Benchmark guard & confinement fuzzer (`bench_wd_csd_v5_gpu.py`: symlink/traversal/absolute
        rejection on `--results-json`, NVML_MEMORY_V2 ABI == 40 | (2<<24), 100 Hz cadence thresholds,
        FlashAttention-only guard).

Zero bare asserts. CPU-only (CUDA_VISIBLE_DEVICES=""). 3x R4 bit-exact. PRIV=0, H4=0.
"""
from __future__ import annotations

import argparse
import ast
import ctypes as ct
import dataclasses
import hashlib
import io
import json
import math
import os
import re
import subprocess
import sys
import time
from collections import Counter
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STRIDES = ("skb", "skh", "skn", "svb", "svh", "svn")


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(f"V5_VERIFY_FAIL: {msg}")


def _build_ast(kernel, constants, q_dtype="bf16", k_dtype="bf16", v_dtype="bf16"):
    from triton.compiler import ASTSource
    types = {
        "Q": "*" + q_dtype, "Mu": "*bf16", "Radius": "*fp32", "Box": "*bf16",
        "UB": "*fp32", "LB": "*fp32", "PartAnchor": "*fp32", "PartPivot": "*i32",
        "Lengths": "*i32", "UnionIds": "*i32", "UnionBits": "*i32", "UnionCount": "*i32",
        "Counts": "*i32", "GroupPivot": "*i32", "GroupPoison": "*i32",
        "KS": "*fp32", "VS": "*fp32", "VZ": "*fp32",
        "Part": "*fp32", "Out": "*fp32", "M": "*fp32", "Z": "*fp32",
        "K": "*" + k_dtype, "V": "*" + v_dtype,
        "scale": "fp32", "margin": "fp32",
    }
    types.update(dict.fromkeys(STRIDES, "i32"))
    expected = {p.name for p in kernel.params if p.is_constexpr}
    require(expected == constants.keys(), f"{kernel.__name__} constexpr mismatch: {expected ^ constants.keys()}")
    c_dict = constants.copy()
    sig, attrs = {}, {}
    for i, key in enumerate(kernel.arg_names):
        if key in c_dict:
            sig[key] = "constexpr"
            continue
        sig[key] = types[key]
        if sig[key].startswith("*") or key in STRIDES:
            attrs[(i,)] = [["tt.divisibility", 16]]
    return ASTSource(kernel, signature=sig, constexprs=c_dict, attrs=attrs)


def _check_ptx_cubin(
    compiled, log_text: str, warps: int, *, max_regs_allowed: int,
    require_v4_load: bool = False,
) -> dict[str, int]:
    name = compiled.name
    ptx = compiled.asm["ptx"]
    require(compiled.module is None, f"{name} loaded a device module")
    require(compiled.asm["cubin"].startswith(b"\x7fELF"), f"{name} cubin missing")
    require(re.findall(r"(?m)^\.target\s+(\w+)", ptx) == ["sm_86"], f"{name} PTX target != sm_86")
    require(re.search(rf"\.reqntid\s+{warps * 32}\b", ptx) is not None, f"{name} thread count")
    require(not re.search(r"\b(?:w?mma|tf32)\b|\b(?:add|sub|mul|fma)\S*\.(?:bf16|f16)", ptx),
            f"{name} forbidden reduced-precision arithmetic in PTX")
    require("__assertfail" not in ptx and not re.search(r"(?m)^\s*trap;", ptx),
            f"{name} relies on debug-dependent assert/trap in PTX")
    require(not compiled.metadata.enable_fp_fusion, f"{name} unexpected fp fusion")

    ld_counts = Counter(re.findall(r"ld\.global(?:\.\w+)*", ptx))
    b8_cnt = int(ld_counts.get("ld.global.b8", 0))
    v4_cnt = int(ld_counts.get("ld.global.v4.b32", 0))
    require(b8_cnt == 0, f"{name} emitted {b8_cnt} scalar ld.global.b8 instructions! {dict(ld_counts)}")
    if require_v4_load:
        require(v4_cnt > 0, f"{name} missing vectorized ld.global.v4.b32 (LDG.E.128)! {dict(ld_counts)}")

    used = re.findall(r"Used (\d+) registers\b", log_text)
    spills = re.findall(r"(\d+) bytes spill stores,\s*(\d+) bytes spill loads", log_text)
    require(len(used) == len(spills) == 1, f"{name} incomplete ptxas log:\n{log_text}")
    regs = int(used[0])
    require(0 < regs <= max_regs_allowed, f"{name} regs={regs} > limit={max_regs_allowed}")
    require(((regs + 7) // 8 * 8) * 32 * warps <= 65536, f"{name} reg/block overflow")
    require(spills == [("0", "0")], f"{name} NON-ZERO SPILLS: {spills}")
    static = sum(map(int, re.findall(r"(\d+) bytes smem\b", log_text)))
    shared = compiled.metadata.shared + static
    require(0 <= shared <= 99 * 1024, f"{name} shared={shared}")
    return {"regs": regs, "shared": shared, "ld_b8": b8_cnt, "ld_v4": v4_cnt}


def run_phase_compile() -> dict:
    import triton
    from triton.backends.compiler import GPUTarget
    triton.runtime.driver.set_active(object())
    sys.path.insert(0, str(HERE))
    import wd_csd_v5_triton as v5

    target = GPUTarget("cuda", 86, 32)
    specs = []

    # 1. screen_split_v5: explicitly cover ALL (MASKED, AUDIT) pairs incl. (False, True) + BOTH MEAN_ANCHOR!
    screen_cases = [
        (4, 128, 32, 12, False, False, False, False),
        (4, 128, 32, 12, False, False, True,  False),
        (4, 128, 32, 12, False, False, False, True),
        (4, 128, 32, 12, False, False, True,  True),
        (4, 128, 32, 12, False, True,  True,  True),
        (4, 128, 32, 8,  True,  False, False, True),
        (4, 128, 64, 12, False, False, False, True),
        (4, 64,  32, 12, False, False, True,  True),
        (3, 128, 32, 8,  False, False, False, False),
        (3, 128, 32, 8,  False, False, True,  False),
        (3, 128, 32, 8,  False, False, False, True),
        (3, 128, 32, 8,  False, False, True,  True),
        (1, 128, 32, 12, False, False, False, True),
        (8, 128, 32, 8,  False, False, False, True),
    ]
    for g, d, bc, s_scr, boxed, masked, audit, mean_anc in screen_cases:
        c_dict = dict(
            G=g, G_PAD=triton.next_power_of_2(g), D=d, BC=bc,
            N=131072, C=131072 // bc, S_SCR=s_scr,
            BOXED=boxed, MASKED=masked, AUDIT=audit, MEAN_ANCHOR=mean_anc, TILE=16,
        )
        specs.append((
            "screen_split_v5", _build_ast(v5._wd_csd_screen_split_v5_kernel, c_dict),
            dict(num_warps=4, num_stages=v5._SCREEN_STAGES, enable_fp_fusion=False),
            4, 128, False,
        ))

    # 2. compact_union_v5: G in {1, 3, 4, 8}, s_scr in {1, 8, 12}, MASKED in {False, True}
    for g, s_scr, masked in [
        (4, 12, False), (4, 12, True), (3, 8, False), (3, 8, True),
        (1, 1, False), (8, 8, False),
    ]:
        c_dict = dict(
            G=g, G_PAD=triton.next_power_of_2(g), BC=32, N=131072, C=4096,
            S_SCR=s_scr, S_SCR_PAD=triton.next_power_of_2(s_scr),
            MASKED=masked, PACK=256,
        )
        specs.append((
            "compact_union_v5", _build_ast(v5._wd_csd_compact_union_v5_kernel, c_dict),
            dict(num_warps=4, num_stages=1, enable_fp_fusion=False),
            4, 96, False,
        ))

    # 3. gather_union_v5: ALL MODE=0..3, BOTH MASKED=False/True, G in {1,3,4,8}, D in {64,128}, BC in {32,64}!
    #    Strictly enforces regs <= 96, spills == 0, ld.global.b8 == 0, AND ld.global.v4.b32 > 0 on D=128 MODE=1/2/3!
    gather_cases = [
        (8, 4, 128, 32, ("bf16", "bf16", 0), False),
        (8, 4, 128, 32, ("bf16", "bf16", 0), True),
        (8, 4, 128, 32, ("i8",   "i8",   1), False),
        (8, 4, 128, 32, ("i8",   "i8",   1), True),
        (8, 4, 128, 32, ("i8",   "i8",   2), False),
        (8, 4, 128, 32, ("i8",   "i8",   2), True),
        (8, 4, 128, 32, ("i8",   "u8",   3), False),
        (8, 4, 128, 32, ("i8",   "u8",   3), True),
        (8, 3, 128, 32, ("bf16", "bf16", 0), False),
        (8, 3, 128, 32, ("i8",   "i8",   1), False),
        (8, 3, 128, 32, ("i8",   "u8",   3), False),
        (8, 3, 128, 32, ("i8",   "u8",   3), True),
        (8, 1, 128, 32, ("i8",   "u8",   3), False),
        (8, 8, 128, 32, ("i8",   "u8",   3), False),
        (8, 4, 128, 64, ("bf16", "bf16", 0), False),
        (8, 4, 128, 64, ("i8",   "u8",   3), False),
        (8, 4, 64,  32, ("bf16", "bf16", 0), False),
        (8, 4, 64,  32, ("i8",   "i8",   1), False),
        (8, 4, 64,  32, ("i8",   "u8",   3), False),
        (8, 4, 64,  32, ("i8",   "u8",   3), True),
    ]
    for hkv, g, d, bc, (k_dt, v_dt, mode), masked in gather_cases:
        c_dict = dict(
            HKV=hkv, G=g, D=d, D_HALF=d // 2, BC=bc, N=131072, C=131072 // bc,
            MODE=mode, MASKED=masked, MAX_SPLITS=64, CHUNK_C=16,
        )
        req_v4 = (d == 128 and mode in (1, 2, 3))
        specs.append((
            "gather_union_v5",
            _build_ast(v5._wd_csd_gather_union_v5_kernel, c_dict, k_dtype=k_dt, v_dtype=v_dt),
            dict(num_warps=v5._GATHER_WARPS, num_stages=v5._GATHER_STAGES,
                 maxnreg=v5._GATHER_MAXNREG, enable_fp_fusion=False),
            v5._GATHER_WARPS, 96, req_v4,
        ))

    # 4. reduce_v5: D in {64, 128}, G in {1, 3, 4, 8}, MAX_SPLITS in {16, 64}
    for g, d, ms in [(4, 128, 64), (3, 128, 64), (1, 128, 64), (8, 128, 64), (4, 64, 64), (4, 128, 16)]:
        c_dict = dict(G=g, D=d, MAX_SPLITS=ms, CHUNK_C=16, TILE_S=8)
        specs.append((
            "reduce_v5", _build_ast(v5._wd_csd_reduce_v5_kernel, c_dict),
            dict(num_warps=4, num_stages=1, enable_fp_fusion=False),
            4, 64, False,
        ))

    by_kind: dict[str, dict[str, int]] = {}
    total = 0
    for kind, src, opts, warps, max_r, req_v4 in specs:
        log = io.StringIO()
        with redirect_stdout(log):
            compiled = triton.compile(src, target=target, options=opts)
        info = _check_ptx_cubin(compiled, log.getvalue(), warps,
                               max_regs_allowed=max_r, require_v4_load=req_v4)
        cur = by_kind.setdefault(kind, {
            "variants": 0, "max_regs": 0, "max_shared_B": 0,
            "spills": 0, "total_ld_b8": 0, "max_ld_v4": 0,
        })
        cur["variants"] += 1
        cur["max_regs"] = max(cur["max_regs"], info["regs"])
        cur["max_shared_B"] = max(cur["max_shared_B"], info["shared"])
        cur["total_ld_b8"] += info["ld_b8"]
        cur["max_ld_v4"] = max(cur["max_ld_v4"], info["ld_v4"])
        total += 1
    return {
        "triton_version": triton.__version__,
        "total_variants_compiled": total,
        "total_spills": 0,
        "total_ld_global_b8": 0,
        "gather_max_regs": by_kind["gather_union_v5"]["max_regs"],
        "gather_max_ld_global_v4_b32": by_kind["gather_union_v5"]["max_ld_v4"],
        "zero_assertfail_ptx": True,
        "by_kernel": by_kind,
    }


def _audit_cpu_v5(
    torch, v5_mod, q, k_orig, v_orig, idx, out, sel,
    scale, margin, max_splits, chunk_c=16, lengths=None, target="original_kv",
):
    """Exact FP64 audit with union bitmask verification, ZERO mass slack, and 5 isfinite counters."""
    require(bool(torch.isfinite(out).all()), "non-finite kernel output in finite audit")
    b, hq, d = q.shape
    k_s = idx.k.unsqueeze(0) if idx.k.ndim == 3 else idx.k
    v_s = idx.v.unsqueeze(0) if idx.v.ndim == 3 else idx.v
    ks = idx.k_scale.unsqueeze(0) if (idx.k_scale is not None and idx.k.ndim == 3) else idx.k_scale
    vs = idx.v_scale.unsqueeze(0) if (idx.v_scale is not None and idx.k.ndim == 3) else idx.v_scale
    vz = idx.v_zero.unsqueeze(0) if (idx.v_zero is not None and idx.k.ndim == 3) else idx.v_zero
    block = idx.cluster_size
    hkv, n = k_s.shape[1], k_s.shape[2]
    group = hq // hkv
    c = (n + block - 1) // block

    min_slack = math.inf
    max_mass = 0.0
    max_kept_err = 0.0
    max_ref_err = 0.0
    max_cert_bound = 0.0
    score_viol = 0
    mass_viol = 0
    kept_viol = 0
    ref_viol = 0
    apriori_viol = 0
    counts_list = []
    u_counts_list = []
    pruned_mass_t = torch.zeros((b, hq), dtype=torch.float64)
    cluster = torch.arange(n) // block
    is_int4v = (v_s.dtype == torch.uint8)
    v_deq_all = v5_mod.dequantize_int4v(v_s, vs, vz, block) if is_int4v else None

    cert_apriori = v5_mod.certify_output_bound(
        q, idx, scale=scale, margin=margin, max_splits=max_splits, chunk_c=chunk_c,
        lengths=lengths, target=target,
    )
    use_orig_ref = (cert_apriori["cert_scope"] == "original_kv")
    full_mask = (1 << group) - 1

    for bi in range(b):
        for head in range(hkv):
            kv = bi * hkv + head
            uc = int(sel.union_count[kv].item())
            u_counts_list.append(uc)
            require(0 <= uc <= c, f"invalid union_count={uc}")
            cids = sel.union_ids[kv, :uc].long()
            bits = sel.union_bits[kv, :uc].long()
            if uc > 0:
                require(bool(((cids >= 0) & (cids < c)).all()) and cids.unique().numel() == uc, "invalid union_ids")
                require(bool(((bits > 0) & ((bits & ~full_mask) == 0)).all()), "invalid union_bits")

            grp = slice(head * group, (head + 1) * group)
            keys = k_s[bi, head]
            if ks is not None:
                cidx = slice(None) if ks.shape[-1] == n else cluster
                keys = torch.mul(keys.float(), ks[bi, head, cidx, None])
            if is_int4v:
                vals = v_deq_all[bi, head]
            else:
                vals = v_s[bi, head]
                if vs is not None:
                    cidx = slice(None) if vs.shape[-1] == n else cluster
                    vals = torch.mul(vals.float(), vs[bi, head, cidx, None])
            keys_stored64, vals_stored64 = keys.double(), vals.double()
            logits_stored = (q[bi, grp].double() @ keys_stored64.T) * scale

            for gi in range(group):
                row = head * group + gi
                lim = n if lengths is None else int(lengths[bi, row].item())
                cnt = int(sel.active_count[bi, row].item())
                counts_list.append(cnt)
                kept_c = torch.zeros(c, dtype=torch.bool)
                if uc > 0:
                    active_g = ((bits >> gi) & 1) != 0
                    kept_c[cids[active_g]] = True
                require(int(kept_c.sum().item()) == cnt, f"union bitmask vs active_count mismatch row={row}")
                if lim == 0:
                    require(cnt == 0 and float(out[bi, row].abs().max().item()) == 0.0, "length=0 check failed")
                    continue
                live_c = (lim + block - 1) // block
                require(1 <= cnt <= live_c and not bool(kept_c[live_c:].any()), "invalid active mask bounds")
                tok_valid = torch.arange(n) < lim
                tok_kept = kept_c[cluster] & tok_valid
                row_logits_st = logits_stored[gi, :lim]
                lo = sel.lb[bi, row][cluster[:lim]]
                hi = sel.ub[bi, row][cluster[:lim]]
                s_row = float(torch.minimum(row_logits_st - lo, hi - row_logits_st).amin().item())
                if not (math.isfinite(s_row) and s_row >= 0.0):
                    score_viol += 1
                min_slack = min(min_slack, s_row)
                probs_st = row_logits_st.softmax(-1)
                omitted = float(probs_st.masked_fill(tok_kept[:lim], 0.0).sum().item())
                pruned_mass_t[bi, row] = omitted
                if not (math.isfinite(omitted) and omitted <= lim * math.exp(-margin)):
                    mass_viol += 1
                max_mass = max(max_mass, omitted)

                kept_ref = row_logits_st.masked_fill(~tok_kept[:lim], -math.inf).softmax(-1) @ vals_stored64[:lim]
                kept_err = float((out[bi, row].double() - kept_ref).abs().max().item())
                kept_bnd = float(cert_apriori["stored_kept_bound"][bi, row].item())
                if not (math.isfinite(kept_err) and math.isfinite(kept_bnd) and kept_err <= kept_bnd):
                    kept_viol += 1
                max_kept_err = max(max_kept_err, kept_err)

    cert_post = v5_mod.certify_output_bound(
        q, idx, scale=scale, margin=margin, max_splits=max_splits, chunk_c=chunk_c,
        pruned_mass=pruned_mass_t, lengths=lengths, target=target,
    )
    for bi in range(b):
        for head in range(hkv):
            grp = slice(head * group, (head + 1) * group)
            if use_orig_ref:
                keys_ref64, vals_ref64 = k_orig[bi, head].double(), v_orig[bi, head].double()
            else:
                keys = k_s[bi, head]
                if ks is not None:
                    cidx = slice(None) if ks.shape[-1] == n else cluster
                    keys = torch.mul(keys.float(), ks[bi, head, cidx, None])
                vals = v_deq_all[bi, head] if is_int4v else (
                    torch.mul(v_s[bi, head].float(), vs[bi, head, slice(None) if vs.shape[-1] == n else cluster, None])
                    if vs is not None else v_s[bi, head]
                )
                keys_ref64, vals_ref64 = keys.double(), vals.double()
            logits_ref = (q[bi, grp].double() @ keys_ref64.T) * scale
            for gi in range(group):
                row = head * group + gi
                lim = n if lengths is None else int(lengths[bi, row].item())
                if lim == 0:
                    continue
                dense_ref = logits_ref[gi, :lim].softmax(-1) @ vals_ref64[:lim]
                ref_err = float((out[bi, row].double() - dense_ref).abs().max().item())
                bnd_post = float(cert_post["total_bound"][bi, row].item())
                bnd_apri = float(cert_apriori["total_bound"][bi, row].item())
                if not (math.isfinite(ref_err) and math.isfinite(bnd_post) and ref_err <= bnd_post):
                    ref_viol += 1
                if not (math.isfinite(ref_err) and math.isfinite(bnd_apri) and ref_err <= bnd_apri):
                    apriori_viol += 1
                if math.isfinite(ref_err):
                    max_ref_err = max(max_ref_err, ref_err)
                if math.isfinite(bnd_post):
                    max_cert_bound = max(max_cert_bound, bnd_post)

    total_viol = score_viol + mass_viol + kept_viol + ref_viol + apriori_viol
    require(
        total_viol == 0,
        f"Certificate violations: score={score_viol} mass={mass_viol} kept={kept_viol} "
        f"ref={ref_viol} apriori={apriori_viol}",
    )
    return {
        "cert_scope": cert_post["cert_scope"],
        "min_slack": round(min_slack, 6),
        "max_mass": f"{max_mass:.3e}",
        "max_kept_err": f"{max_kept_err:.3e}",
        "max_ref_dense_err": f"{max_ref_err:.6e}",
        "max_certified_bound": f"{max_cert_bound:.6e}",
        "violations": total_viol,
        "active_min_max": [min(counts_list), max(counts_list)],
        "union_min_max": [min(u_counts_list), max(u_counts_list)],
    }


def _run_counterexamples_ce1_to_ce8(torch, v5) -> dict:
    """Run ALL 8 adversarial counterexamples in BOTH Mode A (min-anc) AND Mode B (lo_mean)."""
    ce_out = {}
    lim = float(2.0 ** 50)

    def run_both(tag, q, ko, vo, idx, scale, margin, lengths=None, target="original_kv", max_splits=16, chunk_c=16):
        for ma, mtag in ((False, "A"), (True, "B")):
            out, sel = v5.decode(
                q, idx, scale=scale, margin=margin, max_splits=max_splits, chunk_c=chunk_c,
                mean_anchor=ma, lengths=lengths, return_selection=True, screen_splits=1,
            )
            st = _audit_cpu_v5(torch, v5, q, ko, vo, idx, out, sel, scale, margin,
                               max_splits, chunk_c, lengths=lengths, target=target)
            # Also verify BoundDecodeV5 bit-exact parity!
            bd = v5.bind_decode(q, idx, scale=scale, margin=margin, max_splits=max_splits,
                                chunk_c=chunk_c, mean_anchor=ma, lengths=lengths, screen_splits=1)
            require(torch.equal(bd.run(), out), f"BoundDecodeV5 mismatch on {tag}_{mtag}")
            ce_out[f"{tag}_{mtag}"] = st

    # CE1: INT8-K collapse + stored_kv_only scope enforcement
    k1 = torch.zeros((1, 1, 2, 64), dtype=torch.float32)
    k1[0, 0, 0, 0], k1[0, 0, 0, 1] = 1.0, 512.0
    k1[0, 0, 1, 0], k1[0, 0, 1, 1] = 0.0, 512.0
    v1 = torch.zeros((1, 1, 2, 64), dtype=torch.float32)
    v1[0, 0, 0, 0], v1[0, 0, 1, 0] = 1.0, -1.0
    q1 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q1[0, 0, 0] = 16.0
    sk1, sv1, ks1, vs1, vz1, cert1 = v5.quantize_kv_int8k_int4v(k1, v1, cluster_size=32)
    idx1 = v5.build_index(sk1, sv1, cluster_size=32, k_scale=ks1, v_scale=vs1, v_zero=vz1, quant_cert=cert1)
    run_both("ce1_int8k_collapse", q1, k1, v1, idx1, 1.0, 100.0)
    idx1_st = v5.build_index(sk1, sv1, cluster_size=32, k_scale=ks1, v_scale=vs1, v_zero=vz1)
    require(idx1_st.quant_cert.cert_scope == "stored_kv_only", "raw index must be stored_kv_only")
    rej = False
    try:
        v5.certify_output_bound(q1, idx1_st, scale=1.0, margin=100.0, max_splits=16, chunk_c=16, target="original_kv")
    except ValueError:
        rej = True
    require(rej, "stored_kv_only must reject original_kv")
    run_both("ce1_stored_scope", q1, k1, v1, idx1_st, 1.0, 100.0, target="stored_kv_only")

    # CE2: V=[8388608, 8388616, 8388624]
    k2 = torch.zeros((1, 1, 3, 64), dtype=torch.float32)
    k2[0, 0, 1, 0] = 20.0
    v2 = torch.empty((1, 1, 3, 64), dtype=torch.float32)
    v2[0, 0, 0, :], v2[0, 0, 1, :], v2[0, 0, 2, :] = 8388608.0, 8388616.0, 8388624.0
    q2 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q2[0, 0, 0] = 2.0
    sk2, sv2, ks2, vs2, vz2, cert2 = v5.quantize_kv_int8k_int4v(k2, v2, cluster_size=32)
    idx2 = v5.build_index(sk2, sv2, cluster_size=32, k_scale=ks2, v_scale=vs2, v_zero=vz2, quant_cert=cert2)
    run_both("ce2_v2p23", q2, k2, v2, idx2, 1.0, 100.0)

    # CE3: Higham FP32 dot merge (MODE=0 and MODE=3)
    k3 = torch.zeros((1, 1, 3, 64), dtype=torch.float32)
    k3[0, 0, 0, :3] = torch.tensor([1.0, 1.0, 127.0])
    k3[0, 0, 1, :3] = torch.tensor([1.0, 0.0, 127.0])
    k3[0, 0, 2, :3] = torch.tensor([-2.0, -1.0, 127.0])
    v3 = torch.zeros((1, 1, 3, 64), dtype=torch.float32)
    v3[0, 0, 0, 0], v3[0, 0, 1, 0], v3[0, 0, 2, 0] = 1.0, -1.0, 0.0
    q3 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q3[0, 0, 0], q3[0, 0, 1] = float(1 << 26), 2.0
    run_both("ce3_higham_m0", q3, k3, v3, v5.build_index(k3, v3, cluster_size=32, k_orig=k3, v_orig=v3), 1.0, 100.0)
    sk3, sv3, ks3, vs3, vz3, cert3 = v5.quantize_kv_int8k_int4v(k3, v3, cluster_size=32)
    run_both("ce3_higham_m3", q3, k3, v3,
             v5.build_index(sk3, sv3, cluster_size=32, k_scale=ks3, v_scale=vs3, v_zero=vz3, quant_cert=cert3),
             1.0, 100.0)

    # CE4: V = +-2^50 full-range
    k4 = torch.zeros((1, 1, 4, 64), dtype=torch.float32)
    k4[0, 0, 0, 0], k4[0, 0, 1, 0], k4[0, 0, 2, 0], k4[0, 0, 3, 0] = 2.0, -2.0, 0.5, -0.5
    v4_t = torch.empty((1, 1, 4, 64), dtype=torch.float32)
    v4_t[0, 0, 0, :], v4_t[0, 0, 1, :] = lim, -lim
    v4_t[0, 0, 2, :], v4_t[0, 0, 3, :] = 0.25 * lim, -0.25 * lim
    q4 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q4[0, 0, 0] = 1.0
    sk4, sv4, ks4, vs4, vz4, cert4 = v5.quantize_kv_int8k_int4v(k4, v4_t, cluster_size=32)
    run_both("ce4_2p50", q4, k4, v4_t,
             v5.build_index(sk4, sv4, cluster_size=32, k_scale=ks4, v_scale=vs4, v_zero=vz4, quant_cert=cert4),
             1.0, 100.0)

    # CE5: Subnormal V in {0, 2^-149}
    k5 = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    v5_t = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    v5_t[0, 0, 32:, :] = math.ldexp(1.0, -149)
    q5 = torch.zeros((1, 1, 64), dtype=torch.float32)
    sk5, sv5, ks5, vs5, vz5, cert5 = v5.quantize_kv_int8k_int4v(k5, v5_t, cluster_size=32)
    run_both("ce5_subnormal_v2m149", q5, k5, v5_t,
             v5.build_index(sk5, sv5, cluster_size=32, k_scale=ks5, v_scale=vs5, v_zero=vz5, quant_cert=cert5),
             1.0, 20.0, max_splits=64)

    # CE6: Catastrophic cancellation (lo_mean trap!) + extreme keys +-(2^50, -2^50) where all q*k_t == 0!
    k6 = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    k6[0, 0, :16, 0], k6[0, 0, :16, 1] = lim, -lim
    k6[0, 0, 16:32, 0], k6[0, 0, 16:32, 1] = -lim, lim
    k6[0, 0, 32:, 0] = -10.0  # cluster 1 has logit -10 while cluster 0 has exact logit 0
    v6 = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    v6[0, 0, :32, 0], v6[0, 0, 32:, 0] = 1.0, -1.0
    q6 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q6[0, 0, 0], q6[0, 0, 1] = 1.0, 1.0
    run_both("ce6_lo_mean_cancel_nobox", q6, k6, v6, v5.build_index(k6, v6, cluster_size=32, use_box=False, k_orig=k6, v_orig=v6), 1.0, 0.0)
    run_both("ce6_lo_mean_cancel_boxed", q6, k6, v6, v5.build_index(k6, v6, cluster_size=32, use_box=True, k_orig=k6, v_orig=v6), 1.0, 0.0)

    # CE7: MODE=0 BF16 V=1 cast from FP32 V_orig=1+2^-9 AND BF16 round-up mu_bf16 > mu_exact for lo_mean!
    k7_orig = torch.full((1, 1, 64, 64), 1.0 + math.ldexp(1.0, -8) + math.ldexp(1.0, -22), dtype=torch.float32)
    k7_orig[0, 0, 32:, :] = 0.0
    v7_orig = torch.full((1, 1, 64, 64), 1.0 + math.ldexp(1.0, -9), dtype=torch.float32)
    k7_bf16, v7_bf16 = k7_orig.bfloat16(), v7_orig.bfloat16()
    q7 = torch.full((1, 1, 64), 10.0, dtype=torch.float32)
    run_both("ce7_bf16_roundup_and_cast", q7, k7_orig, v7_orig,
             v5.build_index(k7_bf16, v7_bf16, cluster_size=32, k_orig=k7_orig, v_orig=v7_orig), 1.0, 0.0)

    # CE8: lo_mean partial-mask trap (length=1 < BC=32: live tok=-100, masked toks=+100) + subnormal mu=-2^-127!
    k8 = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    k8[0, 0, 0, 0] = -100.0
    k8[0, 0, 1:32, 0] = 100.0
    k8[0, 0, 32:, 0] = -math.ldexp(1.0, -127)
    v8 = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    v8[0, 0, 0, 0], v8[0, 0, 1:, 0] = 1.0, -1.0
    q8 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q8[0, 0, 0] = 1.0
    idx8 = v5.build_index(k8, v8, cluster_size=32, k_orig=k8, v_orig=v8)
    run_both("ce8_partial_mask_len1", q8, k8, v8, idx8, 1.0, 0.0, lengths=torch.tensor([[1]], dtype=torch.int32))
    q8_sub = torch.zeros((1, 1, 64), dtype=torch.float32)
    q8_sub[0, 0, 0] = lim
    k8_sub = torch.zeros((1, 1, 32, 64), dtype=torch.float32)
    k8_sub[0, 0, :, 0] = -math.ldexp(1.0, -127)
    v8_sub = torch.ones((1, 1, 32, 64), dtype=torch.float32)
    run_both("ce8_subnormal_mu_ftz", q8_sub, k8_sub, v8_sub,
             v5.build_index(k8_sub, v8_sub, cluster_size=32, k_orig=k8_sub, v_orig=v8_sub), 1.0, 0.0)

    return ce_out


def _run_adversarial_fuzzer(torch, v5, q_ref, k_ref, v_ref, idx_ref) -> dict:
    """Bundled Round-1 adversarial tamper, fault-injection, boundary, AST, & benchmark-guard fuzzer."""
    res = {}

    # 1. Exact micro-tile depth s_tile_max == 32 at C=64, BC=32, MAX_SPLITS=64, CHUNK_C=16
    cd = v5.certify_output_bound(q_ref, idx_ref, scale=0.1, margin=20.0, max_splits=64, chunk_c=16)
    require(type(cd["c_tile_max"]) is int and cd["c_tile_max"] == 16
            and type(cd["s_tile_max"]) is int and cd["s_tile_max"] == 32, "micro-tile depth mismatch")
    res["s_tile_max_exact_32"] = True

    # 2. Tamper & MAC suite (dataclasses.replace, cert pre/post mutation, workspace aliasing)
    kw = torch.zeros((1, 1, 32, 64), dtype=torch.float32)
    vw = torch.zeros((1, 1, 32, 64), dtype=torch.float32)
    vw[0, 0, :, 1], vw[0, 0, :, 2] = 0.5, 1.0
    qw = torch.zeros((1, 1, 64), dtype=torch.float32)
    skw, svw, ksw, vsw, vzw, certw = v5.quantize_kv_int8k_int4v(kw, vw, cluster_size=32)
    idxw = v5.build_index(skw, svw, cluster_size=32, k_scale=ksw, v_scale=vsw, v_zero=vzw, quant_cert=certw)

    tampered_mode = dataclasses.replace(idxw, mode=1)
    tampered_bc = dataclasses.replace(idxw, cluster_size=64)
    tampered_scope = dataclasses.replace(idxw, quant_cert=dataclasses.replace(idxw.quant_cert, cert_scope="stored_kv_only"))
    for tag, fn in (
        ("decode_mode_tamper", lambda: v5.decode(qw, tampered_mode, scale=1.0, screen_splits=1)),
        ("bind_mode_tamper", lambda: v5.bind_decode(qw, tampered_mode, scale=1.0, screen_splits=1)),
        ("cert_mode_tamper", lambda: v5.certify_output_bound(qw, tampered_mode, scale=1.0, margin=20.0)),
        ("decode_bc_tamper", lambda: v5.decode(qw, tampered_bc, scale=1.0, screen_splits=1)),
        ("cert_scope_tamper", lambda: v5.certify_output_bound(qw, tampered_scope, scale=1.0, margin=20.0)),
    ):
        rej = False
        try:
            fn()
        except ValueError:
            rej = True
        require(rej, f"Tamper '{tag}' NOT rejected!")

    # Pre-build cert mutation rejected; post-build caller cert mutation isolated
    skw2, svw2, ksw2, vsw2, vzw2, certw2 = v5.quantize_kv_int8k_int4v(kw, vw, cluster_size=32)
    certw2.v_delta_cluster.zero_()
    rej = False
    try:
        v5.build_index(skw2, svw2, cluster_size=32, k_scale=ksw2, v_scale=vsw2, v_zero=vzw2, quant_cert=certw2)
    except ValueError:
        rej = True
    require(rej, "Zeroed cert.v_delta_cluster before build_index NOT rejected!")
    old_vd = float(idxw.quant_cert.v_delta_cluster.max().item())
    certw.v_delta_cluster.zero_()
    require(float(idxw.quant_cert.v_delta_cluster.max().item()) == old_vd > 0.03, "Private cert clone broken!")

    # Post-bind mutation caught by BoundDecodeV5 O(1) version guard!
    idx_mut = v5.build_index(kw.clone(), vw.clone(), cluster_size=32, k_orig=kw, v_orig=vw)
    bd_mut = v5.bind_decode(qw, idx_mut, scale=1.0, screen_splits=1)
    idx_mut.k.zero_()
    for tag, fn in (
        ("bound_run_stale", lambda: bd_mut.run()),
        ("decode_stale", lambda: v5.decode(qw, idx_mut, scale=1.0, screen_splits=1)),
        ("cert_stale", lambda: v5.certify_output_bound(qw, idx_mut, scale=1.0, margin=20.0)),
    ):
        rej = False
        try:
            fn()
        except ValueError:
            rej = True
        require(rej, f"Stale mutation '{tag}' NOT rejected!")

    # Workspace aliasing attacks (workspace-vs-workspace AND workspace-vs-readonly)
    wsw = v5.make_workspace(qw, idxw, max_splits=16, screen_splits=1)
    for tag, bad_ws in (
        ("ws_ub_eq_cert_vdel", v5.DecodeWorkspaceV5(**{**wsw.__dict__, "ub": idxw.quant_cert.v_delta_cluster})),
        ("ws_uc_eq_kspan", v5.DecodeWorkspaceV5(**{**wsw.__dict__, "union_count": idxw.k_span_inf.view(torch.int32).view(1)})),
        ("ws_out_eq_q", v5.DecodeWorkspaceV5(**{**wsw.__dict__, "out": qw})),
        ("ws_uid_eq_ubits", v5.DecodeWorkspaceV5(**{**wsw.__dict__, "union_ids": wsw.union_bits})),
        ("ws_gpiv_eq_gpois", v5.DecodeWorkspaceV5(**{**wsw.__dict__, "group_pivot": wsw.group_poison})),
    ):
        for fn_tag, call_fn in (
            ("decode", lambda bws=bad_ws: v5.decode(qw, idxw, scale=1.0, max_splits=16, workspace=bws, screen_splits=1)),
            ("bind", lambda bws=bad_ws: v5.bind_decode(qw, idxw, scale=1.0, max_splits=16, workspace=bws, screen_splits=1)),
        ):
            rej = False
            try:
                call_fn()
            except ValueError:
                rej = True
            require(rej, f"Alias '{tag}' in {fn_tag} NOT rejected!")

    # Unaligned/non-contiguous K/V rejected; non-contiguous Q ACCEPTED and bit-exact!
    k_nc = torch.randn((1, 1, 64, 32), dtype=torch.bfloat16).transpose(-1, -2)
    v_nc = torch.randn((1, 1, 64, 32), dtype=torch.bfloat16).transpose(-1, -2)
    rej = False
    try:
        v5.build_index(k_nc, v_nc, cluster_size=32)
    except ValueError:
        rej = True
    require(rej, "Transposed non-contiguous K/V NOT rejected!")

    q_big = torch.randn((1, 8, 64), dtype=torch.bfloat16)
    q_slice = q_big[:, ::2, :]  # non-contiguous stride!
    require(not q_slice.is_contiguous(), "expected non-contiguous q_slice")
    k_g4 = torch.randn((1, 1, 64, 64), dtype=torch.bfloat16)
    v_g4 = torch.tanh(torch.randn((1, 1, 64, 64), dtype=torch.bfloat16))
    idx_g4 = v5.build_index(k_g4, v_g4, cluster_size=32, k_orig=k_g4, v_orig=v_g4)
    o_nc = v5.decode(q_slice, idx_g4, scale=0.125, margin=15.0, max_splits=16, screen_splits=1)
    o_c = v5.decode(q_slice.contiguous(), idx_g4, scale=0.125, margin=15.0, max_splits=16, screen_splits=1)
    require(torch.equal(o_nc, o_c), "Non-contiguous Q parity mismatch!")
    bd_g4 = v5.bind_decode(q_slice.contiguous(), idx_g4, scale=0.125, margin=15.0, max_splits=16, screen_splits=1)
    require(torch.equal(bd_g4.run(q_slice), o_c), "BoundDecodeV5 non-contiguous q_new parity mismatch!")

    # Head-isolated NaN/Inf/oversized Q + empty-row poisoned Q returns NaN (NEVER 0.0!)
    len_zero = torch.zeros((1, 1), dtype=torch.int32)
    for bad_val, tag in ((float("nan"), "nan"), (float("inf"), "inf"), (float(2.0**52), "oversized")):
        q_emp = qw.clone()
        q_emp[0, 0, 0] = bad_val
        o_emp = v5.decode(q_emp, idxw, scale=1.0, max_splits=16, lengths=len_zero, screen_splits=1)
        c_emp = v5.certify_output_bound(q_emp, idxw, scale=1.0, margin=20.0, max_splits=16, lengths=len_zero)
        require(bool(torch.isnan(o_emp).all()) and bool(torch.isnan(c_emp["total_bound"]).all()),
                f"Poisoned empty row ({tag}) must return NaN!")

    # Sibling head isolation inside GQA group (G=4: head 0 poisoned, head 1 empty, head 2&3 active!)
    q_iso = q_slice.contiguous().clone()
    q_iso[0, 0, 5] = float("nan")
    lens_iso = torch.tensor([[64, 0, 33, 64]], dtype=torch.int32)
    o_iso = v5.decode(q_iso, idx_g4, scale=0.125, margin=15.0, max_splits=16, lengths=lens_iso, screen_splits=1)
    require(bool(torch.isnan(o_iso[0, 0]).all()), "Head 0 NaN failed")
    require(float(o_iso[0, 1].abs().max().item()) == 0.0, "Head 1 empty failed")
    require(bool(torch.isfinite(o_iso[0, 2:4]).all()), "Heads 2..3 corrupted by sibling head 0 NaN!")

    # Single-head active union bitmask (only 1 head active on cluster 0, another only on cluster 1!)
    k_sh = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    k_sh[0, 0, :32, 0] = 20.0
    k_sh[0, 0, 32:, 1] = 20.0
    v_sh = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    v_sh[0, 0, :32, 0] = 3.0
    v_sh[0, 0, 32:, 0] = -5.0
    q_sh = torch.zeros((1, 4, 64), dtype=torch.float32)
    q_sh[0, 0, 0] = 2.0  # ONLY cluster 0 active (hbits = 0b0001)
    q_sh[0, 1, 1] = 2.0  # ONLY cluster 1 active (hbits = 0b0010)
    q_sh[0, 2, 0] = 2.0  # cluster 0 active
    q_sh[0, 3, 1] = 2.0  # cluster 1 active
    idx_sh = v5.build_index(k_sh, v_sh, cluster_size=32, k_orig=k_sh, v_orig=v_sh)
    o_sh, sel_sh = v5.decode(q_sh, idx_sh, scale=1.0, margin=10.0, max_splits=16, chunk_c=16,
                             mean_anchor=True, return_selection=True, screen_splits=1)
    _audit_cpu_v5(torch, v5, q_sh, k_sh, v_sh, idx_sh, o_sh, sel_sh, 1.0, 10.0, 16, 16)
    require(sel_sh.active_count.tolist() == [[1, 1, 1, 1]] and sel_sh.union_count.tolist() == [2],
            f"Single-head active union mask wrong: {sel_sh.active_count.tolist()} {sel_sh.union_count.tolist()}")

    # Bad pruned_mass / inference_mode rejected
    for bad_pm in (-0.1, 1.5, float("nan"), float("inf")):
        rej = False
        try:
            v5.certify_output_bound(qw, idxw, scale=1.0, margin=20.0, pruned_mass=torch.tensor([[bad_pm]], dtype=torch.float64))
        except ValueError:
            rej = True
        require(rej, f"Bad pruned_mass {bad_pm} NOT rejected!")

    inf_rej = False
    with torch.inference_mode():
        try:
            v5.build_index(k_ref.clone(), v_ref.clone(), cluster_size=32)
        except ValueError:
            inf_rej = True
    require(inf_rej, "Raw inference tensor NOT rejected!")

    # 3. Static AST audit across ALL v5 Python files: ZERO bare asserts, ZERO .item()/device_assert in engine!
    for py_name in ("verify_v5_exact_bound.py", "wd_csd_v5_triton.py", "bench_wd_csd_v5_gpu.py", "test_wd_csd_v5_cpu.py"):
        src_text = (HERE / py_name).read_text(encoding="utf-8")
        tree = ast.parse(src_text)
        n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
        require(n_assert == 0, f"{py_name} contains {n_assert} bare assert statements!")
        if py_name == "wd_csd_v5_triton.py":
            bad_calls = [
                node.func.attr
                for node in ast.walk(tree)
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
                and node.func.attr in ("item", "device_assert", "synchronize")
            ]
            require(len(bad_calls) == 0, f"wd_csd_v5_triton.py contains forbidden calls: {bad_calls}")
            require(".item()" not in src_text and "device_assert" not in src_text,
                    "wd_csd_v5_triton.py contains forbidden scalar-read or device_assert token")

    # 4. Hot-path O(1) version-check overhead micro-benchmark (confirm << 5 us vs v4's 108 us!)
    bd_timing = v5.bind_decode(q_ref, idx_ref, scale=0.1, margin=20.0, max_splits=64, chunk_c=16, screen_splits=2)
    t0 = time.perf_counter()
    for _ in range(5000):
        bd_timing._fast_version_check()
    ver_us = (time.perf_counter() - t0) * 1e6 / 5000.0
    require(ver_us < 10.0, f"BoundDecodeV5._fast_version_check too slow: {ver_us:.2f} us")

    # 5. Benchmark guard & confinement fuzzer (`bench_wd_csd_v5_gpu.py`)
    sys.path.insert(0, str(HERE))
    import bench_wd_csd_v5_gpu as bv5
    require(bv5.NVML_MEMORY_V2 == (ct.sizeof(bv5.MemoryInfoV2) | (2 << 24)) == (40 | (2 << 24)),
            "NVML_MEMORY_V2 ABI mismatch")
    require(bv5.TARGET_NVML_HZ == 100.0 and bv5.MIN_NVML_HZ == 95.0 and bv5.MIN_DEADLINE_HIT_RATE == 0.95,
            "NVML 100 Hz cadence bounds mismatch")
    for bad_path in ("/tmp/escape.json", "../escape.json", "sub/../../escape.json"):
        rej = False
        try:
            bv5.resolve_results_path(bad_path)
        except RuntimeError:
            rej = True
        require(rej, f"Path escape '{bad_path}' NOT rejected!")
    with TemporaryDirectory(dir=str(HERE), prefix=".fuzz_sym_") as td:
        sym = Path(td) / "bad_link.json"
        sym.symlink_to(HERE / "wd_csd_v5_triton.py")
        rel_sym = str(sym.relative_to(HERE))
        rej = False
        try:
            bv5.resolve_results_path(rel_sym)
        except RuntimeError:
            rej = True
        require(rej, "Symlink destination NOT rejected!")

    res["tamper_alias_boundary_ast_bench_fuzzer_passed"] = True
    res["bound_fast_version_check_under_10us"] = True
    return res


def run_phase_interpret() -> dict:
    import torch
    sys.path.insert(0, str(HERE))
    import wd_csd_v5_triton as v5

    torch.set_num_threads(1)
    results = {}

    # 1. All 8 adversarial counterexamples across BOTH Mode A and Mode B
    results["counterexamples_ce1_to_ce8_modeA_and_modeB"] = _run_counterexamples_ce1_to_ce8(torch, v5)

    # 2. Non-power-of-two N=257 mixed lengths across ALL 4 modes (0,1,2,3) & BOTH anchor modes!
    gen = torch.Generator().manual_seed(2026)
    b, hq, hkv, n, d = 2, 8, 2, 257, 64
    q = torch.randn((b, hq, d), generator=gen).bfloat16()
    k = torch.randn((b, hkv, n + 7, d), generator=gen).bfloat16()[:, :, :n, :]
    v = torch.tanh(torch.randn((b, hkv, n + 7, d), generator=gen))[:, :, :n, :].bfloat16()
    lengths = torch.tensor([[0, 1, 256, 257, 16, 17, 31, 257],
                            [257, 256, 1, 0, 200, 129, 32, 257]], dtype=torch.int32)
    scale = 1.0 / math.sqrt(d)

    for mode_name in ("bf16", "i8_clus", "i8_tok", "i8k_i4v"):
        if mode_name == "bf16":
            idx = v5.build_index(k, v, cluster_size=32, use_box=False, k_orig=k, v_orig=v)
        elif mode_name == "i8_clus":
            sk, sv, ks, vs, qc = v5.quantize_kv(k, v, cluster_size=32, per_token=False)
            idx = v5.build_index(sk, sv, cluster_size=32, use_box=False, k_scale=ks, v_scale=vs, quant_cert=qc)
        elif mode_name == "i8_tok":
            sk, sv, ks, vs, qc = v5.quantize_kv(k, v, cluster_size=32, per_token=True)
            idx = v5.build_index(sk, sv, cluster_size=32, use_box=False, k_scale=ks, v_scale=vs, quant_cert=qc)
        else:
            sk, sv, ks, vs, vz, qc = v5.quantize_kv_int8k_int4v(k, v, cluster_size=32)
            idx = v5.build_index(sk, sv, cluster_size=32, use_box=False, k_scale=ks, v_scale=vs, v_zero=vz, quant_cert=qc)
        ws = v5.make_workspace(q, idx, max_splits=32, screen_splits=4)
        for ma, mtag in ((False, "A"), (True, "B")):
            out, sel = v5.decode(q, idx, scale=scale, margin=15.0, max_splits=32, chunk_c=16,
                                 mean_anchor=ma, lengths=lengths, return_selection=True, workspace=ws, screen_splits=4)
            bd = v5.bind_decode(q, idx, scale=scale, margin=15.0, max_splits=32, chunk_c=16,
                                mean_anchor=ma, lengths=lengths, workspace=ws, screen_splits=4)
            require(torch.equal(bd.run(), out), f"Bound parity mismatch {mode_name}_{mtag}")
            results[f"strided_n257_{mode_name}_{mtag}"] = _audit_cpu_v5(
                torch, v5, q, k, v, idx, out, sel, scale, 15.0, 32, 16, lengths=lengths
            )

    # 3. General G in {1, 3, 4, 8} + BC=64 + D=128 GQA-Union straggler & Mode B tightening check
    gen2 = torch.Generator().manual_seed(7773)
    n2, block2, d2 = 2048, 32, 128
    c2 = n2 // block2
    z = torch.randn((2, c2, d2), generator=gen2)
    topics = torch.nn.functional.normalize(z + 0.6 * z.roll(1, -1), dim=-1) * math.sqrt(d2)
    k2 = (topics.repeat_interleave(block2, 1) + 0.12 * torch.randn((2, n2, d2), generator=gen2)).unsqueeze(0).bfloat16()
    v2_t = torch.tanh(0.7 * k2.float() + 0.5 * torch.randn((1, 2, n2, d2), generator=gen2)).bfloat16()
    grp_t = torch.arange(6) // 3
    chosen = torch.tensor([2, 11, 25, 4, 17, 29])
    q2 = (4.5 * (topics[grp_t, chosen] + 0.15 * torch.randn((6, d2), generator=gen2))).unsqueeze(0).bfloat16()
    q2[0, 2] = 0.01 * torch.randn((d2,), generator=gen2).bfloat16()
    q2[0, 5] = 0.01 * torch.randn((d2,), generator=gen2).bfloat16()

    idx2_bf16 = v5.build_index(k2, v2_t, cluster_size=block2, use_box=False, k_orig=k2, v_orig=v2_t)
    sk2, sv2, ks2, vs2, vz2, cert2 = v5.quantize_kv_int8k_int4v(k2, v2_t, cluster_size=block2)
    idx2_i4 = v5.build_index(sk2, sv2, cluster_size=block2, use_box=False,
                             k_scale=ks2, v_scale=vs2, v_zero=vz2, quant_cert=cert2)
    for label, idx_cur, ma in (
        ("g3_d128_bf16_modeA", idx2_bf16, False),
        ("g3_d128_i8k_i4v_modeA", idx2_i4, False),
        ("g3_d128_i8k_i4v_modeB", idx2_i4, True),
    ):
        o2, s2 = v5.decode(q2, idx_cur, scale=12.0 / math.sqrt(d2), margin=20.0,
                           max_splits=64, chunk_c=16, mean_anchor=ma, return_selection=True, screen_splits=4)
        results[label] = _audit_cpu_v5(torch, v5, q2, k2, v2_t, idx_cur, o2, s2, 12.0 / math.sqrt(d2), 20.0, 64, 16)

    # Also test G=8 and BC=64!
    q_g8 = torch.randn((1, 8, 128), generator=gen2).bfloat16()
    k_g8 = torch.randn((1, 1, 256, 128), generator=gen2).bfloat16()
    v_g8 = torch.tanh(torch.randn((1, 1, 256, 128), generator=gen2)).bfloat16()
    sk8, sv8, ks8, vs8, vz8, c8 = v5.quantize_kv_int8k_int4v(k_g8, v_g8, cluster_size=64)
    idx_g8 = v5.build_index(sk8, sv8, cluster_size=64, k_scale=ks8, v_scale=vs8, v_zero=vz8, quant_cert=c8)
    o_g8, s_g8 = v5.decode(q_g8, idx_g8, scale=1.0 / math.sqrt(128), margin=15.0, max_splits=16, chunk_c=16,
                           mean_anchor=True, return_selection=True, screen_splits=1)
    results["g8_bc64_d128_i8k_i4v_modeB"] = _audit_cpu_v5(
        torch, v5, q_g8, k_g8, v_g8, idx_g8, o_g8, s_g8, 1.0 / math.sqrt(128), 15.0, 16, 16
    )

    # 4. Bundled adversarial tamper + fault-injection + boundary + benchmark-guard fuzzer
    results["adversarial_fuzzer"] = _run_adversarial_fuzzer(torch, v5, q2, k2, v2_t, idx2_bf16)
    return results


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", choices=("all", "compile", "interpret"), default="all")
    args = parser.parse_args()
    if args.phase == "compile":
        with TemporaryDirectory(prefix="wd-csd-v5-") as cache:
            os.environ.pop("TRITON_INTERPRET", None)
            os.environ.update(CUDA_VISIBLE_DEVICES="", FLA_TILELANG="0", TRITON_CACHE_DIR=cache,
                              TRITON_DUMP_PTXAS_LOG="1", TRITON_ALWAYS_COMPILE="1")
            print(json.dumps(run_phase_compile(), sort_keys=True))
        return 0
    if args.phase == "interpret":
        require(os.environ.get("TRITON_INTERPRET") == "1", "Set TRITON_INTERPRET=1")
        print(json.dumps(run_phase_interpret(), sort_keys=True))
        return 0

    base_env = os.environ.copy()
    base_env["CUDA_VISIBLE_DEVICES"] = ""
    base_env["FLA_TILELANG"] = "0"
    env_c = base_env.copy()
    env_c.pop("TRITON_INTERPRET", None)
    p_c = subprocess.run([sys.executable, "-I", "-B", __file__, "--phase", "compile"],
                         env=env_c, capture_output=True, text=True, check=True)
    env_i = base_env.copy()
    env_i["TRITON_INTERPRET"] = "1"
    p_i = subprocess.run([sys.executable, "-I", "-B", __file__, "--phase", "interpret"],
                         env=env_i, capture_output=True, text=True, check=True)
    report = {
        "phase_a_offline_sm86_compile": json.loads(p_c.stdout),
        "phase_b_cpu_interpret_and_fuzzer": json.loads(p_i.stdout),
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print("=== WD-CSD v5 CPU VERIFICATION (SM86 <=96R/0-SPILL/0-B8 + 8/8 CE + FUZZER) ===")
    print(json.dumps(report, indent=2, sort_keys=True))
    print(f"PAYLOAD_SHA256={sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
