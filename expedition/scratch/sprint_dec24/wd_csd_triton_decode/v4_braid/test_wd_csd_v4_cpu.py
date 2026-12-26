#!/usr/bin/env python3
"""CPU-only verification of WD-CSD v4 (offline sm_86 0-spill PTX/cubin + TRITON_INTERPRET=1 end-to-end soundness).

Verifies BOTH:
  Phase A (--phase compile): Real sm_86 ptxas -v compilation of ALL 34 v4 kernel specializations
      asserting STRICTLY 0 register spills, 0 BF16/TF32/WMMA ops, and ZERO __assertfail/trap.
  Phase B (--phase interpret): Live CPU TRITON_INTERPRET=1 exact FP64 audit (strict 0 mass slack,
      isfinite-guarded violation counters) across ALL R1, R2, and R3 auditor counterexamples:
      - CE1..CE6: INT8-K collapse, V=[8388608,8388616,8388624], Higham FP32 dot merge (MODE=0 & 3),
        V=+-2^50 full-range, MODE=3 N=64 subnormal V in {0, 2^-149}, extreme keys +-(2^50, 2^50).
      - CE7 (R3 P0.4): MODE=0 BF16 V=1 from FP32 V_orig=1+2^-9 (0.001953125 exact cast error certified!).
      - R3 P0.1: dataclasses.replace(idx, mode=1) on MODE=3 rejected fail-closed!
      - R3 P0.2: cert.v_delta_cluster.zero_() before build_index rejected fail-closed (on exact R3 witness
        MODE=3 N=32 D=64 V row [0, 0.5, 1, ...])!
      - R3 P0.3: ws.ub = idx.quant_cert.v_delta_cluster (and ws.out = idx.k_span_inf, tile_offsets = count.view(-1),
        out = q_in) rejected fail-closed!
      - R3 P0.5: Unverified raw MODE=3 codes tagged cert_scope='stored_kv_only', reject target='original_kv',
        yet soundly certify stored_kv_only with 0 violations!
      - R3 P0.6: certify_output_bound validates index MAC/versions, rejects out-of-range/NaN pruned_mass,
        and returns NaN (NEVER 0.0!) for poisoned Q on empty rows (length==0)!
      - Production CHUNK_C=8 persistent queue wraparound on N=257 mixed lengths & 64x straggler skew.

Zero bare asserts. CPU-only (CUDA_VISIBLE_DEVICES=""). 3x R4 bit-exact. PRIV=0, H4=0.
"""
from __future__ import annotations

import argparse
import dataclasses
import hashlib
import io
import json
import math
import os
import re
import subprocess
import sys
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STRIDES = ("skb", "skh", "skn", "skd", "svb", "svh", "svn", "svd")


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(f"V4_VERIFY_FAIL: {msg}")


def _build_ast(kernel, constants, q_dtype="bf16", k_dtype="bf16", v_dtype="bf16", strided=False):
    from triton.compiler import ASTSource
    types = {
        "Q": "*" + q_dtype, "Mu": "*bf16", "Radius": "*fp32", "Box": "*bf16",
        "UB": "*fp32", "LB": "*fp32", "PartAnchor": "*fp32", "PartPivot": "*i32",
        "Lengths": "*i32", "Ids": "*i32", "Counts": "*i32", "Pivot": "*i32",
        "TileCounts": "*i32", "TileOffsets": "*i32", "TotalTiles": "*i32",
        "KS": "*fp32", "VS": "*fp32", "VZ": "*fp32",
        "Part": "*fp32", "Out": "*fp32", "M": "*fp32", "Z": "*fp32",
        "K": "*" + k_dtype, "V": "*" + v_dtype,
        "scale": "fp32", "margin": "fp32",
    }
    types.update(dict.fromkeys(STRIDES, "i32"))
    expected = {p.name for p in kernel.params if p.is_constexpr}
    require(expected == constants.keys(), f"{kernel.__name__} constexpr mismatch: {expected ^ constants.keys()}")
    c_dict = constants.copy()
    if "skd" in kernel.arg_names and not strided:
        c_dict.update(skd=1, svd=1)
    sig, attrs = {}, {}
    for i, key in enumerate(kernel.arg_names):
        if key in c_dict:
            sig[key] = "constexpr"
            continue
        sig[key] = types[key]
        if strided and key in ("K", "V", *STRIDES):
            continue
        if sig[key].startswith("*") or key in STRIDES:
            attrs[(i,)] = [["tt.divisibility", 16]]
    return ASTSource(kernel, signature=sig, constexprs=c_dict, attrs=attrs)


def _check_ptx_cubin(compiled, log_text: str, warps: int) -> tuple[int, int]:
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
    used = re.findall(r"Used (\d+) registers\b", log_text)
    spills = re.findall(r"(\d+) bytes spill stores,\s*(\d+) bytes spill loads", log_text)
    require(len(used) == len(spills) == 1, f"{name} incomplete ptxas log:\n{log_text}")
    regs = int(used[0])
    require(0 < regs <= 255, f"{name} regs={regs}")
    require(((regs + 7) // 8 * 8) * 32 * warps <= 65536, f"{name} reg/block overflow")
    require(spills == [("0", "0")], f"{name} NON-ZERO SPILLS: {spills}")
    static = sum(map(int, re.findall(r"(\d+) bytes smem\b", log_text)))
    shared = compiled.metadata.shared + static
    require(0 <= shared <= 99 * 1024, f"{name} shared={shared}")
    return regs, shared


def run_phase_compile() -> dict:
    import triton
    from triton.backends.compiler import GPUTarget
    triton.runtime.driver.set_active(object())
    sys.path.insert(0, str(HERE))
    import wd_csd_v4_triton as v4

    target = GPUTarget("cuda", 86, 32)
    specs = []

    for g, d, bc, s_scr, boxed, audit in [
        (4, 128, 32, 12, False, False), (4, 128, 32, 12, False, True),
        (4, 128, 32, 8, True, False), (4, 128, 64, 12, False, False),
        (4, 64, 32, 12, False, False), (3, 128, 32, 8, False, False),
        (3, 128, 32, 8, False, True), (1, 128, 32, 12, False, False),
    ]:
        c_dict = dict(G=g, G_PAD=triton.next_power_of_2(g), D=d, BC=bc,
                      N=131072, C=131072 // bc, S_SCR=s_scr,
                      BOXED=boxed, MASKED=audit, AUDIT=audit, TILE=16)
        specs.append(("screen_split_v4", _build_ast(v4._wd_csd_screen_split_v4_kernel, c_dict),
                      4, v4._SCREEN_STAGES))

    for s_scr, masked in product((1, 8, 12), (False, True)):
        c_dict = dict(BC=32, N=131072, C=4096, S_SCR=s_scr,
                      S_SCR_PAD=triton.next_power_of_2(s_scr),
                      MAX_TILES=128, CHUNK_C=8, MASKED=masked, PACK=256)
        specs.append(("compact_v4", _build_ast(v4._wd_csd_compact_v4_kernel, c_dict), 4, 1))

    for rows in (24, 32, 64):
        c_dict = dict(ROWS=rows, R_PAD=triton.next_power_of_2(rows))
        specs.append(("build_tile_queue_v4", _build_ast(v4._wd_csd_build_tile_queue_v4_kernel, c_dict), 1, 1))

    for (h, g), d, bc, (k_dt, v_dt, mode) in [
        ((32, 4), 128, 32, ("bf16", "bf16", 0)),
        ((32, 4), 128, 32, ("i8", "i8", 1)),
        ((32, 4), 128, 32, ("i8", "i8", 2)),
        ((32, 4), 128, 32, ("i8", "u8", 3)),
        ((32, 4), 128, 64, ("bf16", "bf16", 0)),
        ((32, 4), 128, 64, ("i8", "u8", 3)),
        ((32, 4), 64, 32, ("bf16", "bf16", 0)),
        ((32, 4), 64, 32, ("i8", "u8", 3)),
        ((24, 3), 128, 32, ("bf16", "bf16", 0)),
        ((24, 3), 128, 32, ("i8", "i8", 1)),
        ((24, 3), 128, 32, ("i8", "u8", 3)),
    ]:
        c_dict = dict(H=h, G=g, D=d, BC=bc, N=131072, C=131072 // bc,
                      MODE=mode, MASKED=False, ROWS=h, R_PAD=triton.next_power_of_2(h),
                      MAX_TILES=128, NUM_CTAS=96)
        specs.append(("persistent_gather_v4",
                      _build_ast(v4._wd_csd_persistent_gather_v4_kernel, c_dict, k_dtype=k_dt, v_dtype=v_dt),
                      v4._decode_warps(d, bc), v4._GATHER_STAGES))

    for d, mt in product((64, 128), (32, 64, 128)):
        c_dict = dict(D=d, MAX_TILES=mt, TILE_S=8)
        specs.append(("persistent_reduce_v4", _build_ast(v4._wd_csd_persistent_reduce_v4_kernel, c_dict), 4, 1))

    by_kind: dict[str, dict[str, int]] = {}
    total = 0
    for kind, src, warps, stages in specs:
        log = io.StringIO()
        with redirect_stdout(log):
            compiled = triton.compile(
                src, target=target,
                options=dict(num_warps=warps, num_stages=stages, enable_fp_fusion=False),
            )
        regs, shared = _check_ptx_cubin(compiled, log.getvalue(), warps)
        cur = by_kind.setdefault(kind, {"variants": 0, "max_regs": 0, "max_shared_B": 0, "spills": 0})
        cur["variants"] += 1
        cur["max_regs"] = max(cur["max_regs"], regs)
        cur["max_shared_B"] = max(cur["max_shared_B"], shared)
        total += 1
    return {
        "triton_version": triton.__version__,
        "total_variants_compiled": total,
        "total_spills": 0,
        "zero_assertfail_ptx": True,
        "by_kernel": by_kind,
    }


def _audit_cpu_v4(torch, v4_mod, q, k_orig, v_orig, idx, out, sel,
                  scale, margin, max_tiles, chunk_c=8, lengths=None, target="original_kv"):
    """Exact FP64 audit with strict 0 mass slack and fail-closed isfinite guards."""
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
    pruned_mass_t = torch.zeros((b, hq), dtype=torch.float64)
    cluster = torch.arange(n) // block
    is_int4v = (v_s.dtype == torch.uint8)
    v_deq_all = v4_mod.dequantize_int4v(v_s, vs, vz, block) if is_int4v else None

    cert_apriori = v4_mod.certify_output_bound(
        q, idx, scale=scale, margin=margin, max_tiles=max_tiles, chunk_c=chunk_c,
        lengths=lengths, target=target,
    )
    use_orig_ref = (cert_apriori["cert_scope"] == "original_kv")

    for bi in range(b):
        for head in range(hkv):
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
                if lim == 0:
                    require(cnt == 0 and float(out[bi, row].abs().max().item()) == 0.0, "length=0 check failed")
                    continue
                live_c = (lim + block - 1) // block
                ids = sel.active_ids[bi, row, :cnt].long()
                require(1 <= cnt <= live_c and bool(((ids >= 0) & (ids < live_c)).all())
                        and ids.unique().numel() == cnt, "invalid compact IDs")
                kept_c = torch.zeros(c, dtype=torch.bool)
                kept_c[ids] = True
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
                # Strict mass budget check (ZERO +1e-12 slack!)
                if not (math.isfinite(omitted) and omitted <= lim * math.exp(-margin)):
                    mass_viol += 1
                max_mass = max(max_mass, omitted)

                kept_ref = row_logits_st.masked_fill(~tok_kept[:lim], -math.inf).softmax(-1) @ vals_stored64[:lim]
                kept_err = float((out[bi, row].double() - kept_ref).abs().max().item())
                kept_bnd = float(cert_apriori["stored_kept_bound"][bi, row].item())
                if not (math.isfinite(kept_err) and math.isfinite(kept_bnd) and kept_err <= kept_bnd):
                    kept_viol += 1
                max_kept_err = max(max_kept_err, kept_err)

    cert_post = v4_mod.certify_output_bound(
        q, idx, scale=scale, margin=margin, max_tiles=max_tiles, chunk_c=chunk_c,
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
        "total_tiles": int(sel.total_tiles.item()),
    }


def _run_auditor_counterexamples(torch, v4) -> dict:
    """Run ALL R1, R2, and R3 auditor counterexamples (CE1-CE7) VERBATIM through live TRITON_INTERPRET=1!"""
    ce_out = {}

    # CE1: K=[(1,512),(0,512)], Q=(16,0), V=[1,-1], scale=1
    k1 = torch.zeros((1, 1, 2, 64), dtype=torch.float32)
    k1[0, 0, 0, 0], k1[0, 0, 0, 1] = 1.0, 512.0
    k1[0, 0, 1, 0], k1[0, 0, 1, 1] = 0.0, 512.0
    v1 = torch.zeros((1, 1, 2, 64), dtype=torch.float32)
    v1[0, 0, 0, 0], v1[0, 0, 1, 0] = 1.0, -1.0
    q1 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q1[0, 0, 0] = 16.0
    sk1, sv1, ks1, vs1, vz1, cert1 = v4.quantize_kv_int8k_int4v(k1, v1, cluster_size=32)
    idx1 = v4.build_index(sk1, sv1, cluster_size=32, k_scale=ks1, v_scale=vs1, v_zero=vz1, quant_cert=cert1)
    out1, sel1 = v4.decode(q1, idx1, scale=1.0, margin=100.0, max_tiles=16, chunk_c=8, num_ctas=4,
                           return_selection=True, screen_splits=1)
    ce_out["ce1_int8k_collapse"] = _audit_cpu_v4(torch, v4, q1, k1, v1, idx1, out1, sel1, 1.0, 100.0, 16, 8)
    # R3 P0.5: Direct build_index without quant_cert/originals -> cert_scope == "stored_kv_only"
    idx1_st = v4.build_index(sk1, sv1, cluster_size=32, k_scale=ks1, v_scale=vs1, v_zero=vz1)
    require(idx1_st.quant_cert.cert_scope == "stored_kv_only", "raw quantized index must be stored_kv_only")
    orig_rej = False
    try:
        v4.certify_output_bound(q1, idx1_st, scale=1.0, margin=100.0, max_tiles=16, chunk_c=8, target="original_kv")
    except ValueError:
        orig_rej = True
    require(orig_rej, "stored_kv_only index MUST reject target='original_kv'")
    out1_st, sel1_st = v4.decode(q1, idx1_st, scale=1.0, margin=100.0, max_tiles=16, chunk_c=8, num_ctas=4,
                                 return_selection=True, screen_splits=1)
    ce_out["ce1_stored_kv_only_scope"] = _audit_cpu_v4(
        torch, v4, q1, k1, v1, idx1_st, out1_st, sel1_st, 1.0, 100.0, 16, 8, target="stored_kv_only"
    )

    # CE2: V=[8388608, 8388616, 8388624]
    k2 = torch.zeros((1, 1, 3, 64), dtype=torch.float32)
    k2[0, 0, 1, 0] = 20.0
    v2 = torch.empty((1, 1, 3, 64), dtype=torch.float32)
    v2[0, 0, 0, :], v2[0, 0, 1, :], v2[0, 0, 2, :] = 8388608.0, 8388616.0, 8388624.0
    q2 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q2[0, 0, 0] = 2.0
    sk2, sv2, ks2, vs2, vz2, cert2 = v4.quantize_kv_int8k_int4v(k2, v2, cluster_size=32)
    idx2 = v4.build_index(sk2, sv2, cluster_size=32, k_scale=ks2, v_scale=vs2, v_zero=vz2, quant_cert=cert2)
    out2, sel2 = v4.decode(q2, idx2, scale=1.0, margin=100.0, max_tiles=16, chunk_c=8, num_ctas=4,
                           return_selection=True, screen_splits=1)
    ce_out["ce2_fp32_v2p23_exact"] = _audit_cpu_v4(torch, v4, q2, k2, v2, idx2, out2, sel2, 1.0, 100.0, 16, 8)

    # CE3: K=[(1,1,127),(1,0,127),(-2,-1,127)], Q=(2^26, 2, 0), V=[1,-1,0], scale=1
    k3 = torch.zeros((1, 1, 3, 64), dtype=torch.float32)
    k3[0, 0, 0, :3] = torch.tensor([1.0, 1.0, 127.0])
    k3[0, 0, 1, :3] = torch.tensor([1.0, 0.0, 127.0])
    k3[0, 0, 2, :3] = torch.tensor([-2.0, -1.0, 127.0])
    v3 = torch.zeros((1, 1, 3, 64), dtype=torch.float32)
    v3[0, 0, 0, 0], v3[0, 0, 1, 0], v3[0, 0, 2, 0] = 1.0, -1.0, 0.0
    q3 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q3[0, 0, 0], q3[0, 0, 1] = float(1 << 26), 2.0
    idx3_f32 = v4.build_index(k3, v3, cluster_size=32, k_orig=k3, v_orig=v3)
    out3_f32, sel3_f32 = v4.decode(q3, idx3_f32, scale=1.0, margin=100.0, max_tiles=16, chunk_c=8, num_ctas=4,
                                   return_selection=True, screen_splits=1)
    ce_out["ce3_higham_fp32_mode0"] = _audit_cpu_v4(torch, v4, q3, k3, v3, idx3_f32, out3_f32, sel3_f32, 1.0, 100.0, 16, 8)
    sk3, sv3, ks3, vs3, vz3, cert3 = v4.quantize_kv_int8k_int4v(k3, v3, cluster_size=32)
    idx3_i4 = v4.build_index(sk3, sv3, cluster_size=32, k_scale=ks3, v_scale=vs3, v_zero=vz3, quant_cert=cert3)
    out3_i4, sel3_i4 = v4.decode(q3, idx3_i4, scale=1.0, margin=100.0, max_tiles=16, chunk_c=8, num_ctas=4,
                                 return_selection=True, screen_splits=1)
    ce_out["ce3_higham_fp32_mode3"] = _audit_cpu_v4(torch, v4, q3, k3, v3, idx3_i4, out3_i4, sel3_i4, 1.0, 100.0, 16, 8)

    # CE4: V = +-2^50 full-range _LIMIT
    lim = float(2.0 ** 50)
    k4 = torch.zeros((1, 1, 4, 64), dtype=torch.float32)
    k4[0, 0, 0, 0], k4[0, 0, 1, 0], k4[0, 0, 2, 0], k4[0, 0, 3, 0] = 2.0, -2.0, 0.5, -0.5
    v4_t = torch.empty((1, 1, 4, 64), dtype=torch.float32)
    v4_t[0, 0, 0, :], v4_t[0, 0, 1, :] = lim, -lim
    v4_t[0, 0, 2, :], v4_t[0, 0, 3, :] = 0.25 * lim, -0.25 * lim
    q4 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q4[0, 0, 0] = 1.0
    sk4, sv4, ks4, vs4, vz4, cert4 = v4.quantize_kv_int8k_int4v(k4, v4_t, cluster_size=32)
    idx4 = v4.build_index(sk4, sv4, cluster_size=32, k_scale=ks4, v_scale=vs4, v_zero=vz4, quant_cert=cert4)
    out4, sel4 = v4.decode(q4, idx4, scale=1.0, margin=100.0, max_tiles=16, chunk_c=8, num_ctas=4,
                           return_selection=True, screen_splits=1)
    ce_out["ce4_full_range_2p50"] = _audit_cpu_v4(torch, v4, q4, k4, v4_t, idx4, out4, sel4, 1.0, 100.0, 16, 8)

    # CE5: MODE=3, N=64, BC=32, Q=K=0, V clusters constant 0 and 2^-149
    k5 = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    v5 = torch.zeros((1, 1, 64, 64), dtype=torch.float32)
    v5[0, 0, 32:, :] = math.ldexp(1.0, -149)
    q5 = torch.zeros((1, 1, 64), dtype=torch.float32)
    sk5, sv5, ks5, vs5, vz5, cert5 = v4.quantize_kv_int8k_int4v(k5, v5, cluster_size=32)
    idx5 = v4.build_index(sk5, sv5, cluster_size=32, k_scale=ks5, v_scale=vs5, v_zero=vz5, quant_cert=cert5)
    out5, sel5 = v4.decode(q5, idx5, scale=1.0, margin=20.0, max_tiles=128, chunk_c=8, num_ctas=4,
                           return_selection=True, screen_splits=1)
    ce_out["ce5_subnormal_v2m149"] = _audit_cpu_v4(torch, v4, q5, k5, v5, idx5, out5, sel5, 1.0, 20.0, 128, 8)

    # CE6: Valid extreme keys +-(2^50, 2^50) (radius sqrt(2)*2^50 > 2^50)
    k6 = torch.zeros((1, 1, 2, 64), dtype=torch.float32)
    k6[0, 0, 0, 0], k6[0, 0, 0, 1] = lim, lim
    k6[0, 0, 1, 0], k6[0, 0, 1, 1] = -lim, -lim
    v6 = torch.zeros((1, 1, 2, 64), dtype=torch.float32)
    v6[0, 0, 0, 0], v6[0, 0, 1, 0] = 1.0, -1.0
    q6 = torch.zeros((1, 1, 64), dtype=torch.float32)
    q6[0, 0, 0] = math.ldexp(1.0, -48)
    for ub_flag, tag in ((False, "ce6_extreme_keys_2p50_nobox"), (True, "ce6_extreme_keys_2p50_boxed")):
        idx6 = v4.build_index(k6, v6, cluster_size=32, use_box=ub_flag, k_orig=k6, v_orig=v6)
        require(float(idx6.radius.max().item()) > lim, "CE6 radius must exceed 2^50")
        out6, sel6 = v4.decode(q6, idx6, scale=1.0, margin=20.0, max_tiles=16, chunk_c=8, num_ctas=4,
                               return_selection=True, screen_splits=1)
        require(bool(torch.isfinite(out6).all()), f"{tag} was falsely poisoned to NaN!")
        ce_out[tag] = _audit_cpu_v4(torch, v4, q6, k6, v6, idx6, out6, sel6, 1.0, 20.0, 16, 8)

    # CE7 (R3 P0.4): MODE=0 BF16 V=1 cast from FP32 V_orig = 1 + 2^-9 (=1.001953125)!
    k7_orig = torch.zeros((1, 1, 32, 64), dtype=torch.float32)
    v7_orig = torch.full((1, 1, 32, 64), 1.0 + math.ldexp(1.0, -9), dtype=torch.float32)
    k7_bf16, v7_bf16 = k7_orig.bfloat16(), v7_orig.bfloat16()
    q7 = torch.zeros((1, 1, 64), dtype=torch.float32)
    idx7 = v4.build_index(k7_bf16, v7_bf16, cluster_size=32, k_orig=k7_orig, v_orig=v7_orig)
    require(idx7.quant_cert.cert_scope == "original_kv"
            and float(idx7.quant_cert.v_delta_cluster.max().item()) >= math.ldexp(1.0, -9),
            "CE7 MODE=0 must capture BF16 cast error 2^-9")
    out7, sel7 = v4.decode(q7, idx7, scale=1.0, margin=20.0, max_tiles=16, chunk_c=8, num_ctas=4,
                           return_selection=True, screen_splits=1)
    ce_out["ce7_mode0_bf16_from_fp32_orig"] = _audit_cpu_v4(torch, v4, q7, k7_orig, v7_orig, idx7, out7, sel7, 1.0, 20.0, 16, 8)

    return ce_out


def _run_security_and_contract_tests(torch, v4, q_ref, k_ref, v_ref, idx_ref) -> dict:
    """Verify ALL R1/R2/R3 security & tamper defenses."""
    res = {}

    # 1. R2 P0.5: Exact c_tile_max == 8 at C=64, MAX_TILES=128, CHUNK_C=8 (and pure Python int, no CUDA scalar!)
    cert_depth = v4.certify_output_bound(q_ref, idx_ref, scale=0.1, margin=20.0, max_tiles=128, chunk_c=8)
    require(type(cert_depth["c_tile_max"]) is int and cert_depth["c_tile_max"] == 8, "c_tile_max != 8")
    require(type(cert_depth["eta_sub_out"]) is float and cert_depth["eta_sub_out"] > 0.0, "eta_sub_out invalid")
    res["c64_chunk8_c_tile_max_exact_8"] = True

    # 2. R3 P0.1 + P0.2 + P0.3 EXACT AUDITOR WITNESS:
    #    MODE=3, N=32, D=64, Hq=Hkv=1, Q=K=0, each V row = [0, 0.5, 1, 0, ...]
    kw = torch.zeros((1, 1, 32, 64), dtype=torch.float32)
    vw = torch.zeros((1, 1, 32, 64), dtype=torch.float32)
    vw[0, 0, :, 1] = 0.5
    vw[0, 0, :, 2] = 1.0
    qw = torch.zeros((1, 1, 64), dtype=torch.float32)
    skw, svw, ksw, vsw, vzw, certw = v4.quantize_kv_int8k_int4v(kw, vw, cluster_size=32)
    idxw = v4.build_index(skw, svw, cluster_size=32, k_scale=ksw, v_scale=vsw, v_zero=vzw, quant_cert=certw)

    # (a) R3 P0.1: dataclasses.replace(idx, mode=1) on MODE=3 MUST raise in BOTH decode & certify_output_bound!
    tampered_mode = dataclasses.replace(idxw, mode=1)
    for fn_tag, call_fn in (
        ("decode_mode_tamper", lambda: v4.decode(qw, tampered_mode, scale=1.0, margin=20.0, max_tiles=16, chunk_c=8, num_ctas=4, screen_splits=1)),
        ("cert_mode_tamper", lambda: v4.certify_output_bound(qw, tampered_mode, scale=1.0, margin=20.0, max_tiles=16, chunk_c=8)),
    ):
        rej = False
        try:
            call_fn()
        except ValueError:
            rej = True
        require(rej, f"{fn_tag} was NOT rejected!")

    # (b) R3 P0.2: Zeroing cert.v_delta_cluster BEFORE build_index MUST be rejected!
    skw2, svw2, ksw2, vsw2, vzw2, certw2 = v4.quantize_kv_int8k_int4v(kw, vw, cluster_size=32)
    certw2.v_delta_cluster.zero_()
    cert_mut_rej = False
    try:
        v4.build_index(skw2, svw2, cluster_size=32, k_scale=ksw2, v_scale=vsw2, v_zero=vzw2, quant_cert=certw2)
    except ValueError:
        cert_mut_rej = True
    require(cert_mut_rej, "Zeroed cert.v_delta_cluster before build_index was NOT rejected!")

    # Also mutating external certw AFTER build_index MUST NOT alter idxw.quant_cert (private clone!)
    old_vdel = float(idxw.quant_cert.v_delta_cluster.max().item())
    certw.v_delta_cluster.zero_()
    require(float(idxw.quant_cert.v_delta_cluster.max().item()) == old_vdel > 0.03,
            "External cert mutation leaked into ClusterIndexV4!")

    # (c) R3 P0.3: ws.ub = idxw.quant_cert.v_delta_cluster (Hq=Hkv=1) MUST be rejected!
    wsw = v4.make_workspace(qw, idxw, max_tiles=16, screen_splits=1)
    ws_alias_cert = v4.DecodeWorkspaceV4(**{**wsw.__dict__, "ub": idxw.quant_cert.v_delta_cluster})
    ws_alias_span = v4.DecodeWorkspaceV4(**{**wsw.__dict__, "total_tiles": idxw.k_span_inf.view(torch.int32).view(1)})
    for bad_ws, tag in ((ws_alias_cert, "ws_ub_eq_cert_v_delta"), (ws_alias_span, "ws_eq_k_span_inf")):
        rej = False
        try:
            v4.decode(qw, idxw, scale=1.0, margin=20.0, max_tiles=16, chunk_c=8, num_ctas=4,
                      workspace=bad_ws, screen_splits=1)
        except ValueError:
            rej = True
        require(rej, f"Workspace aliasing '{tag}' was NOT rejected!")
    res["r3_p01_p02_p03_mode_cert_alias_rejected"] = True

    # 3. R3 P0.6: certify_output_bound validates index integrity, rejects bad pruned_mass, returns NaN for poisoned Q on empty rows!
    #    a) Poisoned Q (NaN, Inf, >2^50) with length=0 returns NaN (NEVER 0.0!) in BOTH decode & certify_output_bound!
    len_zero = torch.zeros((1, 1), dtype=torch.int32)
    for bad_val, tag in ((float("nan"), "nan_empty"), (float("inf"), "inf_empty"), (float(2.0 ** 52), "big_empty")):
        q_emp = qw.clone()
        q_emp[0, 0, 0] = bad_val
        o_emp = v4.decode(q_emp, idxw, scale=1.0, margin=20.0, max_tiles=16, chunk_c=8, num_ctas=4,
                          lengths=len_zero, screen_splits=1)
        c_emp = v4.certify_output_bound(q_emp, idxw, scale=1.0, margin=20.0, max_tiles=16, chunk_c=8, lengths=len_zero)
        require(bool(torch.isnan(o_emp).all()), f"decode {tag} not NaN")
        require(bool(torch.isnan(c_emp["total_bound"]).all()) and bool(torch.isnan(c_emp["stored_kept_bound"]).all()),
                f"certify_output_bound {tag} returned non-NaN!")

    #    b) Out-of-range / NaN pruned_mass MUST raise ValueError (NO silent clamping!)
    for bad_pm, tag in ((-0.1, "neg_pm"), (1.5, "gt1_pm"), (float("nan"), "nan_pm"), (float("inf"), "inf_pm")):
        pm = torch.tensor([[bad_pm]], dtype=torch.float64)
        rej = False
        try:
            v4.certify_output_bound(qw, idxw, scale=1.0, margin=20.0, max_tiles=16, chunk_c=8, pruned_mass=pm)
        except ValueError:
            rej = True
        require(rej, f"Bad pruned_mass ({tag}) was NOT rejected!")

    #    c) Mutated index tensor rejected by certify_output_bound too!
    idxw_mut = v4.build_index(kw.clone(), vw.clone(), cluster_size=32, k_orig=kw, v_orig=vw)
    idxw_mut.k.zero_()
    cert_stale_rej = False
    try:
        v4.certify_output_bound(qw, idxw_mut, scale=1.0, margin=20.0, max_tiles=16, chunk_c=8)
    except ValueError:
        cert_stale_rej = True
    require(cert_stale_rej, "certify_output_bound did NOT reject stale index!")
    res["r3_p06_cert_domain_and_empty_nan_enforced"] = True

    # 4. R1/R2 P0.6 NaN/Inf/oversized Q & poisoned v_scale tests
    q_nan = q_ref.clone()
    q_nan[0, 0, 3] = float("nan")
    out_nan = v4.decode(q_nan, idx_ref, scale=0.1, margin=20.0, max_tiles=32, chunk_c=8, num_ctas=8, screen_splits=2)
    require(bool(torch.isnan(out_nan[0, 0]).all()) and bool(torch.isfinite(out_nan[0, 1]).all()), "Q NaN poison failed")

    # 5. All other provenance forgery, inference-tensor, and workspace aliasing tests
    sk_p, sv_p, ks_p, vs_p, vz_p, cert_p = v4.quantize_kv_int8k_int4v(k_ref, v_ref, cluster_size=32)
    hand_forged = v4.QuantCertV4(
        torch.zeros_like(cert_p.k_delta_l2), torch.zeros_like(cert_p.k_delta_linf),
        torch.zeros_like(cert_p.v_delta_cluster), torch.zeros_like(cert_p.v_orig_inf),
        torch.zeros_like(cert_p.v_stored_inf), True,
    )
    _, _, _, _, _, unrelated_zero_cert = v4.quantize_kv_int8k_int4v(torch.zeros_like(k_ref), torch.zeros_like(v_ref), cluster_size=32)
    for label, call_fn in (
        ("hand_forged_cert", lambda: v4.build_index(sk_p, sv_p, cluster_size=32, k_scale=ks_p, v_scale=vs_p, v_zero=vz_p, quant_cert=hand_forged)),
        ("unrelated_zero_cert", lambda: v4.build_index(sk_p, sv_p, cluster_size=32, k_scale=ks_p, v_scale=vs_p, v_zero=vz_p, quant_cert=unrelated_zero_cert)),
        ("unrelated_zero_cert_with_orig", lambda: v4.build_index(sk_p, sv_p, cluster_size=32, k_scale=ks_p, v_scale=vs_p, v_zero=vz_p, quant_cert=unrelated_zero_cert, k_orig=k_ref, v_orig=v_ref)),
        ("unverified_v_delta_max_0", lambda: v4.build_index(sk_p, sv_p, cluster_size=32, k_scale=ks_p, v_scale=vs_p, v_zero=vz_p, v_delta_max=0.0)),
    ):
        rej = False
        try:
            call_fn()
        except ValueError:
            rej = True
        require(rej, f"Forgery '{label}' was NOT rejected!")

    # Inference tensor rejection & clone_inference isolation
    inf_rej = False
    with torch.inference_mode():
        k_inf, v_inf = k_ref.clone(), v_ref.clone()
        try:
            v4.build_index(k_inf, v_inf, cluster_size=32)
        except ValueError:
            inf_rej = True
    require(inf_rej, "Raw inference tensor was NOT rejected!")

    with torch.inference_mode():
        k_inf2, v_inf2 = k_ref.clone(), v_ref.clone()
        idx_ci = v4.build_index(k_inf2, v_inf2, cluster_size=32, clone_inference=True)
        o_bef = v4.decode(q_ref, idx_ci, scale=0.1, margin=20.0, max_tiles=32, chunk_c=8, num_ctas=8, screen_splits=2).clone()
        k_inf2.zero_()
        o_aft = v4.decode(q_ref, idx_ci, scale=0.1, margin=20.0, max_tiles=32, chunk_c=8, num_ctas=8, screen_splits=2).clone()
        require(torch.equal(o_bef, o_aft), "clone_inference=True leaked caller mutation!")
    idx_ci.k.zero_()
    stale_rej = False
    try:
        v4.decode(q_ref, idx_ci, scale=0.1, margin=20.0, max_tiles=32, chunk_c=8, num_ctas=8, screen_splits=2)
    except ValueError:
        stale_rej = True
    require(stale_rej, "Mutated index.k not rejected!")

    # R2 P0.3 tile_offsets=count.view(-1) 3-row C=1 & out=q_3r
    k_3r = torch.zeros((1, 1, 32, 64), dtype=torch.float32)
    v_3r = torch.zeros((1, 1, 32, 64), dtype=torch.float32)
    q_3r = torch.zeros((1, 3, 64), dtype=torch.float32)
    idx_3r = v4.build_index(k_3r, v_3r, cluster_size=32)
    ws_3r = v4.make_workspace(q_3r, idx_3r, max_tiles=16, screen_splits=1)
    for bad_ws, tag in (
        (v4.DecodeWorkspaceV4(**{**ws_3r.__dict__, "tile_offsets": ws_3r.count.view(-1)}), "tile_offsets_eq_count"),
        (v4.DecodeWorkspaceV4(**{**ws_3r.__dict__, "out": q_3r}), "out_eq_q"),
    ):
        rej = False
        try:
            v4.decode(q_3r, idx_3r, scale=0.1, margin=20.0, max_tiles=16, chunk_c=8, num_ctas=4,
                      workspace=bad_ws, screen_splits=1)
        except ValueError:
            rej = True
        require(rej, f"Workspace attack '{tag}' not rejected!")

    res["all_r1_r2_r3_security_contracts_passed"] = True
    return res


def run_phase_interpret() -> dict:
    import torch
    sys.path.insert(0, str(HERE))
    import wd_csd_v4_triton as v4

    torch.set_num_threads(1)
    results = {}

    results["auditor_counterexamples_ce1_to_ce7"] = _run_auditor_counterexamples(torch, v4)

    gen = torch.Generator().manual_seed(2026)
    b, hq, hkv, n, d = 2, 8, 2, 257, 64
    q = torch.randn((b, hq, d), generator=gen).bfloat16()
    k = torch.randn((b, hkv, n + 7, d), generator=gen).bfloat16()[:, :, :n, :]
    v = torch.tanh(torch.randn((b, hkv, n + 7, d), generator=gen))[:, :, :n, :].bfloat16()
    lengths = torch.tensor([[0, 1, 256, 257, 64, 128, 255, 257],
                            [257, 256, 1, 0, 200, 129, 32, 257]], dtype=torch.int32)
    scale = 1.0 / math.sqrt(d)

    for mode_name in ("bf16", "i8_clus", "i8_tok", "i8k_i4v"):
        vz = None
        qcert = None
        if mode_name == "bf16":
            sk, sv, ks, vs = k, v, None, None
            idx = v4.build_index(sk, sv, cluster_size=32, use_box=False, k_orig=k, v_orig=v)
        elif mode_name == "i8_clus":
            sk, sv, ks, vs, qcert = v4.quantize_kv(k, v, cluster_size=32, per_token=False)
            idx = v4.build_index(sk, sv, cluster_size=32, use_box=False, k_scale=ks, v_scale=vs, quant_cert=qcert)
        elif mode_name == "i8_tok":
            sk, sv, ks, vs, qcert = v4.quantize_kv(k, v, cluster_size=32, per_token=True)
            idx = v4.build_index(sk, sv, cluster_size=32, use_box=False, k_scale=ks, v_scale=vs, quant_cert=qcert)
        else:
            sk, sv, ks, vs, vz, qcert = v4.quantize_kv_int8k_int4v(k, v, cluster_size=32)
            idx = v4.build_index(sk, sv, cluster_size=32, use_box=False, k_scale=ks, v_scale=vs, v_zero=vz, quant_cert=qcert)
        ws = v4.make_workspace(q, idx, max_tiles=64, screen_splits=4)
        out, sel = v4.decode(q, idx, scale=scale, margin=15.0, max_tiles=64, chunk_c=8, num_ctas=8,
                             lengths=lengths, return_selection=True, workspace=ws, screen_splits=4)
        out2 = v4.decode(q, idx, scale=scale, margin=15.0, max_tiles=64, chunk_c=8, num_ctas=8,
                         lengths=lengths, return_selection=False, workspace=ws, screen_splits=4)
        require(torch.equal(out, out2), f"Workspace bit-parity mismatch on {mode_name}")
        results[f"strided_n257_chunk8_{mode_name}"] = _audit_cpu_v4(
            torch, v4, q, k, v, idx, out, sel, scale, 15.0, 64, 8, lengths=lengths
        )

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

    idx2_bf16 = None
    for label, use_i4 in (("g3_64x_straggler_chunk8_bf16", False), ("g3_64x_straggler_chunk8_i8k_i4v", True)):
        if use_i4:
            sk2, sv2, ks2, vs2, vz2, cert2 = v4.quantize_kv_int8k_int4v(k2, v2_t, cluster_size=block2)
            idx2 = v4.build_index(sk2, sv2, cluster_size=block2, use_box=False, k_scale=ks2, v_scale=vs2, v_zero=vz2, quant_cert=cert2)
        else:
            idx2 = v4.build_index(k2, v2_t, cluster_size=block2, use_box=False, k_orig=k2, v_orig=v2_t)
            idx2_bf16 = idx2
        out2, sel2 = v4.decode(q2, idx2, scale=12.0 / math.sqrt(d2), margin=20.0,
                               max_tiles=128, chunk_c=8, num_ctas=12, return_selection=True, screen_splits=4)
        st = _audit_cpu_v4(torch, v4, q2, k2, v2_t, idx2, out2, sel2, 12.0 / math.sqrt(d2), 20.0, 128, 8)
        require(st["active_min_max"] == [1, 64] and st["total_tiles"] > 12, "Straggler wraparound failed")
        results[label] = st

    results["security_and_contracts"] = _run_security_and_contract_tests(torch, v4, q2, k2, v2_t, idx2_bf16)
    return results


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", choices=("all", "compile", "interpret"), default="all")
    args = parser.parse_args()
    if args.phase == "compile":
        with TemporaryDirectory(prefix="wd-csd-v4-") as cache:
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
        "phase_b_cpu_interpret_soundness": json.loads(p_i.stdout),
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print("=== WD-CSD v4 CPU VERIFICATION (SM86 0-SPILL + 7/7 CE + ALL R3 TAMPER DEFENSES) ===")
    print(json.dumps(report, indent=2, sort_keys=True))
    print(f"PAYLOAD_SHA256={sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
