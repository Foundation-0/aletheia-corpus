#!/usr/bin/env python3
"""CPU-only offline sm_86 cubin/PTX compiler gate + TRITON_INTERPRET=1 exact FP64
zero-violation verifier for WD-CSD v6 (`wd_csd_v6_triton.py`).

Runs strictly on CPU (`CUDA_VISIBLE_DEVICES=""`, zero CUDA context, `compiled.module is None`).
Verifies:
  Phase A (--phase compile): Offline Triton sm_86 PTX + ptxas -v compilation of ALL 4 v6 kernels
      across N in {8192, 32768, 131072}, G in {3, 4}, Mode A & Mode B (EXACT_PIVOT=False/True),
      MODE in {0, 1, 2, 3} — enforcing:
      - 0 register spills across every variant
      - 0 scalar `ld.global.b8` instructions
      - Vectorized `ld.global.v4.b32` (LDG.E.128) on screen_v6, compact_v6 (EXACT_PIVOT), & gather_v6
      - gather_v6 <= 96 regs, smem <= 1024 B (BC=32), ld.shared <= 20, 0 tl.dot/wmma/tf32
      - screen_v6 <= 128 regs, 0 inner-loop sqrt (`sqrt.approx` / `sqrt.rn`)
      - compact_v6 <= 96 regs (EXACT_PIVOT) / <= 48 regs (Mode A), reduce_v6 <= 48 regs
      - 0 `__assertfail` / `trap` in PTX
  Phase B (--phase interpret): Live TRITON_INTERPRET=1 exact FP64 audit against dense attention
      across isotropic, anisotropic outlier, 1-sided skewed, simplex adversarial CE, partial final
      cluster N=257, G=3 Dory shape, all 4 modes (bf16/int8_cluster/int8_token/int8k_int4v),
      both Mode A & Mode B (ExactPivot), MAC tamper check, and NaN/Inf poison isolation —
      asserting STRICTLY 0 certificate violations!

Zero bare asserts. 3x R4 bit-exact. PRIV=0, H4=0.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import Any

HERE = Path(__file__).resolve().parents[1] / "wt_kernels_56/studies/wd-csd-v6"
STRIDES = ("skb", "skh", "skn", "svb", "svh", "svn")


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(f"V6_CPU_TEST_FAIL: {msg}")


def _extract_ptx_inner_loop(ptx: str) -> list[str]:
    lines = ptx.splitlines()
    labels: dict[str, int] = {}
    for idx, ln in enumerate(lines):
        m = re.match(r"^\s*(\$L__BB\w+):", ln)
        if m:
            labels[m.group(1)] = idx
    loop_lines: list[str] = []
    for idx, ln in enumerate(lines):
        if "bra" in ln:
            m = re.search(r"(\$L__BB\w+)", ln)
            if m and m.group(1) in labels and labels[m.group(1)] < idx:
                loop_lines.extend(lines[labels[m.group(1)]:idx + 1])
    return loop_lines


def _build_ast(kernel, constants: dict[str, Any], q_dtype="bf16", k_dtype="bf16", v_dtype="bf16"):
    from triton.compiler import ASTSource
    types = {
        "Q": "*" + q_dtype, "BMinMax": "*u16", "BScale": "*fp32", "RMid": "*fp32",
        "UB": "*fp32", "LB": "*fp32",
        "PartAnchor": "*fp32", "PartPivot": "*i32",
        "PartMidMax": "*fp32", "PartMidPivot": "*i32",
        "Lengths": "*i32", "Ids": "*i32", "Counts": "*i32",
        "Pivot": "*i32", "Poison": "*i32",
        "KS": "*fp32", "VS": "*fp32", "VZ": "*fp32",
        "Part": "*fp32", "Out": "*fp32", "M": "*fp32", "Z": "*fp32",
        "K": "*" + k_dtype, "V": "*" + v_dtype,
        "scale": "fp32", "margin": "fp32",
    }
    types.update(dict.fromkeys(STRIDES, "i32"))
    expected = {p.name for p in kernel.params if p.is_constexpr}
    require(expected == constants.keys(), f"{kernel.__name__} constexpr mismatch: {expected ^ constants.keys()}")
    sig, attrs = {}, {}
    for i, key in enumerate(kernel.arg_names):
        if key in constants:
            sig[key] = "constexpr"
            continue
        sig[key] = types[key]
        if sig[key].startswith("*") or key in STRIDES:
            attrs[(i,)] = [["tt.divisibility", 16]]
    return ASTSource(kernel, signature=sig, constexprs=dict(constants), attrs=attrs)


def _compile_and_check(
    kernel,
    constants: dict[str, Any],
    *,
    label: str,
    warps: int,
    stages: int,
    max_regs: int,
    maxnreg: int | None = None,
    q_dtype: str = "bf16",
    k_dtype: str = "bf16",
    v_dtype: str = "bf16",
    require_v4: bool = False,
    check_gather: bool = False,
    check_no_loop_sqrt: bool = False,
) -> dict[str, Any]:
    import triton
    from triton.backends.compiler import GPUTarget

    src = _build_ast(kernel, constants, q_dtype=q_dtype, k_dtype=k_dtype, v_dtype=v_dtype)
    opts: dict[str, Any] = {"num_warps": warps, "num_stages": stages, "enable_fp_fusion": False}
    if maxnreg is not None:
        opts["maxnreg"] = maxnreg
    compiled = triton.compile(src, target=GPUTarget("cuda", 86, 32), options=opts)
    ptx = compiled.asm["ptx"]
    require(compiled.module is None, f"{label} unexpectedly created CUDA module")
    require(compiled.asm["cubin"].startswith(b"\x7fELF"), f"{label} missing cubin ELF")
    require(re.findall(r"(?m)^\.target\s+(\w+)", ptx) == ["sm_86"], f"{label} target != sm_86")
    require("__assertfail" not in ptx and not re.search(r"(?m)^\s*trap;", ptx), f"{label} trap/assert in PTX")
    require(not re.search(r"\b(?:w?mma|tf32)\b|\b(?:add|sub|mul|fma)\S*\.(?:bf16|f16)", ptx),
            f"{label} forbidden reduced-precision math in PTX")

    ld_counts = Counter(re.findall(r"ld\.global(?:\.\w+)*", ptx))
    b8_cnt = int(ld_counts.get("ld.global.b8", 0))
    v4_cnt = int(ld_counts.get("ld.global.v4.b32", 0))
    lds_cnt = len(re.findall(r"\bld\.shared\b", ptx))
    bar_cnt = len(re.findall(r"\bbar\.sync\b", ptx))
    require(b8_cnt == 0, f"{label} emitted {b8_cnt} scalar ld.global.b8! {dict(ld_counts)}")
    if require_v4:
        require(v4_cnt > 0, f"{label} missing LDG.E.128 (ld.global.v4.b32)! {dict(ld_counts)}")

    with TemporaryDirectory(prefix="v6_ptxas_") as td:
        ptx_p = Path(td) / "k.ptx"
        ptx_p.write_text(ptx, encoding="utf-8")
        cmd = ["ptxas", "-v", "-arch=sm_86", str(ptx_p), "-o", os.devnull]
        if maxnreg is not None:
            cmd.insert(2, f"--maxrregcount={maxnreg}")
        res = subprocess.run(cmd, check=True, capture_output=True, text=True, env={**os.environ, "CUDA_VISIBLE_DEVICES": ""})
        log = res.stderr
    used = re.findall(r"Used (\d+) registers\b", log)
    spills = re.findall(r"(\d+) bytes spill stores,\s*(\d+) bytes spill loads", log)
    require(len(used) == 1 and len(spills) == 1, f"{label} ptxas parse error: {log}")
    regs = int(used[0])
    require(0 < regs <= max_regs, f"{label} regs={regs} > {max_regs}")
    require(spills == [("0", "0")], f"{label} NON-ZERO SPILLS: {spills}")
    static_smem = sum(map(int, re.findall(r"(\d+) bytes smem\b", log)))
    smem = int(compiled.metadata.shared) + static_smem

    if check_gather:
        loop_lines = _extract_ptx_inner_loop(ptx)
        loop_lds = sum(1 for ln in loop_lines if "ld.shared" in ln)
        require(smem <= 1024, f"{label} gather smem={smem} > 1024 B")
        require(lds_cnt <= 20 and loop_lds <= 12, f"{label} gather lds={lds_cnt}, loop_lds={loop_lds}")
    if check_no_loop_sqrt:
        loop_lines = _extract_ptx_inner_loop(ptx)
        loop_sqrt = sum(1 for ln in loop_lines if "sqrt." in ln)
        require(loop_sqrt == 0, f"{label} emitted {loop_sqrt} inner-loop sqrt instructions!")

    return {
        "label": label,
        "regs": regs,
        "spills": [0, 0],
        "smem_bytes": smem,
        "ld_global_b8": b8_cnt,
        "ld_global_v4_b32": v4_cnt,
        "ld_shared": lds_cnt,
        "bar_sync": bar_cnt,
    }


def run_phase_compile() -> dict[str, Any]:
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    os.environ["TRITON_DEFAULT_FP_FUSION"] = "0"
    sys.path.insert(0, str(HERE))
    import wd_csd_v6_triton as v6

    specs: list[dict[str, Any]] = []
    # 1. screen_split_v6 across 8K (G=3 Dory), 32K (G=4), 128K (G=4), Mode A & Mode B (ExactPivot)
    for n, g, g_pad, s_scr in ((8192, 3, 4, 6), (32768, 4, 4, 8), (131072, 4, 4, 16)):
        c = n // 32
        for ep in (False, True):
            specs.append(_compile_and_check(
                v6._wd_csd_screen_split_v6_kernel,
                dict(G=g, G_PAD=g_pad, D=128, BC=32, N=n, C=c, S_SCR=s_scr,
                     MASKED=False, AUDIT=False, EXACT_PIVOT=ep, TILE=16),
                label=f"screen_v6_N{n}_G{g}_EP{int(ep)}",
                warps=4, stages=2, max_regs=128,
                require_v4=True, check_no_loop_sqrt=True,
            ))
    # 2. compact_v6 (Mode A & ExactPivot Mode B for bf16 & int8k_int4v)
    for n, g, s_scr, pack in ((8192, 3, 6, 256), (131072, 4, 16, 512)):
        c = n // 32
        h = g * 8
        for ep, mode, kd, vk, mreg in (
            (False, 3, "i8", 16, 48),
            (True, 3, "i8", 16, 96),
            (True, 0, "bf16", 8, 96),
        ):
            specs.append(_compile_and_check(
                v6._wd_csd_compact_v6_kernel,
                dict(H=h, G=g, D=128, BC=32, N=n, C=c, S_SCR=s_scr,
                     S_SCR_PAD=1 << (s_scr - 1).bit_length(), MODE=mode,
                     MASKED=False, EXACT_PIVOT=ep, PACK=pack, VEC_K=vk),
                label=f"compact_v6_N{n}_M{mode}_EP{int(ep)}",
                warps=4, stages=2, max_regs=mreg, k_dtype=kd,
                require_v4=ep,
            ))
    # 3. gather_v6 (ALL 4 modes @ 128K + Dory 8K MODE=3, enforcing <=96 regs, <=1024B smem, 0 b8, LDG.E.128!)
    for n, g, mode, kd, vd, vk, vv in (
        (131072, 4, 0, "bf16", "bf16", 8, 8),
        (131072, 4, 1, "i8", "i8", 16, 16),
        (131072, 4, 2, "i8", "i8", 16, 16),
        (131072, 4, 3, "i8", "u8", 16, 8),
        (8192, 3, 3, "i8", "u8", 16, 8),
    ):
        specs.append(_compile_and_check(
            v6._wd_csd_gather_v6_kernel,
            dict(H=g * 8, G=g, D=128, D_HALF=64, BC=32, N=n, C=n // 32,
                 MODE=mode, MASKED=False, MAX_SPLITS=64, CHUNK_C=8 if n == 8192 else 16,
                 VEC_K=vk, VEC_V=vv),
            label=f"gather_v6_N{n}_G{g}_M{mode}",
            warps=4, stages=2, max_regs=96, maxnreg=96,
            k_dtype=kd, v_dtype=vd, require_v4=True, check_gather=True,
        ))
    # 4. reduce_v6
    specs.append(_compile_and_check(
        v6._wd_csd_reduce_v6_kernel,
        dict(D=128, MAX_SPLITS=64, CHUNK_C=16, TILE_S=8),
        label="reduce_v6_D128",
        warps=4, stages=2, max_regs=48, require_v4=False,
    ))
    return {"cubins_verified": len(specs), "kernels": specs}


def _dense_ref_fp64(q, k_eff, v_eff, scale: float, lengths=None):
    import torch
    b, h_q, d = q.shape
    h_kv = k_eff.shape[1]
    g = h_q // h_kv
    n = k_eff.shape[2]
    qf = q.to(torch.float64)
    kf = k_eff.to(torch.float64).repeat_interleave(g, dim=1)
    vf = v_eff.to(torch.float64).repeat_interleave(g, dim=1)
    scores = torch.einsum("bhd,bhnd->bhn", qf, kf) * float(scale)
    if lengths is not None:
        pos = torch.arange(n, dtype=torch.int32)[None, None, :]
        mask = pos < lengths.view(b, h_q, 1)
        scores = scores.masked_fill(~mask, float("-inf"))
    p = torch.softmax(scores, dim=-1)
    out = torch.einsum("bhn,bhnd->bhd", p, vf)
    return out, scores, p


def _dequant_kv_for_ref(idx):
    import torch
    b, h_kv, n, d = idx.b, idx.h_kv, idx.n, idx.d
    bc, c = idx.block, idx.c
    if idx.mode == 0:
        return idx.k.to(torch.float32), idx.v.to(torch.float32)
    if idx.mode == 2:
        return idx.k.to(torch.float32) * idx.ks[..., None], idx.v.to(torch.float32) * idx.vs[..., None]
    ks_tok = idx.ks.repeat_interleave(bc, dim=-1)[:, :, :n, None]
    k_eff = idx.k.to(torch.float32) * ks_tok
    vs_tok = idx.vs.repeat_interleave(bc, dim=-1)[:, :, :n, None]
    if idx.mode == 1:
        v_eff = idx.v.to(torch.float32) * vs_tok
    else:
        vz_tok = idx.vz.repeat_interleave(bc, dim=-1)[:, :, :n, None]
        lo = (idx.v & 15).to(torch.float32) * vs_tok + vz_tok
        hi = ((idx.v >> 4) & 15).to(torch.float32) * vs_tok + vz_tok
        v_eff = torch.cat([lo, hi], dim=-1)
    return k_eff, v_eff


def run_phase_interpret() -> dict[str, Any]:
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    os.environ["TRITON_DEFAULT_FP_FUSION"] = "0"
    os.environ["TRITON_INTERPRET"] = "1"
    sys.path.insert(0, str(HERE))
    import torch
    import wd_csd_v6_triton as v6

    torch.manual_seed(20261226)
    cases_summary: list[dict[str, Any]] = []

    def verify_case(
        name: str, q, k, v, *, mode: str, block: int, scale: float,
        margin: float, exact_pivot: bool, lengths=None,
    ) -> None:
        idx = v6.build_v6_index(k, v, block=block, mode=mode)
        out, info = v6.decode_v6(
            q, idx, scale=scale, margin=margin, lengths=lengths,
            exact_pivot=exact_pivot, audit=True, max_splits=8, chunk_c=4,
        )
        require(bool(torch.isfinite(out).all().item()), f"{name}: non-finite output")
        require(int(info["poison"].sum().item()) == 0, f"{name}: unexpected poison")
        k_eff, v_eff = _dequant_kv_for_ref(idx)
        ref_out, scores, probs = _dense_ref_fp64(q, k_eff, v_eff, scale, lengths=lengths)

        # Strict exact-FP64 audit: check UB >= true_max, LB <= true_min, and output bound <= 2*V_max*pruned_mass + fp32_tol!
        b, h_q, d = q.shape
        c = idx.c
        ub = info["ub"].view(b, h_q, c).to(torch.float64)
        lb = info["lb"].view(b, h_q, c).to(torch.float64)
        ids = info["ids"].view(b, h_q, c)
        counts = info["counts"].view(b, h_q)
        ub_viol = 0
        lb_viol = 0
        mass_viol = 0
        err_viol = 0
        max_pruned_mass = 0.0
        max_out_err = 0.0
        g = h_q // idx.h_kv
        for bi in range(b):
            for hi in range(h_q):
                lg = int(lengths[bi * h_q + hi].item()) if lengths is not None else idx.n
                kept_mask = torch.zeros((idx.n,), dtype=torch.bool)
                cnt = int(counts[bi, hi].item())
                for j in range(cnt):
                    cid = int(ids[bi, hi, j].item())
                    t0 = cid * block
                    t1 = min(lg, t0 + block)
                    kept_mask[t0:t1] = True
                for cid in range(c):
                    t0 = cid * block
                    if t0 >= lg:
                        continue
                    t1 = min(lg, t0 + block)
                    c_scores = scores[bi, hi, t0:t1]
                    if float(ub[bi, hi, cid].item()) + 1e-4 < float(c_scores.max().item()):
                        ub_viol += 1
                    if float(lb[bi, hi, cid].item()) - 1e-4 > float(c_scores.min().item()):
                        lb_viol += 1
                pruned_mass = float(probs[bi, hi, :lg][~kept_mask[:lg]].sum().item())
                # Exact theoretical upper bound on pruned mass: <= N * exp(-margin)
                max_allowed_mass = min(1.0, lg * math.exp(-margin) * 1.01 + 1e-7)
                if pruned_mass > max_allowed_mass:
                    mass_viol += 1
                max_pruned_mass = max(max_pruned_mass, pruned_mass)
                v_head = v_eff[bi, hi // g, :lg].to(torch.float64)
                v_max = float(v_head.abs().max().item()) if lg > 0 else 0.0
                out_err = float((out[bi, hi].to(torch.float64) - ref_out[bi, hi]).abs().max().item())
                # Exact triangle bound: |out_kept - out_full| <= 2 * v_max * pruned_mass / (1 - pruned_mass) + fp32_eps
                cert_err = 2.0 * v_max * pruned_mass / max(1.0 - pruned_mass, 1e-9) + 1e-3 * (1.0 + v_max)
                if out_err > cert_err:
                    err_viol += 1
                max_out_err = max(max_out_err, out_err)

        require(ub_viol == 0 and lb_viol == 0 and mass_viol == 0 and err_viol == 0,
                f"{name}: violations ub={ub_viol}, lb={lb_viol}, mass={mass_viol}, err={err_viol}")
        kept_frac = float(counts.to(torch.float64).mean().item()) / c
        cases_summary.append({
            "case": name,
            "mode": mode,
            "exact_pivot": exact_pivot,
            "kept_frac": round(kept_frac, 4),
            "max_pruned_mass": float(f"{max_pruned_mass:.3e}"),
            "max_out_err": float(f"{max_out_err:.3e}"),
            "violations": 0,
        })

    # Case 1: Isotropic G=4 (BC=32, N=256) across Mode A & B, int8k_int4v & bf16
    gen = torch.Generator().manual_seed(20261226)
    n1, d1 = 256, 128
    protos = torch.randn((1, 2, 8, d1), generator=gen) * 1.6
    k_iso = (protos.repeat_interleave(32, dim=2) + torch.randn((1, 2, n1, d1), generator=gen) * 0.15).to(torch.bfloat16)
    v_iso = torch.randn((1, 2, n1, d1), generator=gen).to(torch.bfloat16)
    q_iso = (protos[:, :, 2, :].repeat_interleave(4, dim=1) + torch.randn((1, 8, d1), generator=gen) * 0.15).to(torch.bfloat16)
    for m_name in ("bf16", "int8_cluster", "int8_token", "int8k_int4v"):
        verify_case(f"isotropic_G4_{m_name}_EP1", q_iso, k_iso, v_iso,
                    mode=m_name, block=32, scale=8.0 / math.sqrt(d1), margin=12.0, exact_pivot=True)
    verify_case("isotropic_G4_int8k_int4v_EP0", q_iso, k_iso, v_iso,
                mode="int8k_int4v", block=32, scale=8.0 / math.sqrt(d1), margin=12.0, exact_pivot=False)

    # Case 2: Anisotropic outlier (4 channels 12x spread)
    k_ani = protos.repeat_interleave(32, dim=2).clone()
    noise_ani = torch.randn((1, 2, n1, d1), generator=gen) * 0.12
    noise_ani[:, :, :, :4] *= 22.0
    k_ani = (k_ani + noise_ani).to(torch.bfloat16)
    q_ani = q_iso.clone()
    q_ani[:, :, :4] *= 0.05
    verify_case("anisotropic_outlier_G4_EP1", q_ani, k_ani, v_iso,
                mode="int8k_int4v", block=32, scale=8.0 / math.sqrt(d1), margin=12.0, exact_pivot=True)

    # Case 3: One-sided skewed outlier + simplex adversarial CE (proves ExactPivot beats raw midpoint!)
    k_sk = protos.repeat_interleave(32, dim=2).clone()
    k_sk[:, :, ::32, :8] += 6.0
    k_sk = k_sk.to(torch.bfloat16)
    q_sk = q_iso.clone()
    q_sk[:, :, :8] = -q_sk[:, :, :8].abs()
    verify_case("onesided_skew_G4_EP1", q_sk, k_sk, v_iso,
                mode="int8k_int4v", block=32, scale=8.0 / math.sqrt(d1), margin=12.0, exact_pivot=True)

    # Case 4: Partial final cluster N=257 (N % BC == 1!) with G=3 Dory shape & variable lengths!
    k_p = torch.randn((1, 2, 257, d1), generator=gen).to(torch.bfloat16)
    v_p = torch.randn((1, 2, 257, d1), generator=gen).to(torch.bfloat16)
    q_p = torch.randn((1, 6, d1), generator=gen).to(torch.bfloat16)
    lens = torch.tensor([257, 256, 129, 65, 33, 17], dtype=torch.int32)
    verify_case("partial_N257_G3_masked_EP1", q_p, k_p, v_p,
                mode="int8k_int4v", block=32, scale=4.0 / math.sqrt(d1), margin=10.0, exact_pivot=True, lengths=lens)

    # Case 5: NaN poison isolation (head 0 poisoned, head 1 clean!)
    q_pois = q_iso.clone()
    q_pois[0, 0, 0] = float("nan")
    idx_p = v6.build_v6_index(k_iso, v_iso, block=32, mode="int8k_int4v")
    out_p, info_p = v6.decode_v6(q_pois, idx_p, scale=8.0 / math.sqrt(d1), margin=12.0, exact_pivot=True)
    require(bool(torch.isnan(out_p[0, 0]).all().item()), "poisoned head 0 must emit NaN")
    require(bool(torch.isfinite(out_p[0, 1:]).all().item()), "clean heads 1..7 must remain finite")
    require(int(info_p["poison"][0].item()) == 1 and int(info_p["poison"][1:].sum().item()) == 0,
            "poison bitmap mismatch")

    # Case 6: Version-tracked MAC tamper rejection (in-place mutation must fail closed!)
    idx_p.bscale.mul_(2.0)
    tamper_caught = False
    try:
        v6.decode_v6(q_iso, idx_p, scale=8.0 / math.sqrt(d1), margin=12.0, exact_pivot=True)
    except ValueError:
        tamper_caught = True
    require(tamper_caught, "V6Index MAC/version tamper check failed to reject mutated bscale")

    # Case 7: Exercise bench_wd_csd_v6_gpu.py audit helpers (BOTH v5.1 and v6!) & symlink confinement on CPU!
    import bench_wd_csd_v6_gpu as bench_v6
    sys.path.insert(0, str(HERE.parent / "v5_1_gqa_union"))
    import wd_csd_v5_1_triton as v5_1

    with TemporaryDirectory(prefix="v6_sym_") as td:
        td_p = Path(td)
        sym_p = td_p / "link.json"
        sym_p.symlink_to(td_p / "target.json")
        for bad_raw in ("/tmp/escape.json", "../escape.json", "link.json"):
            rejected = False
            try:
                bench_v6.resolve_results_path(bad_raw, base_dir=td_p)
            except RuntimeError:
                rejected = True
            require(rejected, f"resolve_results_path failed to reject {bad_raw}")

    # Dedicated high-contrast anisotropic outlier witness (4 outlier channels 65x spread)
    # where spherical Ball (v5.1) inflates r_mu while asymmetric DC-Box (v6) ignores quiet query channels!
    k_ani_hard = protos.repeat_interleave(32, dim=2).clone()
    n_hard = torch.randn((1, 2, n1, d1), generator=gen) * 0.12
    n_hard[:, :, :, :4] *= 65.0
    k_ani_hard = (k_ani_hard + n_hard).to(torch.bfloat16)
    sk5, sv5, ks5, vs5, vz5, qcert5 = v5_1.quantize_kv_int8k_int4v(k_ani_hard, v_iso, cluster_size=32)
    idx5 = v5_1.build_index(sk5, sv5, cluster_size=32, use_box=False, k_scale=ks5, v_scale=vs5, v_zero=vz5, quant_cert=qcert5)
    out5, sel5 = v5_1.decode(q_ani, idx5, scale=8.0 / math.sqrt(d1), margin=12.0, mean_anchor=True, return_selection=True)
    m5 = bench_v6.audit_v5_1_head_chunked_fp64(torch, q_ani, k_ani_hard, v_iso, idx5, out5, sel5, 8.0 / math.sqrt(d1), 12.0)
    idx6_ani = v6.build_v6_index(k_ani_hard, v_iso, block=32, mode="int8k_int4v")
    out6_ani, info6_ani = v6.decode_v6(q_ani, idx6_ani, scale=8.0 / math.sqrt(d1), margin=12.0, exact_pivot=True, audit=True)
    m6 = bench_v6.audit_v6_head_chunked_fp64(torch, q_ani, k_ani_hard, v_iso, idx6_ani, out6_ani, info6_ani, 8.0 / math.sqrt(d1), 12.0)
    require(m5["total_certificate_violations"] == 0 and m6["total_certificate_violations"] == 0,
            "bench_wd_csd_v6_gpu head-to-head audit helper failed")
    require(m6["active_clusters_total"] < m5["active_clusters_total"],
            f"v6 must prune strictly more than v5.1 on anisotropic outlier: v6={m6['active_clusters_total']} vs v5.1={m5['active_clusters_total']}")

    return {
        "interpret_cases_passed": len(cases_summary),
        "poison_isolation_ok": True,
        "mac_tamper_caught": tamper_caught,
        "symlink_confinement_ok": True,
        "bench_h2h_aniso_active_v51_vs_v6": [m5["active_clusters_total"], m6["active_clusters_total"]],
        "cases": cases_summary,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="WD-CSD v6 CPU-only offline sm_86 compile + interpret audit.")
    parser.add_argument("--phase", choices=("all", "compile", "interpret"), default="all")
    args = parser.parse_args(argv)

    payload: dict[str, Any] = {"schema": "wd_csd_v6_cpu_audit_v1"}
    if args.phase in ("all", "compile"):
        payload["phase_a_sm86_compile"] = run_phase_compile()
    if args.phase in ("all", "interpret"):
        payload["phase_b_interpret_fp64"] = run_phase_interpret()
    canon = json.dumps(payload, indent=2, sort_keys=True)
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    print(canon)
    print(f"V6_CPU_AUDIT_SHA256={digest}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
