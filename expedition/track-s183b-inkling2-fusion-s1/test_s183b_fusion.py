#!/usr/bin/env python3
"""Independent CPU unit & adversarial R5 negative-control suite for Track S183b.

Runs under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`
with `CUDA_VISIBLE_DEVICES=""`. Pure-Python tests run even under bare
`/usr/bin/python3 -I`; PyTorch + C99 OpenMP Plotkin tests also execute whenever
`torch` is present in the active interpreter.

Zero bare asserts, zero unseeded RNGs, zero GPU calls, and zero weight files
written inside `expedition/`.
"""
from __future__ import annotations

import ast
import json
import math
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s183b_inkling2_stream_quant as s183b  # noqa: E402


def _check(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TEST_FAIL[{code}]: {msg}")


def _check_close(a: float, b: float, tol: float, label: str) -> None:
    diff = abs(float(a) - float(b))
    if not math.isfinite(diff) or diff > tol:
        raise RuntimeError(f"TEST_FAIL[CLOSE_{label}]: {a!r} vs {b!r} diff={diff} > tol={tol}")


def test_ast_and_hygiene_invariants() -> dict[str, int]:
    """Verify 0 bare assert nodes and 0 home-directory literals across Track S183b source."""
    targets = (
        TRACK_DIR / "s183b_inkling2_stream_quant.py",
        TRACK_DIR / "test_s183b_fusion.py",
    )
    home_str = Path.home().as_posix()
    assert_count = 0
    for p in targets:
        src = p.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                assert_count += 1
        _check(home_str not in src, "HOME_LITERAL", f"forbidden home literal in {p.name}")
    _check(assert_count == 0, "BARE_ASSERT", f"found {assert_count} bare assert nodes")
    return {"checked_files": len(targets), "bare_asserts": assert_count}


def test_selftest_and_3x_isolated_determinism() -> dict[str, object]:
    """Verify pure-Python --selftest is 3x bit-identical across -I / -I -O / -I -W error."""
    r1 = s183b.run_selftest()
    r2 = s183b.run_selftest()
    _check(r1["status"] == "PASS", "SELFTEST_STATUS", f"got {r1['status']!r}")
    b1 = s183b.canonical_json_bytes(r1)
    b2 = s183b.canonical_json_bytes(r2)
    _check(b1 == b2, "SELFTEST_NONDET", "in-process selftest not bit-identical")

    script_path = str(TRACK_DIR / "s183b_inkling2_stream_quant.py")
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    outs: list[bytes] = []
    for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
        proc = subprocess.run(
            [sys.executable, *flags, script_path, "--selftest"],
            env=env,
            capture_output=True,
            check=False,
        )
        _check(proc.returncode == 0, "SUBPROC_RC", f"flags={flags} rc={proc.returncode} err={proc.stderr!r}")
        _check(len(proc.stderr) == 0, "SUBPROC_STDERR", f"flags={flags} stderr={proc.stderr!r}")
        outs.append(proc.stdout)
    _check(outs[0] == outs[1] == outs[2], "3X_ISOLATED_DRIFT", "3x -I outputs differ")
    return {"payload_sha256": r1["payload_sha256"], "modes_identical": 3}


def test_plotkin_rm24_matches_2048_enumeration() -> dict[str, int]:
    """Prove Plotkin (u | u^v) on [8,7,2] x [8,4,4] equals exact 2048-codeword C_[16,11,4]."""
    c16 = s183b.enumerate_c16_11_4_codewords_py()
    c8 = s183b.enumerate_c8_4_4_codewords_py()
    _check(len(c16) == 2048, "C16_CARD", f"expected 2048, got {len(c16)}")
    _check(len(c8) == 16, "C8_CARD", f"expected 16, got {len(c8)}")

    set_c16 = set(c16)
    _check(len(set_c16) == 2048, "C16_DUP", "duplicate codewords in C_[16,11,4]")
    for cw in c16:
        _check(s183b.check_a16_syndrome_py(cw) == 0, "C16_SYN", f"non-zero syndrome on {cw}")
        wt = sum(cw)
        _check(wt == 0 or wt >= 4, "C16_DMIN", f"bad weight {wt} in {cw}")

    plotkin_set: set[tuple[int, ...]] = set()
    for u_int in range(256):
        u_bits = tuple((u_int >> i) & 1 for i in range(8))
        if sum(u_bits) & 1:
            continue
        for v_bits in c8:
            right = tuple(u_bits[i] ^ v_bits[i] for i in range(8))
            plotkin_set.add(u_bits + right)

    _check(plotkin_set == set_c16, "PLOTKIN_EQUALITY", "Plotkin (u|u^v) != C_[16,11,4]")
    return {"c16_codewords": len(set_c16), "c8_codewords": len(c8)}


def test_nvfp4_and_mxfp8_pure_py_dequant() -> dict[str, float]:
    """Verify NVFP4 E2M1 nibble order + FP8 E4M3 and MXFP8 ue8m0 power-of-two scaling."""
    _check_close(s183b.fp8_e4m3_byte_to_float(0x00), 0.0, 0.0, "E4M3_ZERO")
    _check(math.isnan(s183b.fp8_e4m3_byte_to_float(0x7F)), "E4M3_NAN", "0x7F must be NaN")
    _check_close(s183b.fp8_e4m3_byte_to_float(0x38), 1.0, 1e-12, "E4M3_ONE")
    _check_close(s183b.fp8_e4m3_byte_to_float(0xBF), -1.875, 1e-12, "E4M3_NEG1875")

    # Packed bytes: low nibble = E2M1[1] (0.5), high nibble = E2M1[6] (4.0) -> byte 0x61
    packed = [0x61, 0x9F, 0x07, 0x80, 0x12, 0x34, 0x56, 0x70]
    got_nv = s183b.dequant_nvfp4_block16_py(packed, scale_e4m3_byte=0x40, amax=12.0, outer_denom=3.0)
    # scale 0x40 -> exp=8, man=0 -> 2^(8-7)*1.0 = 2.0; outer_factor = 12/3 = 4.0; total = 8.0
    _check(len(got_nv) == 16, "NVFP4_LEN", f"len={len(got_nv)}")
    _check_close(got_nv[0], 0.5 * 8.0, 1e-12, "NV_NIB0")
    _check_close(got_nv[1], 4.0 * 8.0, 1e-12, "NV_NIB1")
    _check_close(got_nv[2], -6.0 * 8.0, 1e-12, "NV_NIB2")
    _check_close(got_nv[3], -0.5 * 8.0, 1e-12, "NV_NIB3")

    # MXFP8 block 32 with ue8m0 = 129 -> scale = 4.0
    w_bytes = [0x38 if (i % 2 == 0) else 0xC0 for i in range(32)]
    got_mx = s183b.dequant_mxfp8_block32_py(w_bytes, ue8m0_byte=129)
    _check(len(got_mx) == 32, "MXFP8_LEN", f"len={len(got_mx)}")
    _check_close(got_mx[0], 4.0, 1e-12, "MX_EVEN")
    _check_close(got_mx[1], -8.0, 1e-12, "MX_ODD")
    return {"nv0": got_nv[0], "mx1": got_mx[1]}


def test_hoisted_woodbury_ft_piwl_and_plastic_qmc() -> dict[str, float]:
    """Verify exact Cayley norm preservation via hoisted 8x8 Woodbury, FT_PIWL, and phi_d."""
    rng = random.Random(20261127)
    dim = 32
    a_cols = [[rng.gauss(0.0, 0.25) for _ in range(dim)] for _ in range(4)]
    b_cols = [[rng.gauss(0.0, 0.25) for _ in range(dim)] for _ in range(4)]
    x_vec = [rng.gauss(0.0, 1.0) for _ in range(dim)]
    alpha = 0.75

    m_inv = s183b.hoisted_woodbury_precompute_inv_py(a_cols, b_cols, alpha)
    y_vec = s183b.hoisted_woodbury_apply_py(x_vec, a_cols, b_cols, m_inv, alpha)
    norm_x2 = sum(v * v for v in x_vec)
    norm_y2 = sum(v * v for v in y_vec)
    _check_close(norm_y2, norm_x2, 1e-10, "WOODBURY_ORTHO_NORM")

    # Check exact Cayley linear equation: (I - 0.5*alpha*S) y == (I + 0.5*alpha*S) x
    max_eq_err = 0.0
    for i in range(dim):
        sx_i = 0.0
        sy_i = 0.0
        for r in range(4):
            dot_ax = sum(a_cols[r][j] * x_vec[j] for j in range(dim))
            dot_bx = sum(b_cols[r][j] * x_vec[j] for j in range(dim))
            dot_ay = sum(a_cols[r][j] * y_vec[j] for j in range(dim))
            dot_by = sum(b_cols[r][j] * y_vec[j] for j in range(dim))
            sx_i += b_cols[r][i] * dot_ax - a_cols[r][i] * dot_bx
            sy_i += b_cols[r][i] * dot_ay - a_cols[r][i] * dot_by
        lhs = y_vec[i] - 0.5 * alpha * sy_i
        rhs = x_vec[i] + 0.5 * alpha * sx_i
        max_eq_err = max(max_eq_err, abs(lhs - rhs))
    _check(max_eq_err < 1e-10, "CAYLEY_EQ", f"max_eq_err={max_eq_err}")

    # FT_PIWL conditional anti-windup: freeze at hi saturation, unwind cleanly on negative err
    lim = 65536
    sat_same = s183b.ft_piwl_anti_windup_step_py(lim, 1024, -lim, lim)
    _check(sat_same == lim, "PIWL_SAT_FREEZE", f"got {sat_same} != {lim}")
    sat_rev = s183b.ft_piwl_anti_windup_step_py(lim, -1024, -lim, lim)
    _check(sat_rev == lim - 1024, "PIWL_UNWIND", f"got {sat_rev} != {lim - 1024}")
    lo_same = s183b.ft_piwl_anti_windup_step_py(-lim, -500, -lim, lim)
    _check(lo_same == -lim, "PIWL_LO_FREEZE", f"got {lo_same}")

    # Plastic ratio phi_4^5 = phi_4 + 1 and antipodal pairs
    phi4 = s183b.plastic_ratio_float(4)
    _check_close(phi4 ** 5 - phi4 - 1.0, 0.0, 1e-12, "PLASTIC_PHI4_POLY")
    pairs = s183b.plastic_phid_qmc_pairs_py(16, 4, seed=77)
    _check(len(pairs) == 4, "QMC_LEN", f"len={len(pairs)}")
    for k, vec in enumerate(pairs):
        _check_close(math.sqrt(sum(a * a for a in vec)), math.sqrt(16.0), 1e-11, f"QMC_NORM_{k}")
    _check(pairs[0] != pairs[1], "QMC_DISTINCT", "QMC directions collapsed")

    return {"max_cayley_err": max_eq_err, "phi4": phi4}


def test_h1_budget_and_prereg() -> dict[str, object]:
    """Validate locked H1 budget pure-Q numbers and PREREG_W22_INKLING2_FUSION.json."""
    b = s183b.compute_h1_fusion_budget_exact()
    _check(b["h1_wire_text_bytes"] == 10798917024, "H1_BYTES", f"got {b['h1_wire_text_bytes']}")
    _check(b["gpu_shared_h1_bytes"] == 699650976, "H1_GPU_SHARED", f"got {b['gpu_shared_h1_bytes']}")
    _check(b["hot_experts_4k_ctx"] == 1910, "H1_HOT_EXP", f"got {b['hot_experts_4k_ctx']}")
    _check(b["hoisted_prefix_logical_skip_q"] == "1/8", "HOIST_LOG", "bad skip fraction")
    _check(b["hoisted_prefix_expert_skip_q"] == "1/4", "HOIST_EXP", "bad expert fraction")
    _check(b["hot_frac_es_hoisted_q"] == "955/1152", "HOIST_HOT_Q", f"got {b['hot_frac_es_hoisted_q']}")
    _check(b["woodbury_hoisted_inverse_bytes"] == 256, "WOODBURY_BYTES", "bad size")

    prereg_res = s183b.check_json_artifact(TRACK_DIR / "PREREG_W22_INKLING2_FUSION.json")
    _check(prereg_res["status"] == "PASS", "PREREG_FAIL", f"got {prereg_res}")
    return {"h1_wire_text_bytes": b["h1_wire_text_bytes"], "prereg_id": prereg_res["prereg_id"]}


def _expect_s183b_error(expected_code: str, fn: object) -> None:
    try:
        fn()  # type: ignore[operator]
    except s183b.S183bError as exc:
        _check(exc.code == expected_code, "NEG_CTRL_CODE", f"expected {expected_code}, got {exc.code}: {exc}")
        return
    raise RuntimeError(f"TEST_FAIL[NEG_CTRL_NOT_RAISED]: expected {expected_code}")


def test_r5_negative_controls() -> dict[str, int]:
    """R5 fail-closed negative controls: GPU leakage, symlinks, BOM/CRLF/dup-key JSON, bad limits."""
    checked = 0

    # 1. GPU must fail if CUDA_VISIBLE_DEVICES is non-empty
    old_cuda = os.environ.get("CUDA_VISIBLE_DEVICES")
    try:
        os.environ["CUDA_VISIBLE_DEVICES"] = "0"
        _expect_s183b_error("CUDA_MUST_BE_DISABLED", s183b._enforce_cpu_only)
        checked += 1
    finally:
        if old_cuda is None:
            os.environ.pop("CUDA_VISIBLE_DEVICES", None)
        else:
            os.environ["CUDA_VISIBLE_DEVICES"] = old_cuda

    # 2. PIWL limits, bad dim, bad rank
    _expect_s183b_error("BAD_PIWL_LIMITS", lambda: s183b.ft_piwl_anti_windup_step_py(0, 1, 10, 5))
    checked += 1
    _expect_s183b_error("BAD_QMC_ARGS", lambda: s183b.plastic_phid_qmc_pairs_py(0, 2, 1))
    checked += 1
    _expect_s183b_error("BAD_WOODBURY_RANK", lambda: s183b.hoisted_woodbury_precompute_inv_py([[1.0, 0.0, 0.0, 0.0]], [[1.0, 0.0, 0.0, 0.0]], 1.0))
    checked += 1

    # 3. Strict JSON & symlink checks
    _expect_s183b_error("BOM_FORBIDDEN", lambda: s183b.parse_json_bytes_strict(b"\xef\xbb\xbf{}", "bom.json"))
    _expect_s183b_error("CRLF_FORBIDDEN", lambda: s183b.parse_json_bytes_strict(b"{\r\n}", "crlf.json"))
    _expect_s183b_error("JSON_DUP_KEY", lambda: s183b.parse_json_bytes_strict(b'{"a":1,"a":2}', "dup.json"))
    _expect_s183b_error("JSON_NONFINITE", lambda: s183b.parse_json_bytes_strict(b'{"a":NaN}', "nan.json"))
    checked += 4

    with tempfile.TemporaryDirectory(prefix="s183b_neg_") as td:
        td_p = Path(td)
        _expect_s183b_error("MISSING_FILE", lambda: s183b.check_json_artifact(td_p / "missing.json"))
        real_f = td_p / "real.json"
        real_f.write_bytes(b"{}\n")
        sym_f = td_p / "sym.json"
        sym_f.symlink_to(real_f)
        _expect_s183b_error("SYMLINK_FORBIDDEN", lambda: s183b.check_json_artifact(sym_f))
        _expect_s183b_error("UNKNOWN_SCHEMA", lambda: s183b.check_json_artifact(real_f))
        checked += 3

    return {"negative_controls_passed": checked}


def _brute_force_a16_closest(u: object, c16_tensor: object) -> object:
    """Reference brute-force 2048-codeword ML decoder on [N, 16] for Plotkin validation."""
    import torch  # noqa: PLC0415

    e_val = 2.0 * torch.round(u * 0.5)
    o_val = 2.0 * torch.floor(u * 0.5) + 1.0
    de2 = (u - e_val) ** 2
    do2 = (u - o_val) ** 2
    c_f = c16_tensor.to(torch.float32)  # [2048, 16]
    # Cost(cw) = sum_i de2_i + cw_i * (do2_i - de2_i)
    diff = do2 - de2
    costs = diff @ c_f.T + de2.sum(dim=1, keepdim=True)
    best_idx = torch.argmin(costs, dim=1)
    chosen = c16_tensor[best_idx]
    return torch.where(chosen, o_val.to(torch.int32), e_val.to(torch.int32))


def test_torch_and_c99_suites() -> dict[str, object]:
    """Run PyTorch + temp C99 OpenMP Plotkin, packing CSR roundtrip, and dequant parity tests."""
    if not s183b._HAS_TORCH:
        return {"torch_suite": "skipped_stdlib_interpreter"}

    import torch  # noqa: PLC0415

    gen = torch.Generator().manual_seed(20261127)
    h4 = s183b._sylvester_h4_torch()
    v8_b = s183b._v8_plotkin_bool()
    v8_f = v8_b.to(torch.float32)

    # 1. Exact ML parity: a16_closest_plotkin_torch vs brute-force 2048 codewords
    c16_b = torch.tensor(s183b.enumerate_c16_11_4_codewords_py(), dtype=torch.bool)
    u_rand = torch.randn((512, 16), generator=gen, dtype=torch.float32) * 2.5
    y_bf = _brute_force_a16_closest(u_rand, c16_b)
    y_pl, syn_pl = s183b.a16_closest_plotkin_torch(u_rand, v8_b, v8_f)
    _check(syn_pl == 0, "TORCH_PLOTKIN_SYN", f"syn_pl={syn_pl}")
    max_ml_diff = int((y_bf - y_pl).abs().max().item())
    _check(max_ml_diff == 0, "TORCH_PLOTKIN_VS_BF", f"max_ml_diff={max_ml_diff}")

    # 2. FastCPlotkinContext vs PyTorch Plotkin parity + zero syndromes + zero OOB
    w_test = torch.randn((64, 256), generator=gen, dtype=torch.float32) * 0.45
    c_vs_pt_diffs: dict[str, dict[str, int]] = {}
    if shutil.which("gcc") is not None:
        with s183b.FastCPlotkinContext() as c_ctx:
            for bpw_tag, bnd, k_bits in (("3.0", s183b.A16_BOUND_30, 3), ("4.5", s183b.A16_BOUND_45, 4)):
                pt_res = s183b.quantize_a16_blockh4_torch(w_test, bnd, v8_b, v8_f, h4)
                c_res = c_ctx.quantize(w_test, bnd, use_h4=True)
                _check(pt_res["syn_errs"] == 0 and pt_res["oob_groups"] == 0, f"PT_A16_{bpw_tag}", f"{pt_res}")
                _check(c_res["syn_errs"] == 0 and c_res["oob_groups"] == 0, f"C_A16_{bpw_tag}", f"{c_res}")
                y_diff = int((pt_res["y_int"] - c_res["y_int"]).abs().max().item())
                sc_diff = int((pt_res["scales_fp16_bits"] - c_res["scales_fp16_bits"]).abs().max().item())
                c_vs_pt_diffs[bpw_tag] = {"y_int_max_diff": y_diff, "scale_bits_max_diff": sc_diff}
                _check(sc_diff <= 1 and y_diff <= 2, f"C_VS_PT_DRIFT_{bpw_tag}", f"y_diff={y_diff} sc_diff={sc_diff}")

                # Pack -> unpack exact 0.0 roundtrip (using C result + PyTorch result)
                bufs, pmeta = s183b.pack_a16_siliquant_buffers(c_res["y_int"], c_res["scales_fp16_bits"])
                _check(int(pmeta["k_bits"]) in (2, 3, 4), "K_BITS_MISMATCH", f"got {pmeta['k_bits']}")
                wq_rt = s183b.dequantize_packed_a16_h4(bufs, 64, 256, int(pmeta["k_bits"]), h4)
                sc_f32 = c_res["scales_fp16_bits"].view(torch.float16).to(torch.float32).reshape(-1, 1)
                wq_ref = (c_res["y_int"].to(torch.float32).reshape(-1, 128) * sc_f32).reshape(64, 256)
                wq_ref = (wq_ref.reshape(64, -1, 4) @ h4).reshape(64, 256)
                rt_diff = float((wq_rt - wq_ref).abs().max().item())
                _check(rt_diff < 1e-6, f"PACK_RT_{bpw_tag}", f"rt_diff={rt_diff}")

    # 3. Forced CSR overflow pack -> unpack roundtrip (exceeds even 4-bit [-8,7] quotients)
    y_ov = torch.zeros((4, 128), dtype=torch.int32)
    y_ov[0, :16] = 2 * torch.tensor([9, -9, 0, 1, 2, -10, 12, -12, 0, 0, 0, 0, 0, 0, 0, 0], dtype=torch.int32)
    _check(s183b.check_a16_syndrome_torch(y_ov) == 0, "OV_PREP_SYN", "forced overflow pattern not valid A16")
    sc_ones = torch.ones((4, 1), dtype=torch.float16).view(torch.int16)
    bufs_ov, meta_ov = s183b.pack_a16_siliquant_buffers(y_ov, sc_ones)
    _check(int(meta_ov["n_overflow"]) >= 5, "OV_CSR_MISSING", f"meta_ov={meta_ov}")
    wq_ov = s183b.dequantize_packed_a16_h4(bufs_ov, 4, 128, int(meta_ov["k_bits"]), None)
    ov_diff = float((wq_ov - y_ov.to(torch.float32)).abs().max().item())
    _check(ov_diff == 0.0, "OV_CSR_RT", f"ov_diff={ov_diff}")

    # 4. Vector PyTorch vs pure-Python NVFP4 + MXFP8 parity (and deinterleave dim1)
    rng_py = random.Random(9911)
    nv_bytes = torch.tensor(
        [[[rng_py.randrange(256) for _ in range(16)] for _ in range(4)]],
        dtype=torch.uint8,
    )
    nv_sc = torch.tensor(
        [[[0x38, 0x40], [0x39, 0x3A], [0x3B, 0x3C], [0x3D, 0x3E]]],
        dtype=torch.uint8,
    ).view(torch.float8_e4m3fn)
    nv_amax = torch.tensor([12.0], dtype=torch.float32)
    nv_denom = torch.tensor([3.0], dtype=torch.float32)
    nv_vec = s183b.dequant_nvfp4_experts_torch(nv_bytes, nv_sc, nv_amax, nv_denom, deinterleave_dim1=False)[0]
    nv_vec_deint = s183b.dequant_nvfp4_experts_torch(nv_bytes, nv_sc, nv_amax, nv_denom, deinterleave_dim1=True)[0]
    _check(float((nv_vec[0::2] - nv_vec_deint[:2]).abs().max().item()) == 0.0, "NV_DEINT_G", "gate mismatch")
    _check(float((nv_vec[1::2] - nv_vec_deint[2:]).abs().max().item()) == 0.0, "NV_DEINT_U", "up mismatch")
    nv_sc_u8 = nv_sc.view(torch.uint8)
    for row_i in range(4):
        for blk_i in range(2):
            expected_16 = s183b.dequant_nvfp4_block16_py(
                [int(nv_bytes[0, row_i, blk_i * 8 + j].item()) for j in range(8)],
                int(nv_sc_u8[0, row_i, blk_i].item()),
                12.0,
                3.0,
            )
            got_16 = [float(x) for x in nv_vec[row_i, blk_i * 16 : (blk_i + 1) * 16].tolist()]
            max_nv = max(abs(a - b) for a, b in zip(expected_16, got_16))
            _check(max_nv < 1e-6, "NV_VEC_VS_PY", f"row={row_i} blk={blk_i} max_nv={max_nv}")

    mx_u8 = torch.tensor(
        [[[0x38 if ((i + r) % 2 == 0) else 0xBC for i in range(64)] for r in range(2)]],
        dtype=torch.uint8,
    )
    mx_e4m3 = mx_u8.view(torch.float8_e4m3fn)
    mx_sc = torch.tensor([[[126, 129], [127, 130]]], dtype=torch.uint8)
    mx_vec = s183b.dequant_mxfp8_experts_torch(mx_e4m3, mx_sc, deinterleave_dim1=False)[0]
    for row_i in range(2):
        for blk_i in range(2):
            exp_32 = s183b.dequant_mxfp8_block32_py(
                [int(mx_u8[0, row_i, blk_i * 32 + j].item()) for j in range(32)],
                int(mx_sc[0, row_i, blk_i].item()),
            )
            got_32 = [float(x) for x in mx_vec[row_i, blk_i * 32 : (blk_i + 1) * 32].tolist()]
            max_mx = max(abs(a - b) for a, b in zip(exp_32, got_32))
            _check(max_mx < 1e-6, "MX_VEC_VS_PY", f"row={row_i} blk={blk_i} max_mx={max_mx}")

    # 5. Torch negative controls (R5)
    _expect_s183b_error("BAD_MAX_LAYERS", lambda: s183b.run_stream_convert(max_layers=0))
    _expect_s183b_error("BAD_EXIT_BPW", lambda: s183b.run_stream_convert(exit_l20_bpw=2.0))
    _expect_s183b_error("BAD_SHAPE", lambda: s183b.quantize_a16_blockh4_torch(torch.zeros((8, 64)), 651.0, v8_b, v8_f, h4))

    return {
        "torch_suite": "PASS",
        "max_ml_diff_vs_2048_bf": max_ml_diff,
        "c99_vs_pt": c_vs_pt_diffs,
        "csr_overflow_rt_diff": ov_diff,
    }


def main() -> int:
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    results = {
        "hygiene": test_ast_and_hygiene_invariants(),
        "selftest_3x": test_selftest_and_3x_isolated_determinism(),
        "plotkin_rm24": test_plotkin_rm24_matches_2048_enumeration(),
        "dequant_py": test_nvfp4_and_mxfp8_pure_py_dequant(),
        "woodbury_piwl_qmc": test_hoisted_woodbury_ft_piwl_and_plastic_qmc(),
        "h1_budget_prereg": test_h1_budget_and_prereg(),
        "r5_negative_controls": test_r5_negative_controls(),
        "torch_and_c99": test_torch_and_c99_suites(),
        "status": "PASS",
    }
    sys.stdout.write(json.dumps(results, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
