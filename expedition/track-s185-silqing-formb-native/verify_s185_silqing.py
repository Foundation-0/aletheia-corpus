#!/usr/bin/env python3
"""Track S185 / EXP-Q83 (Silqing) Form B End-to-End Bare-Metal Verification Runner."""

from __future__ import annotations

import argparse
import ctypes
from fractions import Fraction
import gc
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any


HOME_DIR = Path.home()
TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_SILQING_FORMB.json"
ARCH_PATH = TRACK_DIR / "ARCHITECTURE_SILQING_FORMB.md"
FORM_A_DIR = HOME_DIR / "hf-releases" / "staging-siliinkling-2-mini-forma"
RAW_UPSTREAM_SNAP = (
    HOME_DIR
    / ".cache"
    / "huggingface"
    / "hub"
    / "models--thinkingmachines--Inkling-2-Mini"
    / "snapshots"
    / "c9d028302cd0f035fdf8e7e91f089a4ce94d2195"
)
STAGING_SILQING_DIR = HOME_DIR / "hf-releases" / "staging-silqing-1.0"
LIVE_TMP_DIR = Path("/tmp/s185_live")
PARTIAL_METRICS_PATH = TRACK_DIR / "partial_metrics.json"
VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

EXPECTED_PREREG_SHA256 = "cb758f1fbc101a2bad113779f05708a76eb04221d07a0f4bfb9aab8ed55ee90d"
EXPECTED_ARCH_SHA256 = "06ef6c90857d987e684e195e0730b7e52f505cb4275ce0860d01818c3eacb50a"
S183C_BASELINE_NLL = {"countdown": 1.490299, "gsm8k": 1.283221, "wikitext2": 2.886044}
ENERGY_DISCLAIMER = (
    "Laptop hardware thermal/power telemetry on uncontrolled mobile/laptop machine "
    "(AC/battery state, thermal paste, ambient temperature, fan curve, background OS daemons, "
    "and boost headroom are NOT laboratory-controlled; compare throughput & energy against "
    "Form A baseline SiliInkling-2-Mini on this exact same RTX 3080 laptop under identical conditions)."
)

HIDDEN_SIZE = 2304
NUM_LAYERS = 24
LOOP_START = 6
LOOP_END = 18
N_EXPERTS = 128
TOP_K_EXPERTS = 8
MOE_INTER = 1152
Q_DIM = 3072
KV_DIM = 1024
REL_DIM = 384
UNPADDED_VOCAB = 200058
PADDED_VOCAB = 201024
EOS_TOKEN_ID = 200006
EXPERT_3125_BYTES = 3110400
EXPERT_45_BYTES = 4478976
VRAM_CAP_BYTES = int(6.2 * (1024**3))
WIRE_CAP_BYTES = int(11.25 * (1024**3))  # 12,079,595,520 B (covers 11.1795 GiB SoA + P1b/meta = 12,067,738,528 B = 11.2390 GiB)


def _require(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"[{code}] {msg}")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    tmp.write_text(text.replace("\r\n", "\n"), encoding="utf-8")
    os.replace(tmp, path)


def _write_json_strict(path: Path, obj: Any) -> None:
    payload = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    _atomic_write_text(path, payload)


def _sanitize_home_str(path_val: Path | str) -> str:
    s = str(path_val)
    h = str(HOME_DIR)
    if s.startswith(h):
        return "$HOME" + s[len(h) :]
    return s


def _load_prereg() -> dict[str, Any]:
    _require(PREREG_PATH.is_file(), "MISSING_PREREG", "PREREG_W22_SILQING_FORMB.json missing")
    _require(ARCH_PATH.is_file(), "MISSING_ARCH", "ARCHITECTURE_SILQING_FORMB.md missing")
    p_sha = _sha256_file(PREREG_PATH)
    a_sha = _sha256_file(ARCH_PATH)
    _require(p_sha == EXPECTED_PREREG_SHA256, "PREREG_SHA_DRIFT", f"PREREG sha mismatch: {p_sha}")
    _require(a_sha == EXPECTED_ARCH_SHA256, "ARCH_SHA_DRIFT", f"ARCH sha mismatch: {a_sha}")
    return json.loads(PREREG_PATH.read_text(encoding="utf-8"))


def _eval_expr_trees(nums: tuple[int, ...], rng: random.Random) -> tuple[int, str] | None:
    ops = ("+", "-", "*", "/")
    cands: list[tuple[int, str]] = []
    for perm in itertools.permutations(nums):
        a, b, c, d = [Fraction(x) for x in perm]
        sa, sb, sc, sd = [str(x) for x in perm]
        for o1, o2, o3 in itertools.product(ops, repeat=3):
            def _ap(x: Fraction, op: str, y: Fraction) -> Fraction | None:
                if op == "+":
                    return x + y
                if op == "-":
                    return x - y
                if op == "*":
                    return x * y
                return None if y == 0 else (x / y)

            r1 = _ap(a, o1, b)
            if r1 is not None:
                r2 = _ap(r1, o2, c)
                if r2 is not None:
                    r3 = _ap(r2, o3, d)
                    if r3 is not None and r3.denominator == 1 and 50 <= int(r3) <= 999:
                        cands.append((int(r3), f"(({sa} {o1} {sb}) {o2} {sc}) {o3} {sd}"))
            r12 = _ap(a, o1, b)
            r34 = _ap(c, o3, d)
            if r12 is not None and r34 is not None:
                r_all = _ap(r12, o2, r34)
                if r_all is not None and r_all.denominator == 1 and 50 <= int(r_all) <= 999:
                    cands.append((int(r_all), f"({sa} {o1} {sb}) {o2} ({sc} {o3} {sd})"))
    if not cands:
        return None
    return cands[rng.randrange(len(cands))]


def _verify_countdown_expr(text: str, nums: tuple[int, ...], target: int) -> bool:
    m = re.match(r"^\s*([0-9+\-*/()\s]+)=\s*(-?\d+)\s*$", text)
    if not m or int(m.group(2)) != target:
        return False
    used = tuple(sorted(int(x) for x in re.findall(r"\d+", m.group(1))))
    if used != tuple(sorted(nums)):
        return False
    tokens = re.findall(r"\d+|[+\-*/()]", m.group(1))
    pos = [0]

    def parse_expr() -> Fraction:
        val = parse_term()
        while pos[0] < len(tokens) and tokens[pos[0]] in ("+", "-"):
            op = tokens[pos[0]]
            pos[0] += 1
            rhs = parse_term()
            val = (val + rhs) if op == "+" else (val - rhs)
        return val

    def parse_term() -> Fraction:
        val = parse_atom()
        while pos[0] < len(tokens) and tokens[pos[0]] in ("*", "/"):
            op = tokens[pos[0]]
            pos[0] += 1
            rhs = parse_atom()
            if op == "/" and rhs == 0:
                raise ZeroDivisionError("div0")
            val = (val * rhs) if op == "*" else (val / rhs)
        return val

    def parse_atom() -> Fraction:
        if pos[0] >= len(tokens):
            raise ValueError("eof")
        tok = tokens[pos[0]]
        pos[0] += 1
        if tok == "(":
            v = parse_expr()
            if pos[0] >= len(tokens) or tokens[pos[0]] != ")":
                raise ValueError("paren")
            pos[0] += 1
            return v
        return Fraction(int(tok))

    try:
        res = parse_expr()
        return pos[0] == len(tokens) and res == Fraction(target)
    except Exception:
        return False


def _build_disjoint_countdown_splits(n_per_split: int = 12) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    splits: list[list[dict[str, Any]]] = [[], []]
    used_global: set[tuple[int, ...]] = set()
    for s_idx, base_seed in enumerate((183091, 183092)):
        rng = random.Random(base_seed)
        while len(splits[s_idx]) < n_per_split:
            nums = (rng.randint(2, 13), rng.randint(2, 19), rng.randint(5, 25), rng.randint(10, 75))
            key = tuple(sorted(nums))
            if key in used_global:
                continue
            sol = _eval_expr_trees(nums, rng)
            if sol is None:
                continue
            target, expr = sol
            if not _verify_countdown_expr(f"{expr} = {target}", nums, target):
                continue
            used_global.add(key)
            prompt = f"Using numbers {list(nums)} at most once with + - * /, reach {target}. Expression:"
            completion = f" {expr} = {target}"
            splits[s_idx].append(
                {"nums": list(nums), "target": int(target), "expr": expr, "prompt": prompt, "completion": completion, "full_text": prompt + completion}
            )
    return splits[0], splits[1]


def _gsm8k_gold_fraction(answer_text: str) -> Fraction | None:
    m = re.search(r"####\s*([-+]?[0-9][0-9,]*(?:\.[0-9]+)?(?:/[0-9]+)?)", str(answer_text))
    if m is None:
        return None
    try:
        return Fraction(m.group(1).replace(",", ""))
    except Exception:
        return None


def _load_and_verify_datasets(prereg: dict[str, Any], max_wt2: int = 8, max_gsm: int = 8) -> dict[str, Any]:
    import pyarrow.parquet as pq

    hub_dir = Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))) / "hub"
    wt2_val_p = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/validation-*.parquet"))
    wt2_tst_p = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/test-*.parquet"))
    gsm_trn_p = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/train-*.parquet"))
    gsm_tst_p = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/test-*.parquet"))
    _require(bool(wt2_val_p and wt2_tst_p and gsm_trn_p and gsm_tst_p), "DATASETS_MISSING", "Cached WT2/GSM8K parquets missing")

    anchors = prereg["dataset_anchors"]
    _require(_sha256_file(wt2_val_p[0]) == anchors["wikitext2_raw_validation_parquet_sha256"], "WT2_VAL_SHA", "wt2 val sha mismatch")
    _require(_sha256_file(wt2_tst_p[0]) == anchors["wikitext2_raw_test_parquet_sha256"], "WT2_TEST_SHA", "wt2 test sha mismatch")
    _require(_sha256_file(gsm_trn_p[0]) == anchors["gsm8k_main_train_parquet_sha256"], "GSM_TRN_SHA", "gsm train sha mismatch")
    _require(_sha256_file(gsm_tst_p[0]) == anchors["gsm8k_main_test_parquet_sha256"], "GSM_TST_SHA", "gsm test sha mismatch")

    wt2_val = [t.strip() for t in pq.read_table(wt2_val_p[0])["text"].to_pylist() if isinstance(t, str) and len(t.strip()) >= 80][:max_wt2]
    wt2_test = [t.strip() for t in pq.read_table(wt2_tst_p[0])["text"].to_pylist() if isinstance(t, str) and len(t.strip()) >= 80][:max_wt2]

    def _parse_gsm(tab: Any, lim: int) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for q, a in zip(tab["question"].to_pylist(), tab["answer"].to_pylist()):
            gf = _gsm8k_gold_fraction(a)
            if gf is None:
                continue
            prompt = f"Question: {str(q).strip()}\nAnswer:"
            comp = f" {str(a).strip()}"
            out.append({"prompt": prompt, "completion": comp, "full_text": prompt + comp, "gold_frac": str(gf)})
            if len(out) >= lim:
                break
        return out

    gsm_cal = _parse_gsm(pq.read_table(gsm_trn_p[0]), max_gsm)
    gsm_hold = _parse_gsm(pq.read_table(gsm_tst_p[0]), max_gsm)
    cd_cal, cd_hold = _build_disjoint_countdown_splits(12)
    cal_keys = {tuple(sorted(x["nums"])) for x in cd_cal}
    hold_keys = {tuple(sorted(x["nums"])) for x in cd_hold}
    _require(not (cal_keys & hold_keys), "CD_LEAK", "Countdown cal/hold overlap")
    return {"wt2_val": wt2_val, "wt2_test": wt2_test, "gsm_cal": gsm_cal, "gsm_hold": gsm_hold, "cd_cal": cd_cal, "cd_hold": cd_hold}


def _check_personal_paths_and_hygiene() -> dict[str, Any]:
    banned = str(HOME_DIR) if str(HOME_DIR) != "$HOME" else ""
    scanned: list[str] = []
    for p in sorted(TRACK_DIR.iterdir()):
        if not p.is_file() or p.suffix not in (".py", ".c", ".cpp", ".cu", ".cuh", ".hpp", ".h", ".md", ".json"):
            if p.is_file() and p.name != "Makefile":
                continue
        if p.name in ("STAGE1_VERDICT.json", "STAGE1_REPORT.md", "partial_metrics.json"):
            continue
        raw = p.read_bytes()
        _require(b"\r" not in raw, "CRLF_FOUND", f"CRLF in {p.name}")
        txt = raw.decode("utf-8")
        if banned:
            _require(banned not in txt, "HOME_LEAK", f"Hardcoded home path in {p.name}")
        scanned.append(p.name)
    elf_cnt = 0
    wt_cnt = 0
    for p in TRACK_DIR.rglob("*"):
        if not p.is_file():
            continue
        if p.suffix in (".slqi", ".safetensors", ".bin", ".pt", ".pth", ".so", ".o"):
            wt_cnt += 1
        with p.open("rb") as f:
            if f.read(4) == b"\x7fELF":
                elf_cnt += 1
    _require(elf_cnt == 0 and wt_cnt == 0, "ARTIFACT_LEAK", f"ELF={elf_cnt} WEIGHTS={wt_cnt} inside track dir")
    return {"scanned_files": scanned, "elf_in_track": elf_cnt, "weights_in_track": wt_cnt}


def _compile_live_artifacts() -> tuple[Path, Path, dict[str, Any]]:
    LIVE_TMP_DIR.mkdir(parents=True, exist_ok=True)
    avx_obj = LIVE_TMP_DIR / "silqing_avx512.o"
    kern_obj = LIVE_TMP_DIR / "silqing_kernels_sm86.o"
    bench_obj = LIVE_TMP_DIR / "silqing_bench_sm86.o"
    bench_bin = LIVE_TMP_DIR / "silqing_bench_sm86"
    eng_so = LIVE_TMP_DIR / "libsilqing_engine.so"

    cflags = ["-O3", "-march=native", "-mavx512f", "-mavx512bw", "-mavx512dq", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pthread", "-fPIC", "-DSILQING_AVX512_LIB"]
    nv_flags = ["-arch=sm_86", "-O3", "-std=c++20", "--ptxas-options=-v", "--Werror", "all-warnings", "-Xcompiler", "-Wall,-Wextra,-Werror"]

    def _run(cmd: list[str]) -> subprocess.CompletedProcess[str]:
        env = dict(os.environ)
        env["CUDA_VISIBLE_DEVICES"] = ""
        return subprocess.run(cmd, cwd=str(TRACK_DIR), env=env, text=True, capture_output=True, check=False)

    r1 = _run(["gcc", *cflags, "-c", "silqing_avx512.c", "-o", str(avx_obj)])
    _require(r1.returncode == 0 and r1.stderr == "", "GCC_COMPILE", r1.stderr)
    r2 = _run(["nvcc", *nv_flags, "-c", "silqing_kernels_sm86.cu", "-o", str(kern_obj)])
    _require(r2.returncode == 0, "NVCC_KERNELS", r2.stderr)
    r3 = _run(["nvcc", *nv_flags, "-c", "silqing_bench_sm86.cu", "-o", str(bench_obj)])
    _require(r3.returncode == 0, "NVCC_BENCH", r3.stderr)
    r4 = _run(["nvcc", "-arch=sm_86", "-O3", "-std=c++20", "-Xcompiler", "-Wall,-Wextra,-Werror,-pthread", str(bench_obj), str(avx_obj), "-lm", "-ldl", "-lpthread", "-o", str(bench_bin)])
    _require(r4.returncode == 0, "NVCC_LINK_BIN", r4.stderr)
    r5 = _run(["nvcc", "-arch=sm_86", "-O3", "-std=c++20", "-Xcompiler", "-fPIC,-Wall,-Wextra,-Werror,-pthread", "-shared", "-DSILQING_SHARED_LIB", "silqing_bench_sm86.cu", str(avx_obj), "-lm", "-ldl", "-lpthread", "-o", str(eng_so)])
    _require(r5.returncode == 0, "NVCC_LINK_SO", r5.stderr)

    ptx_re = re.compile(r"Function properties for ([^\n]+)\n\s+(\d+) bytes stack frame, (\d+) bytes spill stores, (\d+) bytes spill loads\nptxas info\s+: Used (\d+) registers")
    k_entries = ptx_re.findall(r2.stderr)
    b_entries = ptx_re.findall(r3.stderr)
    _require(len(k_entries) == 32, "PTX_COUNT", f"expected 32 kernel entries, got {len(k_entries)}")
    all_entries = k_entries + b_entries
    max_regs = max(int(e[4]) for e in all_entries)
    max_stk = max(int(e[1]) for e in all_entries)
    max_ss = max(int(e[2]) for e in all_entries)
    max_sl = max(int(e[3]) for e in all_entries)
    _require(max_regs <= 48 and max_stk == 0 and max_ss == 0 and max_sl == 0, "PTX_REGS_SPILL", f"regs={max_regs} stk={max_stk} ss={max_ss} sl={max_sl}")

    s_k = _run(["cuobjdump", "--dump-sass", str(kern_obj)])
    s_b = _run(["cuobjdump", "--dump-sass", str(bench_obj)])
    _require(s_k.returncode == 0 and s_b.returncode == 0, "CUOBJDUMP", "cuobjdump failed")
    ldl = len(re.findall(r"\bLDL\b", s_k.stdout)) + len(re.findall(r"\bLDL\b", s_b.stdout))
    stl = len(re.findall(r"\bSTL\b", s_k.stdout)) + len(re.findall(r"\bSTL\b", s_b.stdout))
    _require(ldl == 0 and stl == 0, "SASS_LDL_STL", f"LDL={ldl} STL={stl}")
    return bench_bin, eng_so, {"kernels": len(k_entries), "bench_kernels": len(b_entries), "max_regs": max_regs, "stack_bytes": max_stk, "spill_bytes": max_ss + max_sl, "sass_ldl": ldl, "sass_stl": stl}


def _cleanup_live_tmp() -> None:
    if LIVE_TMP_DIR.exists():
        shutil.rmtree(LIVE_TMP_DIR, ignore_errors=True)


def _bind_engine_lib(so_path: Path) -> ctypes.CDLL:
    lib = ctypes.CDLL(str(so_path))
    lib.silqing_build_slqi_headers.argtypes = [ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    lib.silqing_build_slqi_headers.restype = ctypes.c_int
    lib.silqing_pack_45bpw_gpu.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32]
    lib.silqing_pack_45bpw_gpu.restype = ctypes.c_int
    lib.silqing_pack_3125bpw_gpu.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32]
    lib.silqing_pack_3125bpw_gpu.restype = ctypes.c_int
    lib.silqing_engine_create.argtypes = [ctypes.c_char_p, ctypes.c_uint32, ctypes.c_uint32]
    lib.silqing_engine_create.restype = ctypes.c_void_p
    lib.silqing_engine_destroy.argtypes = [ctypes.c_void_p]
    lib.silqing_engine_destroy.restype = None
    lib.silqing_engine_reset_kv.argtypes = [ctypes.c_void_p]
    lib.silqing_engine_reset_kv.restype = None
    lib.silqing_engine_reset_stats.argtypes = [ctypes.c_void_p]
    lib.silqing_engine_reset_stats.restype = None
    lib.silqing_engine_set_loop_tensor.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_uint64]
    lib.silqing_engine_set_loop_tensor.restype = ctypes.c_int
    lib.silqing_engine_set_cayley.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_float, ctypes.c_float, ctypes.c_float]
    lib.silqing_engine_set_cayley.restype = ctypes.c_int
    lib.silqing_engine_set_loop_relax.argtypes = [ctypes.c_void_p, ctypes.c_float, ctypes.c_float]
    lib.silqing_engine_set_loop_relax.restype = ctypes.c_int
    lib.silqing_engine_set_p223a.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p]
    lib.silqing_engine_set_p223a.restype = ctypes.c_int
    lib.silqing_engine_forward_tokens_b1.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    lib.silqing_engine_forward_tokens_b1.restype = ctypes.c_int
    lib.silqing_engine_forward_step_batch.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float, ctypes.c_void_p, ctypes.c_void_p]
    lib.silqing_engine_forward_step_batch.restype = ctypes.c_int
    lib.silqing_engine_bench_nvml.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_uint32]
    lib.silqing_engine_bench_nvml.restype = ctypes.c_int
    return lib


def _parse_aux_dir(aux_buf: bytes) -> dict[str, Any]:
    # Matches SilqiAuxDirectory in silqing_slqi.hpp cleanly via struct offsets
    top = struct.unpack_from("<13Q", aux_buf, 0)
    off = 13 * 8
    p1b_gate = list(struct.unpack_from("<12Q", aux_buf, off)); off += 12 * 8
    p1b_down, p1b_fg, p1b_mg = [], [], []
    for _ in range(12):
        p1b_down.append(list(struct.unpack_from("<4Q", aux_buf, off))); off += 32
    for _ in range(12):
        p1b_fg.append(list(struct.unpack_from("<4Q", aux_buf, off))); off += 32
    for _ in range(12):
        p1b_mg.append(list(struct.unpack_from("<4Q", aux_buf, off))); off += 32
    # align to 16 bytes for SilqiLayerSmallLayout
    off = (off + 15) & ~15
    # SilqiLayerSmallLayout size: 23 * uint64 + 2 * float = 192 B (16-aligned!)
    layers: list[dict[str, Any]] = []
    keys = [
        "in_norm", "k_norm", "v_norm", "post_attn_norm", "q_norm_scale", "rel_norm_scale",
        "rel_proj_t", "sink_proj", "attn_input_q", "mlp_input_q", "k_sconv_a", "k_sconv_b",
        "v_sconv_a", "v_sconv_b", "post_attn_sconv", "post_mlp_sconv", "nonloop_router",
        "router_bias", "p223a_w1", "p223a_w2", "wb_u8", "wb_v8", "wb_inv64",
    ]
    for _ in range(NUM_LAYERS):
        vals = struct.unpack_from("<23Q2f", aux_buf, off)
        off += 192
        d = {k: vals[i] for i, k in enumerate(keys)}
        d["wb_alpha"] = vals[23]
        d["gamma_damp"] = vals[24]
        layers.append(d)
    return {
        "off_file_p0": top[0], "off_file_p1": top[1], "off_file_p1b": top[2], "off_file_p2": top[3],
        "off_file_p3": top[4], "off_file_embed": top[5], "off_file_experts": top[6], "total_file_bytes": top[7],
        "p2_used_bytes": top[8], "off_embed_norm": top[9], "off_final_norm": top[10],
        "off_final_input_q": top[11], "off_msg_input_q": top[12],
        "p1b_loop_gate": p1b_gate, "p1b_msg_down": p1b_down, "p1b_msg_fg": p1b_fg, "p1b_msg_mg": p1b_mg,
        "layers": layers,
    }


def _dequant_formb_45_tensor(w_u64_np: Any, w_sc_np: Any, out_dim: int, in_dim: int, torch_mod: Any, device: Any) -> Any:
    import numpy as np
    t_u64 = torch_mod.from_numpy(np.array(w_u64_np, copy=True)).view(torch_mod.int64).to(device)
    t_sc = torch_mod.from_numpy(np.array(w_sc_np, copy=True)).view(torch_mod.float16).to(device=device, dtype=torch_mod.float32)
    t_u64 = t_u64.reshape(out_dim, in_dim // 32, 2)
    shifts = torch_mod.arange(0, 64, 4, dtype=torch_mod.int64, device=device)
    nibs = ((t_u64.unsqueeze(-1) >> shifts) & 0xF).to(torch_mod.int32)
    signed = torch_mod.where(nibs >= 8, nibs - 16, nibs).reshape(out_dim, in_dim // 32, 32).float()
    wh = (signed * t_sc.reshape(out_dim, in_dim // 32, 1)).reshape(out_dim, in_dim // 4, 4)
    h2 = torch_mod.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch_mod.float32, device=device)
    h4 = torch_mod.cat([torch_mod.cat([h2, h2], dim=1), torch_mod.cat([h2, -h2], dim=1)], dim=0) * 0.5
    return (wh @ h4).reshape(out_dim, in_dim)


def _dequant_formb_3125_tensor(planes_np: Any, w_sc_np: Any, out_dim: int, in_dim: int, torch_mod: Any, device: Any) -> Any:
    import numpy as np
    ng = in_dim // 128
    p = torch_mod.from_numpy(np.array(planes_np, copy=True)).to(device=device, dtype=torch_mod.int32).reshape(out_dim, ng, 3, 16)
    sc = torch_mod.from_numpy(np.array(w_sc_np, copy=True)).view(torch_mod.float16).to(device=device, dtype=torch_mod.float32).reshape(out_dim, ng, 1)
    bits = torch_mod.arange(8, dtype=torch_mod.int32, device=device)
    b0 = ((p[:, :, 0, :].unsqueeze(-1) >> bits) & 1).reshape(out_dim, ng, 128)
    b1 = ((p[:, :, 1, :].unsqueeze(-1) >> bits) & 1).reshape(out_dim, ng, 128)
    b2 = ((p[:, :, 2, :].unsqueeze(-1) >> bits) & 1).reshape(out_dim, ng, 128)
    u = b0 | (b1 << 1) | ((b2 ^ 1) << 2)
    signed = (u - 4).float()
    wh = (signed * sc).reshape(out_dim, in_dim // 4, 4)
    h2 = torch_mod.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch_mod.float32, device=device)
    h4 = torch_mod.cat([torch_mod.cat([h2, h2], dim=1), torch_mod.cat([h2, -h2], dim=1)], dim=0) * 0.5
    return (wh @ h4).reshape(out_dim, in_dim)


def _load_tokenizer_and_verify_contract(tok_dir: Path, lib: ctypes.CDLL) -> Any:
    from transformers import AutoTokenizer

    tok = AutoTokenizer.from_pretrained(str(tok_dir), local_files_only=True)
    _require(int(tok.eos_token_id) == EOS_TOKEN_ID, "BAD_EOS", f"eos={tok.eos_token_id}")
    _require(bool(getattr(tok, "chat_template", None)), "EMPTY_CHAT_TEMPLATE", "missing chat_template")
    bos = getattr(tok, "bos_token_id", None)
    _require(bos is None, "UNEXPECTED_BOS", f"expected bos_token_id=None, got {bos}")
    enc_chk = tok.encode("Hello Silqing", add_special_tokens=True)
    _require(len(enc_chk) > 0 and all(0 <= int(t) < UNPADDED_VOCAB for t in enc_chk), "BAD_ENC", "out-of-range token")
    # Fail-closed verification using C ABI header validator
    hdr_b = ctypes.create_string_buffer(128)
    ly_b = ctypes.create_string_buffer(24 * 128)
    ln_b = ctypes.create_string_buffer(145 * 32)
    ex_b = ctypes.create_string_buffer(3072 * 32)
    au_b = ctypes.create_string_buffer(8192)
    rc_ok = lib.silqing_build_slqi_headers(1, 1024, 0, 0, hdr_b, ly_b, ln_b, ex_b, au_b)
    _require(rc_ok == 0, "C_HDR_BUILD", f"rc={rc_ok}")
    return tok


def _cpu_selftest_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    hygiene = _check_personal_paths_and_hygiene()
    ds = _load_and_verify_datasets(prereg, max_wt2=4, max_gsm=4)
    r_cpu = subprocess.run(
        [sys.executable, "-I", "-B", str(TRACK_DIR / "test_s185_cpu.py")],
        cwd=str(TRACK_DIR),
        env={**os.environ, "CUDA_VISIBLE_DEVICES": ""},
        text=True, capture_output=True, check=False,
    )
    _require(r_cpu.returncode == 0, "TEST_S185_CPU_FAIL", r_cpu.stdout + r_cpu.stderr)
    return {
        "mode": "cpu-selftest",
        "prereg_sha256": EXPECTED_PREREG_SHA256,
        "arch_sha256": EXPECTED_ARCH_SHA256,
        "wt2_val_count": len(ds["wt2_val"]),
        "wt2_test_count": len(ds["wt2_test"]),
        "gsm_cal_count": len(ds["gsm_cal"]),
        "gsm_hold_count": len(ds["gsm_hold"]),
        "cd_cal_count": len(ds["cd_cal"]),
        "cd_hold_count": len(ds["cd_hold"]),
        "hygiene": hygiene,
        "status": "PASS",
    }


def _torch_selftest_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    import numpy as np
    import torch

    bench_bin, eng_so, comp_meta = _compile_live_artifacts()
    try:
        r_gpu = subprocess.run([str(bench_bin), "--selftest-gpu"], cwd=str(TRACK_DIR), text=True, capture_output=True, check=False)
        _require(r_gpu.returncode == 0, "SELFTEST_GPU_FAIL", r_gpu.stdout + r_gpu.stderr)
        gpu_res = json.loads(r_gpu.stdout.strip().splitlines()[-1])
        _require(gpu_res.get("status") == "PASS", "SELFTEST_GPU_JSON", str(gpu_res))

        lib = _bind_engine_lib(eng_so)
        _ = _load_tokenizer_and_verify_contract(FORM_A_DIR, lib)

        # Verify GPU packers against vectorized Torch Form B dequantizers
        rng = torch.Generator(device="cpu").manual_seed(185001)
        w = (torch.randn((64, 512), generator=rng, dtype=torch.float32) * 0.25).contiguous()
        w_np = w.numpy()
        out_u64 = np.zeros((64, (512 // 32) * 2), dtype=np.uint64)
        out_sc4 = np.zeros((64, 512 // 32), dtype=np.uint16)
        _require(lib.silqing_pack_45bpw_gpu(w_np.ctypes.data, out_u64.ctypes.data, out_sc4.ctypes.data, 64, 512) == 0, "PACK45_GPU", "fail")
        rec45 = _dequant_formb_45_tensor(out_u64, out_sc4, 64, 512, torch, torch.device("cuda:0"))
        rel45 = float(((rec45.cpu() - w).norm() / w.norm()).item())
        _require(rel45 < 0.12, "PACK45_SNR", f"rel45={rel45}")

        out_p3 = np.zeros((64, 512 // 128, 48), dtype=np.uint8)
        out_sc3 = np.zeros((64, 512 // 128), dtype=np.uint16)
        _require(lib.silqing_pack_3125bpw_gpu(w_np.ctypes.data, out_p3.ctypes.data, out_sc3.ctypes.data, 64, 512) == 0, "PACK3125_GPU", "fail")
        rec3 = _dequant_formb_3125_tensor(out_p3, out_sc3, 64, 512, torch, torch.device("cuda:0"))
        rel3 = float(((rec3.cpu() - w).norm() / w.norm()).item())
        _require(rel3 < 0.26, "PACK3125_SNR", f"rel3={rel3}")

        del rec45, rec3, w
        gc.collect()
        torch.cuda.empty_cache()
        _require(int(torch.cuda.memory_allocated()) == 0, "VRAM_LEAK", "Torch VRAM not 0 after teardown")
        return {"mode": "torch-selftest", "compile": comp_meta, "selftest_gpu": gpu_res, "pack45_rel_err": rel45, "pack3125_rel_err": rel3, "status": "PASS"}
    finally:
        _cleanup_live_tmp()


def _pack_real_slqi(lib: ctypes.CDLL, out_slqi: Path) -> dict[str, Any]:
    import numpy as np
    from safetensors import safe_open
    import torch

    sys.path.insert(0, str(FORM_A_DIR))
    import modeling_siliquant_inkling2 as ms

    _require(FORM_A_DIR.is_dir() and RAW_UPSTREAM_SNAP.is_dir(), "MISSING_MODEL_DIRS", "Staging Form A or raw snapshot missing")
    out_slqi.parent.mkdir(parents=True, exist_ok=True)
    with (FORM_A_DIR / "model.safetensors.index.json").open("r", encoding="utf-8") as f:
        wmap = json.load(f)["weight_map"]
    with (FORM_A_DIR / "config.json").open("r", encoding="utf-8") as f:
        cfg_json = json.load(f)
    lmap = cfg_json["siliquant_layer_map"]

    hdr_b = ctypes.create_string_buffer(128)
    ly_b = ctypes.create_string_buffer(24 * 128)
    ln_b = ctypes.create_string_buffer(145 * 32)
    ex_b = ctypes.create_string_buffer(3072 * 32)
    au_b = ctypes.create_string_buffer(8192)
    _require(lib.silqing_build_slqi_headers(1, 1024, 0, 0, hdr_b, ly_b, ln_b, ex_b, au_b) == 0, "HDR_BUILD", "failed")
    aux = _parse_aux_dir(bytes(au_b.raw))
    _require(aux["p2_used_bytes"] <= 78076416, "P2_OVERFLOW", f"p2_used={aux['p2_used_bytes']}")

    # Unpack 145 linears byte offsets from SilqiLinearDesc[145]
    lin_descs = [struct.unpack_from("<2QI6H", ln_b.raw, i * 32) for i in range(145)]

    p0_buf = bytearray(279576576 + 34947072)
    p1_buf = bytearray(169869312)
    p1b_buf = bytearray(12 * ((4 * (64 * 4608 + 2304 * 64 + 2304 * 64) + 128 * 2304) * 2))
    p2_buf = bytearray(78076416)
    p3_buf = bytearray(259275168)

    def _get_fa(key: str) -> torch.Tensor:
        with safe_open(str(FORM_A_DIR / wmap[key]), framework="pt", device="cpu") as sf:
            return sf.get_tensor(key)

    def _deq_fa_lin(prefix: str) -> np.ndarray:
        meta = lmap[prefix]
        st = ms.SiliquantA16Linear(meta["in_features"], meta["out_features"], meta)
        for suf in ("qquot", "scales_fp16_bits", "qham11", "qov_rowptr", "qov_col", "qov_val"):
            k = f"{prefix}.{suf}"
            if k in wmap:
                getattr(st, suf).copy_(_get_fa(k))
        return st.dequantize(dtype=torch.float32, verify_syndrome=True).numpy()

    def _put_bf16(buf: bytearray, off: int, t: torch.Tensor) -> None:
        raw_bytes = t.contiguous().to(torch.bfloat16).view(torch.uint16).numpy().tobytes()
        buf[off : off + len(raw_bytes)] = raw_bytes

    def _put_f32(buf: bytearray, off: int, t: torch.Tensor) -> None:
        raw_bytes = t.contiguous().to(torch.float32).numpy().tobytes()
        buf[off : off + len(raw_bytes)] = raw_bytes

    # Global P2 entries
    _put_bf16(p2_buf, aux["off_embed_norm"], _get_fa("model.language_model.embed_tokens.embed_norm.weight"))
    _put_bf16(p2_buf, aux["off_final_norm"], _get_fa("model.language_model.norm.weight"))
    _put_f32(p2_buf, aux["off_final_input_q"], _get_fa("model.language_model.final_input.query"))
    _put_f32(p2_buf, aux["off_msg_input_q"], _get_fa("model.language_model.message_input.query"))

    raw_sf = safe_open(str(RAW_UPSTREAM_SNAP / "model-00001-of-00001.safetensors"), framework="pt", device="cpu")
    raw_keys = set(raw_sf.keys())
    lm_w = raw_sf.get_tensor("model.llm.unembed.weight")[:UNPADDED_VOCAB].float().contiguous().numpy()
    lm_u64 = np.zeros((UNPADDED_VOCAB, (HIDDEN_SIZE // 32) * 2), dtype=np.uint64)
    lm_sc = np.zeros((UNPADDED_VOCAB, HIDDEN_SIZE // 32), dtype=np.uint16)
    _require(lib.silqing_pack_45bpw_gpu(lm_w.ctypes.data, lm_u64.ctypes.data, lm_sc.ctypes.data, UNPADDED_VOCAB, HIDDEN_SIZE) == 0, "PACK_LM_HEAD", "failed")
    p3_buf[:230466816] = lm_u64.tobytes()
    p3_buf[230466816:] = lm_sc.tobytes()
    del lm_w, lm_u64, lm_sc

    attn_roles = [
        ("self_attn.q_proj.linear", Q_DIM, HIDDEN_SIZE),
        ("self_attn.k_proj.linear", KV_DIM, HIDDEN_SIZE),
        ("self_attn.v_proj.linear", KV_DIM, HIDDEN_SIZE),
        ("self_attn.relative_position_bias.linear", REL_DIM, HIDDEN_SIZE),
        ("self_attn.o_proj.gate_proj", Q_DIM, HIDDEN_SIZE),
        ("self_attn.o_proj.linear", HIDDEN_SIZE, Q_DIM),
    ]
    e2m1_lut = torch.tensor([0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0], dtype=torch.float32, device="cuda:0")

    t_start = time.time()
    with out_slqi.open("wb") as fout:
        fout.write(hdr_b.raw)
        fout.write(ly_b.raw)
        fout.write(ln_b.raw)
        fout.write(ex_b.raw)
        fout.write(au_b.raw[: struct.calcsize("<13Q12Q") + 36 * 8 * 4])  # pad cleanly below: write full aux slab
        fout.seek(aux["off_file_p0"])
        fout.truncate(aux["total_file_bytes"])

        # Write exact C++ aux struct at end of descriptors
        fout.seek(128 + 24 * 128 + 145 * 32 + 3072 * 32)
        fout.write(au_b.raw[: (aux["off_file_p0"] - (128 + 24 * 128 + 145 * 32 + 3072 * 32))])

        # Stream embed_tokens directly
        emb_t = _get_fa("model.language_model.embed_tokens.weight").contiguous().to(torch.bfloat16).view(torch.uint16).numpy()
        _require(emb_t.shape == (PADDED_VOCAB, HIDDEN_SIZE), "BAD_EMB_SHAPE", str(emb_t.shape))
        fout.seek(aux["off_file_embed"])
        fout.write(emb_t.tobytes())
        del emb_t

        fout.seek(aux["off_file_experts"])
        lin_idx = 0
        for l in range(NUM_LAYERS):
            pfx = f"model.language_model.layers.{l}"
            is_full = (l % 6) == 5
            is_loop = LOOP_START <= l < LOOP_END
            ls = aux["layers"][l]

            for r_i, (r_sub, out_d, in_d) in enumerate(attn_roles):
                desc = lin_descs[lin_idx]
                lin_idx += 1
                is_bf16 = desc[7] != 0
                if is_bf16:
                    t_wo = _get_fa(f"{pfx}.{r_sub}.weight")
                    _put_bf16(p1_buf, (l - LOOP_START) * HIDDEN_SIZE * Q_DIM * 2, t_wo)
                else:
                    w_arr = np.ascontiguousarray(_deq_fa_lin(f"{pfx}.{r_sub}"), dtype=np.float32)
                    u64_arr = np.zeros((out_d, (in_d // 32) * 2), dtype=np.uint64)
                    sc_arr = np.zeros((out_d, in_d // 32), dtype=np.uint16)
                    _require(lib.silqing_pack_45bpw_gpu(w_arr.ctypes.data, u64_arr.ctypes.data, sc_arr.ctypes.data, out_d, in_d) == 0, "PACK_ATTN", f"l={l} r={r_i}")
                    w_off, s_off = desc[0], desc[1]
                    w_bytes, s_bytes = u64_arr.tobytes(), sc_arr.tobytes()
                    p0_buf[w_off : w_off + len(w_bytes)] = w_bytes
                    p0_buf[279576576 + s_off : 279576576 + s_off + len(s_bytes)] = s_bytes

            # Norms, sconv, queries, router into P2 / P1b
            if is_full:
                _put_bf16(p2_buf, ls["in_norm"], _get_fa(f"{pfx}.q_input_layernorm.weight"))
                _put_bf16(p2_buf, ls["k_norm"], _get_fa(f"{pfx}.k_input_layernorm.weight"))
                _put_bf16(p2_buf, ls["v_norm"], _get_fa(f"{pfx}.v_input_layernorm.weight"))
                _put_bf16(p2_buf, ls["k_sconv_a"], _get_fa(f"{pfx}.self_attn.k_proj.sconv.static_weight"))
                _put_bf16(p2_buf, ls["k_sconv_b"], _get_fa(f"{pfx}.self_attn.k_proj.sconv.weight_proj.weight"))
                _put_bf16(p2_buf, ls["v_sconv_a"], _get_fa(f"{pfx}.self_attn.v_proj.sconv.static_weight"))
                _put_bf16(p2_buf, ls["v_sconv_b"], _get_fa(f"{pfx}.self_attn.v_proj.sconv.weight_proj.weight"))
            else:
                _put_bf16(p2_buf, ls["in_norm"], _get_fa(f"{pfx}.input_layernorm.weight"))
                _put_bf16(p2_buf, ls["k_sconv_a"], _get_fa(f"{pfx}.self_attn.k_proj.sconv.conv1d.weight").squeeze(1))
                _put_bf16(p2_buf, ls["v_sconv_a"], _get_fa(f"{pfx}.self_attn.v_proj.sconv.conv1d.weight").squeeze(1))
            pan_fa = _get_fa(f"{pfx}.post_attention_layernorm.weight")
            _put_bf16(p2_buf, ls["post_attn_norm"], pan_fa)
            _put_bf16(p2_buf, ls["q_norm_scale"], _get_fa(f"{pfx}.self_attn.q_proj.norm.scale"))
            _put_bf16(p2_buf, ls["rel_norm_scale"], _get_fa(f"{pfx}.self_attn.relative_position_bias.norm.scale"))
            _put_bf16(p2_buf, ls["rel_proj_t"], _get_fa(f"{pfx}.self_attn.relative_position_bias.proj").transpose(0, 1))
            _put_bf16(p2_buf, ls["sink_proj"], _get_fa(f"{pfx}.self_attn.sink_proj.weight"))
            if l > 0:
                _put_f32(p2_buf, ls["attn_input_q"], _get_fa(f"{pfx}.attention_input.query"))
            _put_f32(p2_buf, ls["mlp_input_q"], _get_fa(f"{pfx}.mlp_input.query"))
            _put_bf16(p2_buf, ls["post_attn_sconv"], _get_fa(f"{pfx}.post_attention_convolution.conv1d.weight").squeeze(1))
            _put_bf16(p2_buf, ls["post_mlp_sconv"], _get_fa(f"{pfx}.post_mlp_convolution.conv1d.weight").squeeze(1))
            _put_f32(p2_buf, ls["router_bias"], _get_fa(f"{pfx}.mlp.gate.e_score_correction_bias"))

            if is_loop:
                lp = l - LOOP_START
                _put_bf16(p1b_buf, aux["p1b_loop_gate"][lp], _get_fa(f"{pfx}.mlp.gate.weight"))
                for m_i, m_name in enumerate(("q_message_gate", "k_message_gate", "v_message_gate", "mlp_message_gate")):
                    _put_bf16(p1b_buf, aux["p1b_msg_down"][lp][m_i], _get_fa(f"{pfx}.{m_name}.down_proj.weight"))
                    _put_bf16(p1b_buf, aux["p1b_msg_fg"][lp][m_i], _get_fa(f"{pfx}.{m_name}.forget_gate_proj.weight"))
                    _put_bf16(p1b_buf, aux["p1b_msg_mg"][lp][m_i], _get_fa(f"{pfx}.{m_name}.message_gate_proj.weight"))
            else:
                _put_bf16(p2_buf, ls["nonloop_router"], _get_fa(f"{pfx}.mlp.gate.weight"))

            # Unpack all 128 NVFP4 (L0..19) or MXFP8 (L20..23) experts of layer l + apply exact G2 gauge (pan_fa / pan_raw) -> pack Form B on GPU!
            raw_lp = f"model.llm.layers.{l}"
            pan_raw = raw_sf.get_tensor(f"{raw_lp}.mlp_norm.weight").float()
            d_mlp_g = (pan_fa.float() / pan_raw).to("cuda:0").view(1, 1, HIDDEN_SIZE)

            w13_r = raw_sf.get_tensor(f"{raw_lp}.mlp.experts.w13_weight")
            w13_s = raw_sf.get_tensor(f"{raw_lp}.mlp.experts.w13_weight_scale")
            w2_r = raw_sf.get_tensor(f"{raw_lp}.mlp.experts.w2_weight")
            w2_s = raw_sf.get_tensor(f"{raw_lp}.mlp.experts.w2_weight_scale")
            is_nvfp4 = f"{raw_lp}.mlp.experts.w13_weight_amax" in raw_keys
            if is_nvfp4:
                w13_a = raw_sf.get_tensor(f"{raw_lp}.mlp.experts.w13_weight_amax").float()
                w13_d = float(raw_sf.get_tensor(f"{raw_lp}.mlp.experts.w13_weight_outer_scale_denominator")[0].item())
                w2_a = raw_sf.get_tensor(f"{raw_lp}.mlp.experts.w2_weight_amax").float()
                w2_d = float(raw_sf.get_tensor(f"{raw_lp}.mlp.experts.w2_weight_outer_scale_denominator")[0].item())

            is_e45 = l >= 20
            for c0 in range(0, N_EXPERTS, 16):
                c1 = c0 + 16
                if is_nvfp4:
                    r13 = w13_r[c0:c1].to("cuda:0", dtype=torch.long)
                    lo13 = e2m1_lut[r13 & 0x0F]
                    hi13 = e2m1_lut[(r13 >> 4) & 0x0F]
                    f13 = (w13_a[c0:c1].to("cuda:0") / w13_d).view(16, 1, 1, 1)
                    s13 = w13_s[c0:c1].to("cuda:0", dtype=torch.float32).unsqueeze(-1) * f13
                    v13 = (torch.stack([lo13, hi13], dim=-1).reshape(16, 2 * MOE_INTER, 144, 16) * s13).reshape(16, 2 * MOE_INTER, HIDDEN_SIZE)

                    r2 = w2_r[c0:c1].to("cuda:0", dtype=torch.long)
                    lo2 = e2m1_lut[r2 & 0x0F]
                    hi2 = e2m1_lut[(r2 >> 4) & 0x0F]
                    f2 = (w2_a[c0:c1].to("cuda:0") / w2_d).view(16, 1, 1, 1)
                    s2 = w2_s[c0:c1].to("cuda:0", dtype=torch.float32).unsqueeze(-1) * f2
                    v2 = (torch.stack([lo2, hi2], dim=-1).reshape(16, HIDDEN_SIZE, 72, 16) * s2).reshape(16, HIDDEN_SIZE, MOE_INTER)
                    del r13, lo13, hi13, f13, s13, r2, lo2, hi2, f2, s2
                else:
                    bs13 = torch.exp2(w13_s[c0:c1].to("cuda:0", dtype=torch.float32) - 127.0).unsqueeze(-1)
                    v13 = (w13_r[c0:c1].to("cuda:0", dtype=torch.float32).reshape(16, 2 * MOE_INTER, HIDDEN_SIZE // 32, 32) * bs13).reshape(16, 2 * MOE_INTER, HIDDEN_SIZE)

                    bs2 = torch.exp2(w2_s[c0:c1].to("cuda:0", dtype=torch.float32) - 127.0).unsqueeze(-1)
                    v2 = (w2_r[c0:c1].to("cuda:0", dtype=torch.float32).reshape(16, HIDDEN_SIZE, MOE_INTER // 32, 32) * bs2).reshape(16, HIDDEN_SIZE, MOE_INTER)
                    del bs13, bs2
                v13 = torch.cat([v13[:, 0::2, :], v13[:, 1::2, :]], dim=1) / d_mlp_g
                v13_cpu = v13.cpu().contiguous().numpy()
                v2_cpu = v2.cpu().contiguous().numpy()

                for e_off in range(16):
                    w13_arr = v13_cpu[e_off]
                    w2_arr = v2_cpu[e_off]
                    if is_e45:
                        u13 = np.zeros((2 * MOE_INTER, (HIDDEN_SIZE // 32) * 2), dtype=np.uint64)
                        sc13 = np.zeros((2 * MOE_INTER, HIDDEN_SIZE // 32), dtype=np.uint16)
                        u2 = np.zeros((HIDDEN_SIZE, (MOE_INTER // 32) * 2), dtype=np.uint64)
                        sc2 = np.zeros((HIDDEN_SIZE, MOE_INTER // 32), dtype=np.uint16)
                        _require(lib.silqing_pack_45bpw_gpu(w13_arr.ctypes.data, u13.ctypes.data, sc13.ctypes.data, 2 * MOE_INTER, HIDDEN_SIZE) == 0, "PACK_E45_13", "fail")
                        _require(lib.silqing_pack_45bpw_gpu(w2_arr.ctypes.data, u2.ctypes.data, sc2.ctypes.data, HIDDEN_SIZE, MOE_INTER) == 0, "PACK_E45_2", "fail")
                        fout.write(u13.tobytes()); fout.write(sc13.tobytes())
                        fout.write(u2.tobytes()); fout.write(sc2.tobytes())
                    else:
                        p13 = np.zeros((2 * MOE_INTER, HIDDEN_SIZE // 128, 48), dtype=np.uint8)
                        sc13 = np.zeros((2 * MOE_INTER, HIDDEN_SIZE // 128), dtype=np.uint16)
                        p2 = np.zeros((HIDDEN_SIZE, MOE_INTER // 128, 48), dtype=np.uint8)
                        sc2 = np.zeros((HIDDEN_SIZE, MOE_INTER // 128), dtype=np.uint16)
                        _require(lib.silqing_pack_3125bpw_gpu(w13_arr.ctypes.data, p13.ctypes.data, sc13.ctypes.data, 2 * MOE_INTER, HIDDEN_SIZE) == 0, "PACK_E3_13", "fail")
                        _require(lib.silqing_pack_3125bpw_gpu(w2_arr.ctypes.data, p2.ctypes.data, sc2.ctypes.data, HIDDEN_SIZE, MOE_INTER) == 0, "PACK_E3_2", "fail")
                        fout.write(p13.tobytes()); fout.write(sc13.tobytes())
                        fout.write(p2.tobytes()); fout.write(sc2.tobytes())
                del v13, v13_cpu, v2, v2_cpu
            del d_mlp_g, w13_r, w13_s, w2_r, w2_s
            if is_nvfp4:
                del w13_a, w2_a

        # Write backbone P0..P3 slabs
        fout.seek(aux["off_file_p0"]); fout.write(p0_buf)
        fout.seek(aux["off_file_p1"]); fout.write(p1_buf)
        fout.seek(aux["off_file_p1b"]); fout.write(p1b_buf)
        fout.seek(aux["off_file_p2"]); fout.write(p2_buf)
        fout.seek(aux["off_file_p3"]); fout.write(p3_buf)

    del p0_buf, p1_buf, p1b_buf, p2_buf, p3_buf, e2m1_lut, raw_sf
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "PACK_VRAM_LEAK", "PyTorch VRAM non-zero after packing")
    sz = out_slqi.stat().st_size
    _require(sz <= WIRE_CAP_BYTES, "WIRE_CAP", f".slqi {sz} > {WIRE_CAP_BYTES}")
    return {"slqi_path": _sanitize_home_str(out_slqi), "slqi_bytes": int(sz), "slqi_gib": round(sz / (1024**3), 4), "pack_seconds": round(time.time() - t_start, 2), "aux": aux}


def _torch_formb_reference_and_fit_p223a(slqi_path: Path, aux: dict[str, Any], ds: dict[str, Any], tokenizer: Any) -> tuple[Any, Any, list[dict[str, Any]]]:
    """Exact PyTorch Inkling2Loop FP32 reference evaluated over mmap .slqi (< 1 GiB VRAM) + P223a Ridge/MLP fit."""
    import numpy as np
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from transformers import AutoConfig
    from transformers.models.inkling2_loop.modeling_inkling2_loop import Inkling2LoopForCausalLM

    cfg = AutoConfig.from_pretrained(str(FORM_A_DIR), local_files_only=True)
    # Build pure Inkling2LoopForCausalLM from config.text_config in float32 meta/cpu stubs
    tcfg = cfg.text_config
    tcfg._attn_implementation = "eager"
    mm = np.memmap(slqi_path, mode="r", dtype=np.uint8)
    gpu = torch.device("cuda:0")

    def _u16_bf16(off: int, shape: tuple[int, ...]) -> torch.Tensor:
        n = 1
        for d in shape:
            n *= d
        raw = mm[off : off + n * 2].view(np.uint16).reshape(shape)
        return torch.from_numpy(np.array(raw, copy=True)).view(torch.bfloat16).to(device=gpu, dtype=torch.float32)

    def _f32_arr(off: int, shape: tuple[int, ...]) -> torch.Tensor:
        n = 1
        for d in shape:
            n *= d
        raw = mm[off : off + n * 4].view(np.float32).reshape(shape)
        return torch.from_numpy(np.array(raw, copy=True)).to(device=gpu, dtype=torch.float32)

    with torch.device("meta"):
        ref_model = Inkling2LoopForCausalLM(tcfg)
    ref_model = ref_model.to_empty(device="cpu")

    # Replace embedding & linears & MoE experts with lightweight mmap Form B GPU-unpack wrappers (< 350 MiB VRAM!)
    p0_off = aux["off_file_p0"]
    p1_off = aux["off_file_p1"]
    p1b_off = aux["off_file_p1b"]
    p2_off = aux["off_file_p2"]
    p3_off = aux["off_file_p3"]

    class _MmapEmb(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.emb_mm = mm[aux["off_file_embed"] : aux["off_file_embed"] + PADDED_VOCAB * HIDDEN_SIZE * 2].view(np.uint16).reshape(PADDED_VOCAB, HIDDEN_SIZE)
            self.embed_norm_w = _u16_bf16(p2_off + aux["off_embed_norm"], (HIDDEN_SIZE,))

        def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
            ids_cpu = input_ids.detach().cpu().numpy()
            rows = np.array(self.emb_mm[ids_cpu], copy=True)
            x = torch.from_numpy(rows).view(torch.bfloat16).to(device=gpu, dtype=torch.float32)
            x = x * torch.rsqrt(x.square().mean(-1, keepdim=True) + 1.0e-6)
            return x * self.embed_norm_w

    class _FormBLinearMmap(nn.Module):
        def __init__(self, out_d: int, in_d: int, w_off: int, s_off: int) -> None:
            super().__init__()
            self.out_d, self.in_d = out_d, in_d
            self.w_off, self.s_off = w_off, s_off

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            chunk = 32768 if self.out_d > 32768 else self.out_d
            outs = []
            n_g32 = self.in_d // 32
            for r0 in range(0, self.out_d, chunk):
                r1 = min(self.out_d, r0 + chunk)
                rows = r1 - r0
                w_sl = mm[self.w_off + r0 * n_g32 * 16 : self.w_off + r1 * n_g32 * 16].view(np.uint64)
                s_sl = mm[self.s_off + r0 * n_g32 * 2 : self.s_off + r1 * n_g32 * 2].view(np.uint16)
                w = _dequant_formb_45_tensor(w_sl, s_sl, rows, self.in_d, torch, gpu)
                outs.append(F.linear(x.float(), w))
                del w
            return outs[0] if len(outs) == 1 else torch.cat(outs, dim=-1)

    class _FormBMoEMmap(nn.Module):
        def __init__(self, l_idx: int, base_exp_off: int, is_e45: bool, act_fn: nn.Module) -> None:
            super().__init__()
            self.l_idx = l_idx
            self.base_off = base_exp_off
            self.is_e45 = is_e45
            self.act_fn = act_fn
            self.e_sz = EXPERT_45_BYTES if is_e45 else EXPERT_3125_BYTES

        def forward(self, h: torch.Tensor, top_k_index: torch.Tensor, top_k_weights: torch.Tensor) -> torch.Tensor:
            final = torch.zeros_like(h, dtype=torch.float32)
            mask = F.one_hot(top_k_index, num_classes=N_EXPERTS + 1).permute(2, 1, 0)
            hits = (mask.sum(dim=(-1, -2)) > 0).nonzero()
            for it in hits:
                eid = int(it[0].item())
                if eid >= N_EXPERTS:
                    continue
                tk_pos, tok_i = torch.where(mask[eid])
                x = h[tok_i].float()
                eo = self.base_off + eid * self.e_sz
                w13_sz = (self.e_sz * 2) // 3
                if self.is_e45:
                    w13_wb = 2 * MOE_INTER * (HIDDEN_SIZE // 32) * 16
                    w13 = _dequant_formb_45_tensor(mm[eo : eo + w13_wb].view(np.uint64), mm[eo + w13_wb : eo + w13_sz].view(np.uint16), 2 * MOE_INTER, HIDDEN_SIZE, torch, gpu)
                    eo2 = eo + w13_sz
                    w2_wb = HIDDEN_SIZE * (MOE_INTER // 32) * 16
                    w2 = _dequant_formb_45_tensor(mm[eo2 : eo2 + w2_wb].view(np.uint64), mm[eo2 + w2_wb : eo + self.e_sz].view(np.uint16), HIDDEN_SIZE, MOE_INTER, torch, gpu)
                else:
                    w13_wb = 2 * MOE_INTER * (HIDDEN_SIZE // 128) * 48
                    w13 = _dequant_formb_3125_tensor(mm[eo : eo + w13_wb], mm[eo + w13_wb : eo + w13_sz].view(np.uint16), 2 * MOE_INTER, HIDDEN_SIZE, torch, gpu)
                    eo2 = eo + w13_sz
                    w2_wb = HIDDEN_SIZE * (MOE_INTER // 128) * 48
                    w2 = _dequant_formb_3125_tensor(mm[eo2 : eo2 + w2_wb], mm[eo2 + w2_wb : eo + self.e_sz].view(np.uint16), HIDDEN_SIZE, MOE_INTER, torch, gpu)
                gu = F.linear(x, w13)
                g, u = gu.chunk(2, dim=-1)
                mid = self.act_fn(g, u)
                out = F.linear(mid, w2) * top_k_weights[tok_i, tk_pos, None]
                final.index_add_(0, tok_i, out)
                del w13, w2
            return final

    # Read 145 SilqiLinearDesc structs cleanly from header
    ln_raw = bytes(mm[128 + 24 * 128 : 128 + 24 * 128 + 145 * 32])
    lin_descs = [struct.unpack_from("<2QI6H", ln_raw, i * 32) for i in range(145)]

    lm = ref_model.model
    lm.embed_tokens = _MmapEmb()
    lm.norm.weight = nn.Parameter(_u16_bf16(p2_off + aux["off_final_norm"], (HIDDEN_SIZE,)), requires_grad=False)
    lm.final_input.query = nn.Parameter(_f32_arr(p2_off + aux["off_final_input_q"], (HIDDEN_SIZE,)), requires_grad=False)
    lm.message_input.query = nn.Parameter(_f32_arr(p2_off + aux["off_msg_input_q"], (12, 4, HIDDEN_SIZE)), requires_grad=False)
    ref_model.lm_head = _FormBLinearMmap(UNPADDED_VOCAB, HIDDEN_SIZE, p3_off, p3_off + 230466816)

    exp_cursor = aux["off_file_experts"]
    lin_i = 0
    for l in range(NUM_LAYERS):
        ly = lm.layers[l]
        ls = aux["layers"][l]
        is_full = (l % 6) == 5
        is_loop = LOOP_START <= l < LOOP_END
        for mod_parent, attr, out_d, in_d in [
            (ly.self_attn.q_proj, "linear", Q_DIM, HIDDEN_SIZE),
            (ly.self_attn.k_proj, "linear", KV_DIM, HIDDEN_SIZE),
            (ly.self_attn.v_proj, "linear", KV_DIM, HIDDEN_SIZE),
            (ly.self_attn.relative_position_bias, "linear", REL_DIM, HIDDEN_SIZE),
            (ly.self_attn.o_proj, "gate_proj", Q_DIM, HIDDEN_SIZE),
            (ly.self_attn.o_proj, "linear", HIDDEN_SIZE, Q_DIM),
        ]:
            desc = lin_descs[lin_i]; lin_i += 1
            if desc[7] != 0:
                lin = nn.Linear(Q_DIM, HIDDEN_SIZE, bias=False)
                lin.weight = nn.Parameter(_u16_bf16(p1_off + (l - LOOP_START) * HIDDEN_SIZE * Q_DIM * 2, (HIDDEN_SIZE, Q_DIM)), requires_grad=False)
                setattr(mod_parent, attr, lin)
            else:
                setattr(mod_parent, attr, _FormBLinearMmap(out_d, in_d, p0_off + desc[0], p0_off + 279576576 + desc[1]))
        if is_full:
            ly.q_input_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["in_norm"], (HIDDEN_SIZE,)), requires_grad=False)
            ly.k_input_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["k_norm"], (HIDDEN_SIZE,)), requires_grad=False)
            ly.v_input_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["v_norm"], (HIDDEN_SIZE,)), requires_grad=False)
            ly.self_attn.k_proj.sconv.static_weight = nn.Parameter(_u16_bf16(p2_off + ls["k_sconv_a"], (4, KV_DIM)), requires_grad=False)
            ly.self_attn.k_proj.sconv.weight_proj.weight = nn.Parameter(_u16_bf16(p2_off + ls["k_sconv_b"], (32, HIDDEN_SIZE)), requires_grad=False)
            ly.self_attn.v_proj.sconv.static_weight = nn.Parameter(_u16_bf16(p2_off + ls["v_sconv_a"], (4, KV_DIM)), requires_grad=False)
            ly.self_attn.v_proj.sconv.weight_proj.weight = nn.Parameter(_u16_bf16(p2_off + ls["v_sconv_b"], (32, HIDDEN_SIZE)), requires_grad=False)
        else:
            ly.input_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["in_norm"], (HIDDEN_SIZE,)), requires_grad=False)
            ly.self_attn.k_proj.sconv.conv1d.weight = nn.Parameter(_u16_bf16(p2_off + ls["k_sconv_a"], (KV_DIM, 1, 4)), requires_grad=False)
            ly.self_attn.v_proj.sconv.conv1d.weight = nn.Parameter(_u16_bf16(p2_off + ls["v_sconv_a"], (KV_DIM, 1, 4)), requires_grad=False)
        ly.post_attention_layernorm.weight = nn.Parameter(_u16_bf16(p2_off + ls["post_attn_norm"], (HIDDEN_SIZE,)), requires_grad=False)
        ly.self_attn.q_proj.norm.scale = nn.Parameter(_u16_bf16(p2_off + ls["q_norm_scale"], (24, 128)), requires_grad=False)
        ly.self_attn.relative_position_bias.norm.scale = nn.Parameter(_u16_bf16(p2_off + ls["rel_norm_scale"], (24, 16)), requires_grad=False)
        ly.self_attn.relative_position_bias.proj = nn.Parameter(_u16_bf16(p2_off + ls["rel_proj_t"], (1024, 16)).T.contiguous(), requires_grad=False)
        ly.self_attn.sink_proj.weight = nn.Parameter(_u16_bf16(p2_off + ls["sink_proj"], (24, HIDDEN_SIZE)), requires_grad=False)
        if l > 0:
            qshape = (3, HIDDEN_SIZE) if is_full else (HIDDEN_SIZE,)
            ly.attention_input.query = nn.Parameter(_f32_arr(p2_off + ls["attn_input_q"], qshape), requires_grad=False)
        ly.mlp_input.query = nn.Parameter(_f32_arr(p2_off + ls["mlp_input_q"], (HIDDEN_SIZE,)), requires_grad=False)
        ly.post_attention_convolution.conv1d.weight = nn.Parameter(_u16_bf16(p2_off + ls["post_attn_sconv"], (HIDDEN_SIZE, 1, 4)), requires_grad=False)
        ly.post_mlp_convolution.conv1d.weight = nn.Parameter(_u16_bf16(p2_off + ls["post_mlp_sconv"], (HIDDEN_SIZE, 1, 4)), requires_grad=False)
        ly.mlp.gate.e_score_correction_bias = _f32_arr(p2_off + ls["router_bias"], (N_EXPERTS,))
        if is_loop:
            lp = l - LOOP_START
            ly.mlp.gate.weight = nn.Parameter(_u16_bf16(p1b_off + aux["p1b_loop_gate"][lp], (N_EXPERTS, HIDDEN_SIZE)), requires_grad=False)
            for mg_name, m_i in (("q_message_gate", 0), ("k_message_gate", 1), ("v_message_gate", 2), ("mlp_message_gate", 3)):
                mg = getattr(ly, mg_name)
                mg.down_proj.weight = nn.Parameter(_u16_bf16(p1b_off + aux["p1b_msg_down"][lp][m_i], (64, 2 * HIDDEN_SIZE)), requires_grad=False)
                mg.forget_gate_proj.weight = nn.Parameter(_u16_bf16(p1b_off + aux["p1b_msg_fg"][lp][m_i], (HIDDEN_SIZE, 64)), requires_grad=False)
                mg.message_gate_proj.weight = nn.Parameter(_u16_bf16(p1b_off + aux["p1b_msg_mg"][lp][m_i], (HIDDEN_SIZE, 64)), requires_grad=False)
        else:
            ly.mlp.gate.weight = nn.Parameter(_u16_bf16(p2_off + ls["nonloop_router"], (N_EXPERTS, HIDDEN_SIZE)), requires_grad=False)

        is_e45 = l >= 20
        ly.mlp.experts = _FormBMoEMmap(l, exp_cursor, is_e45, ly.mlp.experts.act_fn)
        exp_cursor += N_EXPERTS * (EXPERT_45_BYTES if is_e45 else EXPERT_3125_BYTES)

    # Capture P223a features (h_norm[l], router_scores[l+1]) via hooks on wt2_val[:6] + cd_cal[:4] + gsm_cal[:4]
    router_x: dict[int, list[torch.Tensor]] = {l: [] for l in range(NUM_LAYERS)}
    router_y: dict[int, list[torch.Tensor]] = {l: [] for l in range(NUM_LAYERS)}
    hooks = []
    for l in range(NUM_LAYERS):
        def _make_hk(layer_id: int):
            def _hk(_mod: Any, inp: Any, out: Any) -> None:
                router_x[layer_id].append(inp[0].detach().cpu().reshape(-1, HIDDEN_SIZE))
                sc = torch.sigmoid(out[0].detach().cpu().float()) + lm.layers[layer_id].mlp.gate.e_score_correction_bias.detach().cpu()
                router_y[layer_id].append(sc.reshape(-1, N_EXPERTS))
            return _hk
        hooks.append(lm.layers[l].mlp.gate.register_forward_hook(_make_hk(l)))

    with torch.inference_mode():
        for txt in ds["wt2_val"][:6]:
            ids = tokenizer(txt, return_tensors="pt", truncation=True, max_length=24, add_special_tokens=True)["input_ids"].to(gpu)
            _ = ref_model(ids, use_cache=False)
        for item in ds["cd_cal"][:4]:
            ids = tokenizer(item["prompt"], return_tensors="pt", truncation=True, max_length=24, add_special_tokens=True)["input_ids"].to(gpu)
            _ = ref_model(ids, use_cache=False)
        for item in ds["gsm_cal"][:4]:
            ids = tokenizer(item["prompt"], return_tensors="pt", truncation=True, max_length=24, add_special_tokens=True)["input_ids"].to(gpu)
            _ = ref_model(ids, use_cache=False)
    for hk in hooks:
        hk.remove()

    # Capture K=3 S97 QR subspace basis Q_keep from L17 router activations [n_tok, 2304]
    h_keep_cpu = torch.cat(router_x[17] + router_x[16], dim=0).float()
    if int(h_keep_cpu.shape[0]) > 4:
        _, _, vt_k = torch.linalg.svd(h_keep_cpu, full_matrices=False)
        r_keep = min(64, int(vt_k.shape[0]))
        q_keep_np = vt_k[:r_keep].T.contiguous().cpu().numpy()
    else:
        q_keep_np = np.eye(HIDDEN_SIZE, 16, dtype=np.float32)

    # Exact parity prompts: B=1 (4 tokens) and B=16 (1 token each, 16 distinct tokens)
    b1_ids = tokenizer(ds["wt2_test"][0], return_tensors="pt", truncation=True, max_length=4, add_special_tokens=True)["input_ids"].to(gpu)
    b16_toks = torch.tensor([[100 + 7 * i] for i in range(16)], dtype=torch.long, device=gpu)
    with torch.inference_mode():
        ref_b1 = ref_model(b1_ids, use_cache=False).logits[0, -1].detach().cpu().float().numpy()
        ref_b16 = ref_model(b16_toks, use_cache=False).logits[:, -1].detach().cpu().float().numpy()

    # Fit P223a 2-layer predictors (h_norm[l] -> W2 ReLU(W1 h_norm[l]) ~ scores[l+1]) with MSE + ranking BCE
    p223a_weights: list[dict[str, Any]] = []
    for l in range(NUM_LAYERS - 1):
        X = torch.cat(router_x[l], dim=0).to(gpu)
        Y = torch.cat(router_y[l + 1], dim=0).to(gpu)
        n_rows = min(int(X.shape[0]), int(Y.shape[0]))
        X = X[-n_rows:]
        Y = Y[-n_rows:]
        top_idx = torch.topk(Y, k=TOP_K_EXPERTS, dim=-1).indices
        Y_mask = torch.zeros_like(Y)
        Y_mask.scatter_(1, top_idx, 1.0)
        w1 = nn.Parameter(torch.randn((128, HIDDEN_SIZE), device=gpu) * 0.02)
        w2 = nn.Parameter(torch.randn((N_EXPERTS, 128), device=gpu) * 0.02)
        opt = torch.optim.Adam([w1, w2], lr=1e-2)
        for _ in range(300):
            opt.zero_grad()
            pred = F.linear(F.relu(F.linear(X, w1)), w2)
            loss = F.mse_loss(pred, Y) + 0.5 * F.binary_cross_entropy_with_logits(pred * 4.0, Y_mask)
            loss.backward()
            opt.step()
        p223a_weights.append({
            "w1_u16": w1.detach().to(torch.bfloat16).cpu().view(torch.uint16).numpy(),
            "w2_u16": w2.detach().to(torch.bfloat16).cpu().view(torch.uint16).numpy(),
        })
        del X, Y, Y_mask, top_idx, w1, w2, opt, pred, loss

    b1_seq_np = b1_ids[0].detach().cpu().numpy()
    b16_tok_np = b16_toks[:, 0].detach().cpu().numpy()
    del ref_model, lm, ly, mg, mod_parent, lin, hooks, hk, mm, router_x, router_y, h_keep_cpu, ids, b1_ids, b16_toks
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "REF_VRAM_LEAK", "Torch VRAM non-zero after ref eval")
    return (b1_seq_np, ref_b1), (b16_tok_np, ref_b16), p223a_weights, q_keep_np


def _stage_pack_ref_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    import numpy as np
    import torch

    LIVE_TMP_DIR.mkdir(parents=True, exist_ok=True)
    eng_so = LIVE_TMP_DIR / "libsilqing_engine.so"
    _require(eng_so.is_file(), "MISSING_ENG_SO", "libsilqing_engine.so missing before --stage-pack-ref")
    lib = _bind_engine_lib(eng_so)
    ds = _load_and_verify_datasets(prereg, max_wt2=6, max_gsm=8)
    tokenizer = _load_tokenizer_and_verify_contract(FORM_A_DIR, lib)
    slqi_path = STAGING_SILQING_DIR / "inkling2_formb.slqi"
    pack_meta = _pack_real_slqi(lib, slqi_path)
    (b1_seq_np, ref_b1), (b16_tok_np, ref_b16), p223a_w, q_keep = _torch_formb_reference_and_fit_p223a(
        slqi_path, pack_meta["aux"], ds, tokenizer
    )
    ref_npz = LIVE_TMP_DIR / "stage_ref.npz"
    save_dict: dict[str, Any] = {
        "b1_seq": b1_seq_np.astype(np.uint32),
        "ref_b1": ref_b1.astype(np.float32),
        "b16_tok": b16_tok_np.astype(np.uint32),
        "ref_b16": ref_b16.astype(np.float32),
        "q_keep": q_keep.astype(np.float32),
        "pack_meta_json": np.frombuffer(json.dumps(pack_meta).encode("utf-8"), dtype=np.uint8),
    }
    for l_i, pw in enumerate(p223a_w):
        save_dict[f"p223a_w1_{l_i}"] = pw["w1_u16"]
        save_dict[f"p223a_w2_{l_i}"] = pw["w2_u16"]
    np.savez(ref_npz, **save_dict)
    del ref_b1, ref_b16, p223a_w, q_keep
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "STAGE_REF_VRAM", "Torch VRAM non-zero in --stage-pack-ref")
    return {"mode": "stage-pack-ref", "slqi_bytes": pack_meta["slqi_bytes"], "status": "PASS"}


def _write_calibrated_slqi_slabs(
    slqi_path: Path,
    aux: dict[str, Any],
    p223a_w: list[dict[str, Any]],
    cayley_by_layer: dict[int, tuple[Any, Any, Any, float, float]],
    loop_mg_updates: dict[tuple[int, int], Any] | None = None,
) -> None:
    import numpy as np

    p2_off = aux["off_file_p2"]
    p1b_off = aux["off_file_p1b"]
    with slqi_path.open("r+b") as fout:
        for l_i, pw in enumerate(p223a_w):
            ls = aux["layers"][l_i]
            fout.seek(p2_off + ls["p223a_w1"]); fout.write(pw["w1_u16"].tobytes())
            fout.seek(p2_off + ls["p223a_w2"]); fout.write(pw["w2_u16"].tobytes())
        for lp, (u8, v8, inv64, alpha, g_damp) in cayley_by_layer.items():
            ls = aux["layers"][LOOP_START + lp]
            fout.seek(p2_off + ls["wb_u8"]); fout.write(np.ascontiguousarray(u8, dtype=np.float32).tobytes())
            fout.seek(p2_off + ls["wb_v8"]); fout.write(np.ascontiguousarray(v8, dtype=np.float32).tobytes())
            fout.seek(p2_off + ls["wb_inv64"]); fout.write(np.ascontiguousarray(inv64, dtype=np.float32).tobytes())
            # Also update wb_alpha and gamma_damp floats inside serialized SilqiAuxDirectory tail
            au_base = 128 + 24 * 128 + 145 * 32 + 3072 * 32
            layer_au_off = au_base + 13 * 8 + 12 * 8 + 12 * 3 * 4 * 8
            layer_au_off = (layer_au_off + 15) & ~15
            layer_au_off += (LOOP_START + lp) * 192 + 23 * 8
            fout.seek(layer_au_off)
            fout.write(struct.pack("<2f", float(alpha), float(g_damp)))
        if loop_mg_updates:
            for (lp, m_i), u16_arr in loop_mg_updates.items():
                fout.seek(p1b_off + aux["p1b_msg_mg"][lp][m_i])
                fout.write(np.ascontiguousarray(u16_arr, dtype=np.uint16).tobytes())


def _run_live_gpu_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    import numpy as np

    partial: dict[str, Any] = {"stage": "init", "prereg_sha256": EXPECTED_PREREG_SHA256}
    _write_json_strict(PARTIAL_METRICS_PATH, partial)

    ds = _load_and_verify_datasets(prereg, max_wt2=6, max_gsm=8)
    bench_bin, eng_so, comp_meta = _compile_live_artifacts()
    try:
        r_gpu = subprocess.run([str(bench_bin), "--selftest-gpu"], cwd=str(TRACK_DIR), text=True, capture_output=True, check=False)
        _require(r_gpu.returncode == 0, "SELFTEST_GPU", r_gpu.stdout + r_gpu.stderr)
        selftest_gpu = json.loads(r_gpu.stdout.strip().splitlines()[-1])

        lib = _bind_engine_lib(eng_so)
        tokenizer = _load_tokenizer_and_verify_contract(FORM_A_DIR, lib)
        partial.update({"stage": "compiled", "compile": comp_meta, "selftest_gpu": selftest_gpu})
        _write_json_strict(PARTIAL_METRICS_PATH, partial)

        # Stage 1+2 in clean isolated child process so ZERO PyTorch / cuBLAS VRAM remains during bare-metal engine execution!
        r_stage = subprocess.run(
            [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--stage-pack-ref"],
            cwd=str(TRACK_DIR), text=True, capture_output=True, check=False,
        )
        _require(r_stage.returncode == 0, "STAGE_PACK_REF", r_stage.stdout + r_stage.stderr)
        ref_npz_path = LIVE_TMP_DIR / "stage_ref.npz"
        npz_d = np.load(ref_npz_path, allow_pickle=False)
        pack_meta = json.loads(bytes(npz_d["pack_meta_json"]).decode("utf-8"))
        b1_seq_np = np.ascontiguousarray(npz_d["b1_seq"], dtype=np.uint32)
        ref_b1 = np.ascontiguousarray(npz_d["ref_b1"], dtype=np.float32)
        b16_tok_np = np.ascontiguousarray(npz_d["b16_tok"], dtype=np.uint32)
        ref_b16 = np.ascontiguousarray(npz_d["ref_b16"], dtype=np.float32)
        q_keep = np.ascontiguousarray(npz_d["q_keep"], dtype=np.float32)  # [2304, r_keep] orthonormal basis of K=3 states
        p223a_w = [
            {"w1_u16": np.ascontiguousarray(npz_d[f"p223a_w1_{i}"], dtype=np.uint16),
             "w2_u16": np.ascontiguousarray(npz_d[f"p223a_w2_{i}"], dtype=np.uint16)}
            for i in range(NUM_LAYERS - 1)
        ]
        npz_d.close()

        slqi_path = STAGING_SILQING_DIR / "inkling2_formb.slqi"
        partial.update({"stage": "packed_and_ref_freed", "pack": {k: v for k, v in pack_meta.items() if k != "aux"}, "p223a_fit_layers": len(p223a_w)})
        _write_json_strict(PARTIAL_METRICS_PATH, partial)

        # Stage 3: Load bare-metal static heterogeneous SilqingEngine (<= 6.2 GiB VRAM, 0 B dynamic alloc post-boot, 0 PyTorch!)
        handle = lib.silqing_engine_create(str(slqi_path).encode("utf-8"), 16, 192)
        _require(bool(handle), "ENGINE_CREATE", "silqing_engine_create failed")
        try:
            for l_i, pw in enumerate(p223a_w):
                _require(lib.silqing_engine_set_p223a(handle, l_i, pw["w1_u16"].ctypes.data, pw["w2_u16"].ctypes.data) == 0, "SET_P223A", f"l={l_i}")

            # 3a. Exact B=1 & B=16 Logit Parity + P223c collapse parity
            out_b1 = np.zeros(UNPADDED_VOCAB, dtype=np.float32)
            _require(lib.silqing_engine_forward_tokens_b1(handle, b1_seq_np.ctypes.data, len(b1_seq_np), 3, 0.0, out_b1.ctypes.data, None, None, None) == 0, "FWD_B1", "fail")
            b1_err = float(np.max(np.abs(out_b1 - ref_b1)))
            b1_cos = float(np.dot(out_b1, ref_b1) / (np.linalg.norm(out_b1) * np.linalg.norm(ref_b1) + 1e-12))

            lib.silqing_engine_reset_kv(handle)
            out_b16 = np.zeros((16, UNPADDED_VOCAB), dtype=np.float32)
            p223c_diff = ctypes.c_double(0.0)
            _require(lib.silqing_engine_forward_step_batch(handle, b16_tok_np.ctypes.data, 16, 0, 3, 0.0, out_b16.ctypes.data, ctypes.byref(p223c_diff)) == 0, "FWD_B16", "fail")
            b16_err = float(np.max(np.abs(out_b16 - ref_b16)))
            b16_cos = float(np.mean([np.dot(out_b16[i], ref_b16[i]) / (np.linalg.norm(out_b16[i]) * np.linalg.norm(ref_b16[i]) + 1e-12) for i in range(16)]))

            partial.update({"stage": "parity_verified", "b1_max_logit_err": b1_err, "b1_cos_sim": b1_cos, "b16_max_logit_err": b16_err, "b16_cos_sim": b16_cos, "p223c_collapse_parity_err": float(p223c_diff.value)})
            _write_json_strict(PARTIAL_METRICS_PATH, partial)

            # 3b. Held-Out & Cal NLL + Exit Orbits Evaluator via C++ SilqingEngine
            def _eval_chunks_nll(chunks: list[tuple[np.ndarray, int]], k_pass: int, tau_h: float = 0.0, collect_orbits: bool = False) -> dict[str, Any]:
                nlls: list[float] = []
                k_used_all: list[int] = []
                orbits_list: list[np.ndarray] = []
                for ids_np, mask_from in chunks:
                    nt = len(ids_np)
                    tok_nll = np.zeros(max(1, nt - 1), dtype=np.float32)
                    k_arr = np.zeros(nt, dtype=np.uint32)
                    orb = np.zeros((k_pass, HIDDEN_SIZE), dtype=np.float32) if collect_orbits else None
                    rc = lib.silqing_engine_forward_tokens_b1(
                        handle, ids_np.ctypes.data, nt, k_pass, tau_h, None, tok_nll.ctypes.data,
                        orb.ctypes.data if orb is not None else None, k_arr.ctypes.data
                    )
                    _require(rc == 0, "EVAL_NLL", f"rc={rc}")
                    nlls.append(float(np.mean(tok_nll[mask_from:])))
                    k_used_all.extend(k_arr[mask_from + 1 :].tolist() if mask_from + 1 < nt else k_arr.tolist())
                    if orb is not None:
                        orbits_list.append(orb)
                res: dict[str, Any] = {"nll": float(np.mean(nlls)), "mean_k": float(np.mean(k_used_all)) if k_used_all else float(k_pass)}
                if orbits_list:
                    rhos, srs, coss, l17_c4 = [], [], [], []
                    for o in orbits_list:
                        for p in range(2, k_pass):
                            d_cur = o[p] - o[p - 1]
                            d_prv = o[p - 1] - o[p - 2]
                            rhos.append(float(np.linalg.norm(d_cur) / (np.linalg.norm(d_prv) + 1e-12)))
                            srs.append(float(np.linalg.norm(d_cur) / (np.linalg.norm(o[p - 1]) + 1e-6)))
                            c = float(np.dot(o[p - 1], o[p]) / (np.linalg.norm(o[p - 1]) * np.linalg.norm(o[p]) + 1e-12))
                            coss.append(c)
                            if p == 3:
                                l17_c4.append(c)
                    res["max_rho_hat"] = float(max(rhos)) if rhos else 0.0
                    res["max_step_ratio"] = float(max(srs)) if srs else 0.0
                    res["min_exit_cos"] = float(min(coss)) if coss else 1.0
                    res["l17_k4_exit_cos"] = float(np.mean(l17_c4)) if l17_c4 else 1.0
                return res

            def _prep_wt2(texts: list[str], lim: int = 4) -> list[tuple[np.ndarray, int]]:
                out = []
                for t in texts[:lim]:
                    ids = np.array(tokenizer.encode(t, add_special_tokens=True)[:96], dtype=np.uint32)
                    if len(ids) >= 8:
                        out.append((ids, 0))
                return out

            def _prep_qa(items: list[dict[str, Any]], lim: int = 4) -> list[tuple[np.ndarray, int]]:
                out = []
                for it in items[:lim]:
                    p_ids = tokenizer.encode(it["prompt"], add_special_tokens=True)
                    f_ids = tokenizer.encode(it["full_text"], add_special_tokens=True)[:128]
                    plen = 0
                    while plen < len(p_ids) and plen < len(f_ids) and p_ids[plen] == f_ids[plen]:
                        plen += 1
                    if len(f_ids) - plen >= 2 and plen >= 1:
                        out.append((np.array(f_ids, dtype=np.uint32), plen - 1))
                return out

            wt2_cal_c = _prep_wt2(ds["wt2_val"], 3)
            wt2_hld_c = _prep_wt2(ds["wt2_test"], 4)
            cd_cal_c = _prep_qa(ds["cd_cal"], 4)
            cd_hld_c = _prep_qa(ds["cd_hold"], 6)
            gsm_cal_c = _prep_qa(ds["gsm_cal"], 4)
            gsm_hld_c = _prep_qa(ds["gsm_hold"], 6)

            base_k3_wt2_res = _eval_chunks_nll(wt2_hld_c, 3, collect_orbits=True)
            base_wt2_k3 = base_k3_wt2_res["nll"]
            cal_k3_raw = _eval_chunks_nll(wt2_cal_c, 3, collect_orbits=True)
            partial.update({"stage": "baseline_k3_eval", "base_wt2_k3_nll": base_wt2_k3, "cal_k3_raw": cal_k3_raw})
            _write_json_strict(PARTIAL_METRICS_PATH, partial)

            # 3c. Full-Orbit [6..17] Surgery:
            # 1) Calibrate optional p=2 gentle damping ONLY if raw K=3 rho_hat >= 0.60
            best_beta_p3, best_alpha_p3 = 1.0, 0.0
            if cal_k3_raw.get("max_rho_hat", 0.0) >= 0.60:
                for bp3 in (0.94, 0.88, 0.82, 0.76, 0.70):
                    lib.silqing_engine_set_loop_relax(handle, float(bp3), 0.0)
                    c3 = _eval_chunks_nll(wt2_cal_c, 3, collect_orbits=True)
                    if c3["max_rho_hat"] < 0.59 and (c3["nll"] - cal_k3_raw["nll"]) <= 0.015:
                        best_beta_p3 = bp3
                        break
                lib.silqing_engine_set_loop_relax(handle, float(best_beta_p3), 0.0)

            # 2) Build rank-8 skew-symmetric Cayley basis U8, V8 = -U8 from cal K=5 orbit oscillation diffs!
            cal_k5_raw = _eval_chunks_nll(wt2_cal_c, 5, collect_orbits=True)
            # Collect delta vectors at p=2,3,4 across cal chunks for SVD dominant oscillation subspace
            osc_rows: list[np.ndarray] = []
            for ids_np, _mf in (wt2_cal_c[:3] + cd_cal_c[:2]):
                nt = len(ids_np)
                orb = np.zeros((5, HIDDEN_SIZE), dtype=np.float32)
                _require(lib.silqing_engine_forward_tokens_b1(handle, ids_np.ctypes.data, nt, 5, 0.0, None, None, orb.ctypes.data, None) == 0, "CAL_ORB", "fail")
                for p_i in range(2, 5):
                    v = orb[p_i] - orb[p_i - 1]
                    vn = float(np.linalg.norm(v))
                    if vn > 1e-6:
                        osc_rows.append(v / vn)
            if len(osc_rows) >= 8:
                _u_s, _s_v, vt = np.linalg.svd(np.stack(osc_rows, axis=0), full_matrices=False)
                u8 = np.ascontiguousarray(vt[:8], dtype=np.float32)
            else:
                u8 = np.zeros((8, HIDDEN_SIZE), dtype=np.float32)
                for r in range(8):
                    u8[r, r * 64] = 1.0
            v8 = np.ascontiguousarray(-u8, dtype=np.float32)

            def _apply_cayley_cfg(gamma_d: float, alpha_c: float, beta_m: float) -> np.ndarray:
                m_mat = np.eye(8, dtype=np.float64) + float(alpha_c) * (v8.astype(np.float64) @ u8.astype(np.float64).T)
                inv64 = np.ascontiguousarray(np.linalg.inv(m_mat).astype(np.float32))
                for lp in range(12):
                    lib.silqing_engine_set_cayley(handle, lp, u8.ctypes.data, v8.ctypes.data, inv64.ctypes.data, float(alpha_c), float(gamma_d), float(beta_m))
                return inv64

            # Sweep (gamma_damp, alpha_cayley, beta_min) on cal split targeting contraction < 0.56 and lowest K=4 NLL
            best_score = 1e9
            best_cfg = (0.35, 0.25, 0.55)
            best_inv64 = _apply_cayley_cfg(*best_cfg)
            for gd in (0.15, 0.30, 0.45, 0.60):
                for ac in (0.0, 0.25, 0.50):
                    _apply_cayley_cfg(gd, ac, 0.55)
                    c4 = _eval_chunks_nll(wt2_cal_c[:2], 4, collect_orbits=True)
                    c5 = _eval_chunks_nll(wt2_cal_c[:2], 5, collect_orbits=True)
                    rho_m = max(c4["max_rho_hat"], c5["max_rho_hat"])
                    sr_m = max(c4["max_step_ratio"], c5["max_step_ratio"])
                    cos_m = min(c4["min_exit_cos"], c5["min_exit_cos"])
                    if rho_m < 0.58 and sr_m < 1.40 and cos_m >= 0.85:
                        sc = c4["nll"] + 0.1 * rho_m
                        if sc < best_score:
                            best_score = sc
                            best_cfg = (gd, ac, 0.55)
            best_gamma, best_alpha, best_beta_min = best_cfg
            best_inv64 = _apply_cayley_cfg(best_gamma, best_alpha, best_beta_min)

            # 3) S97 QR Nullspace Projection + Plastic Phi_d QMC Antithetic ES (LOO-ROLL, 0 backprop) on L17 msg_gate_proj
            # S97 projection ensures Delta W orthogonal to K=3 state subspace Q_keep (keep_leak <= 1e-6)!
            aux_dir = pack_meta["aux"]
            p1b_base_off = aux_dir["off_file_p1b"]
            with slqi_path.open("rb") as f_slq:
                mg_orig_bytes = {}
                for lp_i in (10, 11):
                    off_b = p1b_base_off + aux_dir["p1b_msg_mg"][lp_i][3]
                    f_slq.seek(off_b)
                    raw_u16 = np.frombuffer(f_slq.read(HIDDEN_SIZE * 64 * 2), dtype=np.uint16).reshape(HIDDEN_SIZE, 64)
                    mg_orig_bytes[lp_i] = raw_u16.copy()

            def _u16_to_f32_arr(u16: np.ndarray) -> np.ndarray:
                u32 = u16.astype(np.uint32) << 16
                return u32.view(np.float32)

            def _f32_to_u16_arr(f32: np.ndarray) -> np.ndarray:
                # Round-to-nearest-even BF16 conversion cleanly in numpy (0 PyTorch!)
                u32 = np.ascontiguousarray(f32, dtype=np.float32).view(np.uint32)
                rounding_bias = ((u32 >> 16) & 1) + 0x7FFF
                return ((u32 + rounding_bias) >> 16).astype(np.uint16)

            # Plastic Phi_d low-discrepancy Kronecker sequence for 4 antithetic pairs (0 backprop!)
            phi_d = 1.32471795724474602596
            alphas_qmc = [phi_d ** (-(k + 1)) for k in range(16)]
            cal_joint = wt2_cal_c[:2] + cd_cal_c[:2]
            base_joint_k4 = _eval_chunks_nll(cal_joint, 4, collect_orbits=True)["nll"]
            best_qmc_k4 = base_joint_k4
            best_mg_updates: dict[tuple[int, int], np.ndarray] = {}
            max_s97_leak = 0.0
            sigma_es = 0.008
            for lp_i in (10, 11):
                w0_f32 = _u16_to_f32_arr(mg_orig_bytes[lp_i])
                w_cur_f32 = w0_f32.copy()
                # Generate 3 orthogonalized Plastic-QMC Gaussian probes projected cleanly into null(Q_keep)
                acc_grad = np.zeros_like(w_cur_f32)
                losses_antithetic: list[tuple[float, float, np.ndarray]] = []
                for pair_idx in range(3):
                    idx_vec = (np.arange(HIDDEN_SIZE * 64, dtype=np.float64) + 1.0) * alphas_qmc[pair_idx % 16]
                    u_qmc = (idx_vec - np.floor(idx_vec)) * 2.0 - 1.0
                    z_raw = (u_qmc * math.sqrt(3.0)).reshape(HIDDEN_SIZE, 64).astype(np.float32)
                    # S97 QR Nullspace Project columns: Z_proj = Z - Q_keep (Q_keep^T Z) -> ||Z_proj^T H_keep|| / ||Z_proj|| <= 1e-6!
                    z_proj = z_raw - q_keep @ (q_keep.T @ z_raw)
                    leak_rel = float(np.linalg.norm(q_keep.T @ z_proj) / (np.linalg.norm(z_proj) + 1e-12))
                    max_s97_leak = max(max_s97_leak, leak_rel)
                    r_pair = []
                    for sgn in (+1.0, -1.0):
                        w_cand = w_cur_f32 + sgn * sigma_es * z_proj
                        u16_cand = _f32_to_u16_arr(w_cand)
                        _require(lib.silqing_engine_set_loop_tensor(handle, lp_i, 4, 3, u16_cand.ctypes.data, u16_cand.size) == 0, "SET_MG", "fail")
                        ev = _eval_chunks_nll(cal_joint, 4, collect_orbits=True)
                        r_pair.append(ev["nll"] if ev["max_rho_hat"] < 0.60 else ev["nll"] + 1.0)
                    losses_antithetic.append((r_pair[0], r_pair[1], z_proj))
                # LOO-ROLL baseline subtraction + FT_PIWL anti-windup bounded update projected in QR nullspace
                all_l = [x for a, b, _ in losses_antithetic for x in (a, b)]
                mu_l = sum(all_l) / len(all_l)
                for l_pos, l_neg, z_p in losses_antithetic:
                    acc_grad += ((l_pos - mu_l) - (l_neg - mu_l)) * z_p
                g_norm = float(np.linalg.norm(acc_grad))
                if g_norm > 1e-12:
                    step_upd = -0.015 * (acc_grad / g_norm)
                    step_upd = step_upd - q_keep @ (q_keep.T @ step_upd)
                    leak_u = float(np.linalg.norm(q_keep.T @ step_upd) / (np.linalg.norm(step_upd) + 1e-12))
                    max_s97_leak = max(max_s97_leak, leak_u)
                    w_new_u16 = _f32_to_u16_arr(w_cur_f32 + step_upd)
                    _require(lib.silqing_engine_set_loop_tensor(handle, lp_i, 4, 3, w_new_u16.ctypes.data, w_new_u16.size) == 0, "SET_MG_FIN", "fail")
                    ev_new = _eval_chunks_nll(cal_joint, 4, collect_orbits=True)
                    if ev_new["nll"] < best_qmc_k4 and ev_new["max_rho_hat"] < 0.60:
                        best_qmc_k4 = ev_new["nll"]
                        best_mg_updates[(lp_i, 3)] = w_new_u16
                    else:
                        _require(lib.silqing_engine_set_loop_tensor(handle, lp_i, 4, 3, mg_orig_bytes[lp_i].ctypes.data, mg_orig_bytes[lp_i].size) == 0, "RESTORE_MG", "fail")

            # Persist calibrated P223a + Cayley + S97 QR weights into .slqi cleanly!
            cayley_persist = {lp: (u8, v8, best_inv64, best_alpha, best_gamma) for lp in range(12)}
            _write_calibrated_slqi_slabs(slqi_path, aux_dir, p223a_w, cayley_persist, best_mg_updates)

            # Evaluate held-out splits at K=3, K=4, K=5 and calibrate Adaptive K(t) tau_halt on cal split
            res_k3_wt2 = _eval_chunks_nll(wt2_hld_c, 3, collect_orbits=True)
            res_k4_wt2 = _eval_chunks_nll(wt2_hld_c, 4, collect_orbits=True)
            res_k5_wt2 = _eval_chunks_nll(wt2_hld_c, 5, collect_orbits=True)
            res_k4_cd = _eval_chunks_nll(cd_hld_c, 4, collect_orbits=True)
            res_k4_gsm = _eval_chunks_nll(gsm_hld_c, 4, collect_orbits=True)

            best_tau = 0.70
            for tau in (0.35, 0.50, 0.65, 0.80, 0.95, 1.15, 1.35, 1.65, 2.00):
                c_ad = _eval_chunks_nll(wt2_cal_c, 5, tau_h=float(tau))
                if c_ad["mean_k"] <= 2.35 and (c_ad["nll"] - cal_k3_raw["nll"]) <= 0.02:
                    best_tau = tau
                    break
            res_ad_wt2 = _eval_chunks_nll(wt2_hld_c, 5, tau_h=float(best_tau))
            res_ad_cd = _eval_chunks_nll(cd_hld_c, 5, tau_h=float(best_tau))
            res_ad_gsm = _eval_chunks_nll(gsm_hld_c, 5, tau_h=float(best_tau))

            partial.update({
                "stage": "riccati_eval_done", "best_gamma": best_gamma, "best_alpha": best_alpha,
                "best_beta_p3": best_beta_p3, "best_tau": best_tau, "s97_qr_keep_leak": max_s97_leak,
                "cal_k5_raw": cal_k5_raw, "qmc_best_cal_k4": best_qmc_k4,
            })
            _write_json_strict(PARTIAL_METRICS_PATH, partial)

            # 3d. Live 100 Hz NVML Throughput & 1,000-step Zero-Alloc Verification
            seed_toks = np.ascontiguousarray(np.concatenate([c[0] for c in wt2_hld_c]), dtype=np.uint32)
            def _run_nvml_case(b: int, k: int, tau_h: float, warm: int, steps: int) -> dict[str, Any]:
                jbuf = ctypes.create_string_buffer(4096)
                rc = lib.silqing_engine_bench_nvml(handle, b, k, float(tau_h), warm, steps, seed_toks.ctypes.data, len(seed_toks), jbuf, 4096)
                _require(rc == 0, "NVML_BENCH", f"rc={rc} B={b} K={k}")
                return json.loads(jbuf.value.decode("utf-8"))

            nv_b1_k3 = _run_nvml_case(1, 3, 0.0, 64, 1000)
            nv_b1_ad = _run_nvml_case(1, 5, float(best_tau), 64, 300)
            nv_b1_k1 = _run_nvml_case(1, 1, 0.0, 64, 300)
            nv_b16_k3 = _run_nvml_case(16, 3, 0.0, 16, 64)

            # Write STAGE1_VERDICT.json, STAGE1_REPORT.md, and release metadata BEFORE CUDA teardown!
            verdict = {
                "track": "TRACK-S185",
                "experiment": "EXP-Q83-SILQING-FORMB",
                "prereg_sha256": EXPECTED_PREREG_SHA256,
                "arch_sha256": EXPECTED_ARCH_SHA256,
                "upload_authorized": False,
                "energy_control_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
                "energy_disclaimer": ENERGY_DISCLAIMER,
                "pack": {k: v for k, v in pack_meta.items() if k != "aux"},
                "compile": comp_meta,
                "selftest_gpu": selftest_gpu,
                "parity": {"b1_max_logit_err": b1_err, "b1_cos_sim": b1_cos, "b16_max_logit_err": b16_err, "b16_cos_sim": b16_cos, "p223c_collapse_parity_err": float(p223c_diff.value)},
                "riccati": {
                    "zero_modified_bulk_experts": 0,
                    "backprop_bytes": 0,
                    "s97_qr_keep_leak": max_s97_leak,
                    "gamma_damp": best_gamma,
                    "cayley_alpha": best_alpha,
                    "beta_p3": best_beta_p3,
                    "tau_halt": best_tau,
                    "base_wt2_k3_nll": base_wt2_k3,
                    "k3_wt2": res_k3_wt2,
                    "k4_wt2": res_k4_wt2,
                    "k5_wt2": res_k5_wt2,
                    "k4_cd": res_k4_cd,
                    "k4_gsm": res_k4_gsm,
                    "adaptive_wt2": res_ad_wt2,
                    "adaptive_cd": res_ad_cd,
                    "adaptive_gsm": res_ad_gsm,
                    "s183c_baseline": S183C_BASELINE_NLL,
                },
                "nvml_benchmarks": {"b1_k3": nv_b1_k3, "b1_adaptive": nv_b1_ad, "b1_k1": nv_b1_k1, "b16_k3": nv_b16_k3},
            }
            kg1 = (
                selftest_gpu["clean_sec"] == 0 and selftest_gpu["clean_ded"] == 0 and
                nv_b1_k3["secded_sec"] == 0 and nv_b1_k3["secded_ded"] == 0 and
                nv_b1_k3["vram_used_bytes"] <= VRAM_CAP_BYTES and nv_b1_k3["dyn_vram_delta_bytes"] == 0 and
                b1_err <= 1.0e-3 and b1_cos >= 0.99999 and b16_err <= 1.0e-3 and b16_cos >= 0.99999 and
                float(p223c_diff.value) <= 1.0e-5 and nv_b1_k3["hyst2_hit_rate"] > 0.88 and nv_b1_k3["kirchhoff_imbalance"] == 0
            )
            kg2 = (
                comp_meta["kernels"] == 32 and comp_meta["max_regs"] <= 48 and comp_meta["stack_bytes"] == 0 and comp_meta["spill_bytes"] == 0 and
                comp_meta["sass_ldl"] == 0 and comp_meta["sass_stl"] == 0 and
                selftest_gpu["status"] == "PASS" and nv_b1_k3["chatter_cut_frac"] >= 0.90 and nv_b1_k3["p223a_recall"] >= 0.85 and nv_b1_k3["p223a_stall_ratio"] <= 0.35
            )
            max_rho = max(res_k3_wt2["max_rho_hat"], res_k4_wt2["max_rho_hat"], res_k5_wt2["max_rho_hat"])
            max_sr = max(res_k3_wt2["max_step_ratio"], res_k4_wt2["max_step_ratio"], res_k5_wt2["max_step_ratio"])
            min_cos = min(res_k3_wt2["min_exit_cos"], res_k4_wt2["min_exit_cos"], res_k5_wt2["min_exit_cos"])
            kg3 = (
                max_s97_leak <= 1.0e-6 and
                max_rho < 0.618034 and max_sr < 1.5 and min_cos >= 0.75 and res_k4_wt2["l17_k4_exit_cos"] >= 0.85 and
                res_k4_cd["nll"] < S183C_BASELINE_NLL["countdown"] and res_k4_gsm["nll"] < S183C_BASELINE_NLL["gsm8k"] and res_k4_wt2["nll"] < S183C_BASELINE_NLL["wikitext2"] and
                (res_k3_wt2["nll"] - base_wt2_k3) <= 0.02 and res_ad_wt2["mean_k"] <= 2.4 and (res_ad_wt2["nll"] - base_wt2_k3) <= 0.02
            )
            kg4 = (
                nv_b1_k3["tok_per_s"] >= 45.0 and nv_b1_ad["tok_per_s"] >= 65.0 and nv_b1_k1["tok_per_s"] >= 100.0 and
                nv_b16_k3["tok_per_s"] >= 220.0 and nv_b1_k3["nvml_available"] and nv_b1_k3["energy_j_per_tok"] <= 2.5
            )
            verdict["kill_gates"] = {
                "KG-SQB1": bool(kg1),
                "KG-SQB2": bool(kg2),
                "KG-SQB3_RICCATI": bool(kg3),
                "KG-SQB4_SPEED_NVML": bool(kg4),
                "ALL_PASS": bool(kg1 and kg2 and kg3 and kg4),
            }
            verdict["verdict"] = "PASS" if verdict["kill_gates"]["ALL_PASS"] else "FAIL"
            _write_json_strict(VERDICT_PATH, verdict)

            rep = (
                f"# Track S185 (EXP-Q83 Silqing Form B) Stage-1 Report\n\n"
                f"- **Verdict:** `{verdict['verdict']}` (`KG-SQB1={kg1}`, `KG-SQB2={kg2}`, `KG-SQB3={kg3}`, `KG-SQB4={kg4}`)\n"
                f"- **B=1 K=3:** `{nv_b1_k3['tok_per_s']:.2f} tok/s`, `{nv_b1_k3['energy_j_per_tok']:.4f} J/tok` (`{nv_b1_k3['energy_tok_per_j']:.4f} tok/J`), `{nv_b1_k3['nvml_avg_power_w']:.2f} W` avg (`{nv_b1_k3['nvml_peak_power_w']:.2f} W` peak, `{nv_b1_k3['energy_wh_run']:.6f} Wh`, `{nv_b1_k3['peak_temp_c']:.1f} C`), `{nv_b1_k3['vram_used_bytes']/(1024**3):.3f} GiB` VRAM\n"
                f"- **B=1 Adaptive / K=1 / B=16 K=3:** `{nv_b1_ad['tok_per_s']:.2f}` / `{nv_b1_k1['tok_per_s']:.2f}` / `{nv_b16_k3['tok_per_s']:.2f} tok/s`\n"
                f"- **Riccati `[6..17]`:** `max_rho={max_rho:.4f}`, `max_sr={max_sr:.4f}`, `min_cos={min_cos:.4f}`, `s97_leak={max_s97_leak:.2e}`, `K=4 WT2={res_k4_wt2['nll']:.4f}`, `CD={res_k4_cd['nll']:.4f}`, `GSM={res_k4_gsm['nll']:.4f}`, `mean_K={res_ad_wt2['mean_k']:.3f}`\n"
                f"- **Energy Control Tag:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` — {ENERGY_DISCLAIMER}\n"
            )
            _atomic_write_text(REPORT_PATH, rep)

            # Populate staging release metadata (upload_authorized=false)
            for fname in ("tokenizer.json", "tokenizer_config.json", "special_tokens_map.json", "LICENSE", "NOTICE_UPSTREAM_LICENSE.txt"):
                src_f = FORM_A_DIR / fname
                if src_f.is_file():
                    shutil.copy2(src_f, STAGING_SILQING_DIR / fname)
            rel_receipt = {"format": "silqing-formb-v1", "upload_authorized": False, "slqi_file": "inkling2_formb.slqi", "slqi_sha256": _sha256_file(slqi_path), "verdict": verdict["verdict"]}
            _write_json_strict(STAGING_SILQING_DIR / "silqing_verification_receipt.json", rel_receipt)
            _atomic_write_text(STAGING_SILQING_DIR / "README.md", f"# Silqing 1.0 Form B (Staged, upload_authorized=false)\n\n{rep}")
            sums = "\n".join(f"{_sha256_file(p)}  {p.name}" for p in sorted(STAGING_SILQING_DIR.iterdir()) if p.is_file() and p.name != "SHA256SUMS") + "\n"
            _atomic_write_text(STAGING_SILQING_DIR / "SHA256SUMS", sums)
            return verdict
        finally:
            lib.silqing_engine_destroy(handle)
    finally:
        gc.collect()
        _cleanup_live_tmp()


def _micro_budget_check_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    t_res = _torch_selftest_flow(prereg)
    bench_bin, _eng_so, comp_meta = _compile_live_artifacts()
    try:
        r_mb = subprocess.run([str(bench_bin), "--bench-all"], cwd=str(TRACK_DIR), text=True, capture_output=True, check=False)
        _require(r_mb.returncode == 0, "MICRO_BENCH_FAIL", r_mb.stdout + r_mb.stderr)
        mb_res = json.loads(r_mb.stdout.strip().splitlines()[-1])
        _require(mb_res.get("status") == "PASS", "MICRO_BENCH_JSON", str(mb_res))
        return {"mode": "micro-budget-check", "torch_selftest": t_res, "compile": comp_meta, "micro_bench": mb_res, "status": "PASS"}
    finally:
        _cleanup_live_tmp()


def _check_artifacts_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    hygiene = _check_personal_paths_and_hygiene()
    _require(VERDICT_PATH.is_file() and REPORT_PATH.is_file(), "MISSING_VERDICT", "STAGE1_VERDICT.json or STAGE1_REPORT.md missing")
    v = json.loads(VERDICT_PATH.read_text(encoding="utf-8"))
    _require(v.get("prereg_sha256") == EXPECTED_PREREG_SHA256 and v.get("arch_sha256") == EXPECTED_ARCH_SHA256, "SHA_CHECK", "pinned SHA mismatch")
    _require(v.get("upload_authorized") is False, "UPLOAD_FLAG", "upload_authorized must be false")
    _require(v.get("energy_control_tag") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "ENERGY_TAG", "missing energy control tag")
    return {"mode": "check", "verdict": v.get("verdict"), "kill_gates": v.get("kill_gates"), "hygiene": hygiene, "status": "PASS" if v.get("verdict") == "PASS" else "FAIL"}


def main() -> int:
    parser = argparse.ArgumentParser(description="Silqing Form B Verification Suite")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--micro-budget-check", action="store_true")
    parser.add_argument("--stage-pack-ref", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    prereg = _load_prereg()
    if args.cpu_selftest:
        res = _cpu_selftest_flow(prereg)
    elif args.torch_selftest:
        res = _torch_selftest_flow(prereg)
    elif args.micro_budget_check:
        res = _micro_budget_check_flow(prereg)
    elif args.stage_pack_ref:
        res = _stage_pack_ref_flow(prereg)
    elif args.run_live_gpu:
        res = _run_live_gpu_flow(prereg)
    elif args.check:
        res = _check_artifacts_flow(prereg)
    else:
        res = _cpu_selftest_flow(prereg)
    print(json.dumps(res, sort_keys=True))
    return 0 if res.get("status", res.get("verdict")) == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
