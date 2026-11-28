#!/usr/bin/env python3
"""Track S187 / EXP-Q87 (SiliGemma V2 Flagship Upgrade) Verification Suite."""

from __future__ import annotations

import argparse
import ast
import builtins
from fractions import Fraction
import gc
import hashlib
import itertools
import json
import math
import mmap
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
from typing import Any
import zlib

sys.dont_write_bytecode = True

HOME_DIR = Path.home()
TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_SILIGEMMA_V2.json"
ARCH_PATH = TRACK_DIR / "ARCHITECTURE_SILIGEMMA_V2.md"
BUILD_DIR = Path(os.environ.get("XDG_CACHE_HOME") or str(HOME_DIR / ".cache")) / "s187_build"
VERDICT_PATH = TRACK_DIR / "V2_VERDICT.json"
REPORT_PATH = TRACK_DIR / "V2_REPORT.md"

EXPECTED_PREREG_SHA256 = "1cd8478db530ca8a00c6d207df396d8197f030634e053ba5ed3c3a2a4bb04a73"
EXPECTED_ARCH_SHA256 = "5daedd406633715278f6ea47bd30c0979331f26c65b489588bae3aa0763450bd"
GAMMA_K3 = 0.30
ARENA_P5_128K_BF16_BYTES = 811597824
ARENA_128K_LAYOUT_WITH_ECC72_BYTES = 2263660800

SLGB_MAGIC = 0x534C4734
SLU4_MAGIC = 0x34554C53
GEMMA4_BOS_ID = 2
GEMMA4_VOCAB = 262144
GEMMA4_HIDDEN = 1536
GEMMA4_NUM_LAYERS = 35
GEMMA4_PLE_DIM = 256
GEMMA4_NUM_HEADS = 8
GEMMA4_NUM_KV_HEADS = 1
GEMMA4_SLIDING_WINDOW = 512
GEMMA4_RMS_EPS = 1.0e-6
GEMMA4_SOFTCAP = 30.0
LIVE_LINEAR_COUNT = 276
WIRE_BYTES_G32 = 1055711232
EMBED_BF16_BYTES = 805306368
LM_SHADOW_G32_BYTES = 226492416
NORM_PARAMS_FP32 = 285987
WIRE_PLUS_LM_CAP_BYTES = WIRE_BYTES_G32 + LM_SHADOW_G32_BYTES  # 1,282,203,648 B across all 277 tensors
GOODFIRE_GUARD_DIMS = (438, 1295, 221, 850)

PURE_Q_SCHEMES: tuple[tuple[str, Fraction], ...] = (
    ("3.125bpw_g128", Fraction(25, 8)),
    ("4.125bpw_g128", Fraction(33, 8)),
    ("4.500bpw_g32", Fraction(9, 2)),
    ("16.000bpw_bf16", Fraction(16, 1)),
)

HAD_16_3_STR = [
    "++++++++++++++++",
    "+-+-+-+-+-+-+-+-",
    "++--++--++--++--",
    "+--++--++--++--+",
    "++++----++++----",
    "+-+--+-++-+--+-+",
    "++----++++----++",
    "+--+-++-+--+-++-",
    "++++++++--------",
    "+++-+------+-+++",
    "++-+---+--+-+++-",
    "++---++---+++--+",
    "+-++-+---+--+-++",
    "+-+---++-+-+++--",
    "+--++-+--++--+-+",
    "+---++-+-+++--+-",
]


def _require(cond: bool, code: str, msg: str) -> None:
    """Fail-closed invariant guard avoiding bare assert statements."""
    if not cond:
        raise ValueError(f"[{code}] {msg}")


def verify_seq_bos(seq: list[int]) -> None:
    """Fail closed with ValueError if sequence lacks leading BOS=2."""
    if not seq or int(seq[0]) != GEMMA4_BOS_ID:
        raise ValueError(f"[BOS_GUARD] Missing explicit BOS={GEMMA4_BOS_ID}: prefix={seq[:1]}")


def enforce_bos_prefix(ids: list[int], bos_id: int = GEMMA4_BOS_ID) -> list[int]:
    """Prepend explicit BOS=2 and fail closed if bos_id mismatch or empty."""
    if int(bos_id) != GEMMA4_BOS_ID:
        raise ValueError(f"[BOS_ID] Expected bos_token_id={GEMMA4_BOS_ID}, got {bos_id}")
    seq = [int(bos_id)] + [int(x) for x in ids]
    verify_seq_bos(seq)
    return seq


def _sha256_file(path: Path) -> str:
    """Compute buffered SHA-256 hex digest for a file."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(8 * 1024 * 1024)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _align_up_256(val: int) -> int:
    return (val + 255) & ~255


def _atomic_write_text(path: Path, text: str) -> None:
    """Atomically flush UTF-8 LF text via sibling temp file + fsync + replace."""
    clean = text.replace("\r\n", "\n")
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    with tmp.open("w", encoding="utf-8", newline="\n") as f:
        f.write(clean)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def _write_json_strict(path: Path, obj: Any) -> None:
    """Serialize strict JSON rejecting NaN/Inf and local home-path leaks."""
    payload = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    h = str(HOME_DIR)
    if h and h != "$HOME":
        _require(h not in payload, "HOME_LEAK_JSON", f"Home prefix leaked in {path.name}")
    _atomic_write_text(path, payload)


def _load_and_verify_prereg(verify_large_blobs: bool = True) -> dict[str, Any]:
    """Load PREREG_W22_SILIGEMMA_V2.json and verify pinned architecture & anchor SHAs."""
    _require(PREREG_PATH.is_file() and ARCH_PATH.is_file(), "MISSING_DOC", "PREREG or ARCH doc missing")
    p_sha = _sha256_file(PREREG_PATH)
    a_sha = _sha256_file(ARCH_PATH)
    _require(p_sha == EXPECTED_PREREG_SHA256, "PREREG_SHA", f"prereg sha={p_sha}")
    _require(a_sha == EXPECTED_ARCH_SHA256, "ARCH_SHA", f"arch sha={a_sha}")
    prereg = json.loads(PREREG_PATH.read_text(encoding="utf-8"))
    _require(prereg.get("architecture_doc_sha256") == EXPECTED_ARCH_SHA256, "ARCH_LINK", "arch link mismatch")
    _require(prereg.get("provenance_tag") == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "PROVENANCE", "unexpected provenance_tag")

    anc = prereg["immutable_anchors"]
    v1_slgb = HOME_DIR / anc["v1_slgb_rel"]
    h1_dir = HOME_DIR / anc["h1_dir_rel"]
    base_snap = HOME_DIR / anc["base_snap_rel"]
    _require(v1_slgb.is_file(), "V1_SLGB_MISSING", "V1 .slgb missing")
    _require(v1_slgb.stat().st_size == int(anc["v1_slgb_bytes"]), "V1_SLGB_SIZE", f"size={v1_slgb.stat().st_size}")
    _require((h1_dir / "config.json").is_file() and (h1_dir / "model.safetensors").is_file(), "H1_MISSING", "H1 missing")
    _require((base_snap / "config.json").is_file(), "BASE_MISSING", "BASE missing")
    _require(_sha256_file(h1_dir / "config.json") == anc["h1_config_sha256"], "H1_CFG_SHA", "H1 config SHA mismatch")
    _require(_sha256_file(base_snap / "config.json") == anc["base_config_sha256"], "BASE_CFG_SHA", "BASE config SHA mismatch")
    if verify_large_blobs:
        _require(_sha256_file(v1_slgb) == anc["v1_slgb_sha256"], "V1_SLGB_SHA", "V1 .slgb SHA mismatch")
        _require(_sha256_file(h1_dir / "model.safetensors") == anc["h1_model_safetensors_sha256"], "H1_ST_SHA", "H1 safetensors SHA mismatch")
    return prereg


def _check_repo_hygiene(require_clean_build: bool = False) -> dict[str, Any]:
    """Enforce zero symlinks, CRLF, bare asserts, home-path/secret leaks, outer torch imports, ELF/weights/pycache."""
    slash = chr(47)
    home_pat = re.compile(r"(?:" + slash + "ho" + "me" + slash + r"|" + slash + "Us" + "ers" + slash + r")[A-Za-z0-9._-]+")
    banned_user_prefix = slash + "ho" + "me" + slash + HOME_DIR.name
    secret_pat = re.compile(r"(?:" + "hf_" + r"[A-Za-z0-9]{16,}|" + "ghp_" + r"[A-Za-z0-9]{16,})")
    checked_exts = {".py", ".c", ".cpp", ".cu", ".cuh", ".hpp", ".h", ".md", ".json", ".yml", ".yaml", ".sh"}
    weight_exts = {".slgb", ".slqi", ".safetensors", ".gguf", ".bin", ".pt", ".pth", ".onnx", ".npz", ".npy", ".so", ".o", ".a"}
    scanned: list[str] = []
    elf_cnt = 0
    wt_cnt = 0
    pycache_cnt = 0
    for p in sorted(TRACK_DIR.rglob("*")):
        rel = p.relative_to(TRACK_DIR)
        if ".git" in rel.parts:
            continue
        _require(not p.is_symlink(), "SYMLINK", f"Symlink detected: {rel.as_posix()}")
        if "__pycache__" in p.parts or p.suffix == ".pyc":
            pycache_cnt += 1
        if not p.is_file():
            continue
        if p.suffix in weight_exts:
            wt_cnt += 1
        with p.open("rb") as f:
            if f.read(4) == b"\x7fELF":
                elf_cnt += 1
        if p.suffix in checked_exts or p.name == "Makefile":
            raw = p.read_bytes()
            _require(b"\r" not in raw, "CRLF", f"CRLF in {rel.as_posix()}")
            txt = raw.decode("utf-8")
            _require(banned_user_prefix not in txt, "HOME_LEAK", f"Home prefix in {rel.as_posix()}")
            _require(home_pat.search(txt) is None, "HOME_LEAK_GEN", f"Generic home path in {rel.as_posix()}")
            _require(secret_pat.search(txt) is None, "SECRET_LEAK", f"Secret pattern in {rel.as_posix()}")
            if p.suffix == ".py":
                tree = ast.parse(txt, filename=rel.as_posix())
                for node in ast.walk(tree):
                    _require(not isinstance(node, ast.Assert), "BARE_ASSERT", f"Bare assert in {rel.as_posix()}")
                for stmt in tree.body:
                    if isinstance(stmt, ast.Import):
                        for al in stmt.names:
                            _require(al.name.split(".")[0] != "torch", "OUTER_TORCH", f"Top-level import torch in {rel.as_posix()}")
                    elif isinstance(stmt, ast.ImportFrom):
                        mod = (stmt.module or "").split(".")[0]
                        _require(mod != "torch", "OUTER_TORCH", f"Top-level from torch import in {rel.as_posix()}")
            scanned.append(rel.as_posix())
    _require(elf_cnt == 0 and wt_cnt == 0, "ARTIFACT_LEAK", f"ELF={elf_cnt} WEIGHTS={wt_cnt}")
    if require_clean_build:
        _require(pycache_cnt == 0, "PYCACHE_LEAK", f"PYCACHE={pycache_cnt}")
    return {"scanned": scanned, "elf_count": elf_cnt, "weights_count": wt_cnt, "pycache_count": pycache_cnt}


def _audit_python_ast_scopes(py_files: list[Path]) -> dict[str, Any]:
    """Kaizen #32: verify zero undefined symbol loads across ALL Python AST scopes before touching GPU."""
    builtin_names = set(dir(builtins)) | {"__name__", "__file__", "__doc__", "__package__", "__spec__", "__cached__"}
    total_scopes = 0

    def _collect_target_names(node: ast.AST, dst: set[str]) -> None:
        if isinstance(node, ast.Name):
            dst.add(node.id)
        elif isinstance(node, (ast.Tuple, ast.List)):
            for elt in node.elts:
                _collect_target_names(elt, dst)
        elif isinstance(node, ast.Starred):
            _collect_target_names(node.value, dst)

    def _collect_local_bindings(stmts: list[ast.stmt]) -> tuple[set[str], set[str]]:
        bound: set[str] = set()
        globals_decl: set[str] = set()
        for st in stmts:
            for node in ast.walk(st):
                if node is not st and isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
                    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                        bound.add(node.name)
                    continue
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    bound.add(node.name)
                elif isinstance(node, ast.Import):
                    for al in node.names:
                        bound.add(al.asname or al.name.split(".")[0])
                elif isinstance(node, ast.ImportFrom):
                    for al in node.names:
                        if al.name != "*":
                            bound.add(al.asname or al.name)
                elif isinstance(node, ast.Assign):
                    for t in node.targets:
                        _collect_target_names(t, bound)
                elif isinstance(node, (ast.AugAssign, ast.AnnAssign)):
                    _collect_target_names(node.target, bound)
                elif isinstance(node, (ast.For, ast.AsyncFor)):
                    _collect_target_names(node.target, bound)
                elif isinstance(node, (ast.With, ast.AsyncWith)):
                    for item in node.items:
                        if item.optional_vars is not None:
                            _collect_target_names(item.optional_vars, bound)
                elif isinstance(node, ast.ExceptHandler) and node.name:
                    bound.add(node.name)
                elif isinstance(node, ast.NamedExpr):
                    bound.add(node.target.id)
                elif isinstance(node, ast.Global):
                    globals_decl.update(node.names)
        return bound - globals_decl, globals_decl

    def _collect_block_shallow_loads_and_recurse(stmts: list[ast.stmt], env: set[str], fpath: str) -> None:
        nonlocal total_scopes
        total_scopes += 1
        local_bound, _ = _collect_local_bindings(stmts)
        cur_env = env | local_bound

        def _visit_expr(node: ast.AST, e: set[str]) -> None:
            nonlocal total_scopes
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for dec in node.decorator_list:
                    _visit_expr(dec, e)
                for df in node.args.defaults:
                    _visit_expr(df, e)
                for df in node.args.kw_defaults:
                    if df is not None:
                        _visit_expr(df, e)
                fn_args = (
                    [a.arg for a in node.args.posonlyargs]
                    + [a.arg for a in node.args.args]
                    + [a.arg for a in node.args.kwonlyargs]
                )
                if node.args.vararg is not None:
                    fn_args.append(node.args.vararg.arg)
                if node.args.kwarg is not None:
                    fn_args.append(node.args.kwarg.arg)
                _collect_block_shallow_loads_and_recurse(node.body, e | set(fn_args), fpath)
                return
            if isinstance(node, ast.ClassDef):
                for dec in node.decorator_list:
                    _visit_expr(dec, e)
                for b in node.bases:
                    _visit_expr(b, e)
                for kw in node.keywords:
                    _visit_expr(kw.value, e)
                _collect_block_shallow_loads_and_recurse(node.body, e, fpath)
                return
            if isinstance(node, ast.Lambda):
                for df in node.args.defaults:
                    _visit_expr(df, e)
                for df in node.args.kw_defaults:
                    if df is not None:
                        _visit_expr(df, e)
                lam_args = (
                    [a.arg for a in node.args.posonlyargs]
                    + [a.arg for a in node.args.args]
                    + [a.arg for a in node.args.kwonlyargs]
                )
                if node.args.vararg is not None:
                    lam_args.append(node.args.vararg.arg)
                if node.args.kwarg is not None:
                    lam_args.append(node.args.kwarg.arg)
                total_scopes += 1
                _visit_expr(node.body, e | set(lam_args))
                return
            if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
                total_scopes += 1
                comp_env = set(e)
                for gen in node.generators:
                    _visit_expr(gen.iter, comp_env)
                    _collect_target_names(gen.target, comp_env)
                    for cond in gen.ifs:
                        _visit_expr(cond, comp_env)
                if isinstance(node, ast.DictComp):
                    _visit_expr(node.key, comp_env)
                    _visit_expr(node.value, comp_env)
                else:
                    _visit_expr(node.elt, comp_env)
                return
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
                _require(node.id in e, "AST_UNDEF", f"Undefined symbol '{node.id}' in {fpath}:{node.lineno}")
            for ch in ast.iter_child_nodes(node):
                if isinstance(node, ast.AnnAssign) and ch is node.annotation:
                    continue
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and ch in (node.returns,):
                    continue
                _visit_expr(ch, e)

        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                _visit_expr(st, cur_env)
            elif not isinstance(st, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal)):
                for ch in ast.iter_child_nodes(st):
                    if isinstance(st, ast.AnnAssign) and ch is st.annotation:
                        continue
                    _visit_expr(ch, cur_env)

    for pf in py_files:
        tree = ast.parse(pf.read_text(encoding="utf-8"), filename=pf.name)
        _collect_block_shallow_loads_and_recurse(tree.body, builtin_names, pf.name)
    return {"files_checked": len(py_files), "scopes_checked": total_scopes}


def _check_pure_q_hadamard_and_pareto() -> dict[str, Any]:
    """Exact Fraction(p, q) verification for Block-H4, Sylvester H_16 & Sloane Had.16.3."""
    h4 = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    bh4 = [[Fraction(0) for _ in range(16)] for _ in range(16)]
    for b in range(4):
        for r in range(4):
            for c in range(4):
                bh4[b * 4 + r][b * 4 + c] = Fraction(h4[r][c] * 2)
    syl = [[Fraction(1)]]
    for _ in range(4):
        n = len(syl)
        nxt = [[Fraction(0) for _ in range(2 * n)] for _ in range(2 * n)]
        for r in range(n):
            for c in range(n):
                v = syl[r][c]
                nxt[r][c] = v
                nxt[r][c + n] = v
                nxt[r + n][c] = v
                nxt[r + n][c + n] = -v
        syl = nxt
    slo = [[Fraction(1 if ch == "+" else -1) for ch in row] for row in HAD_16_3_STR]
    mats = {"block_h4_2x": bh4, "sylvester_h16": syl, "sloane_had16_3": slo}
    for nm, mat in mats.items():
        _require(len(mat) == 16 and all(len(r) == 16 for r in mat), "PUREQ_SHAPE", f"{nm} bad shape")
        for i in range(16):
            for j in range(16):
                dot = sum(mat[i][k] * mat[j][k] for k in range(16))
                exp = Fraction(16) if i == j else Fraction(0)
                _require(dot == exp, "PUREQ_ORTH", f"{nm} dot({i},{j})={dot} != {exp}")
    return {"orth_checks_passed": 3, "total_checks": 3}


def _solve_pure_q_pareto_15550(tensor_records: list[dict[str, Any]], cap_bytes: int) -> dict[str, Any]:
    """Deterministic Pure-Q (#15550) Lagrangian allocator over measured {3.125, 4.125, 4.500, 16.000} bpw schemes."""
    items: list[tuple[str, Fraction, list[tuple[str, Fraction, Fraction, Fraction]]]] = []
    base_bytes_tot = Fraction(0)
    base_sse_tot = Fraction(0)
    tot_w = Fraction(0)
    for rec in tensor_records:
        n_w = int(rec["n_weights"])
        mse_map = rec["mse_by_scheme"]
        base_mse = Fraction(max(1, round(float(mse_map["4.500bpw_g32"]) * 1.0e14)), 10**14)
        base_bytes_tot += Fraction(n_w, 8) * Fraction(9, 2)
        base_sse_tot += base_mse * Fraction(n_w)
        tot_w += Fraction(n_w)
        opts: list[tuple[str, Fraction, Fraction, Fraction]] = []
        for s_name, bpw in PURE_Q_SCHEMES:
            bytes_opt = Fraction(n_w, 8) * bpw
            mse_s = Fraction(max(1, round(float(mse_map[s_name]) * 1.0e14)), 10**14)
            err_opt = mse_s * Fraction(n_w)
            opts.append((s_name, bpw, bytes_opt, err_opt))
        items.append((rec["name"], Fraction(n_w), opts))

    cap_q = Fraction(int(cap_bytes), 1)

    def eval_lambda(lam: Fraction) -> tuple[Fraction, Fraction, list[tuple[str, str, Fraction, Fraction]]]:
        tot_b = Fraction(0)
        tot_e = Fraction(0)
        chosen: list[tuple[str, str, Fraction, Fraction]] = []
        for nm, _nw, opts in items:
            best = min(opts, key=lambda o: (o[3] + lam * o[2], o[2]))
            tot_b += best[2]
            tot_e += best[3]
            chosen.append((nm, best[0], best[2], best[3]))
        return tot_b, tot_e, chosen

    lo = Fraction(0)
    hi = Fraction(1)
    while eval_lambda(hi)[0] > cap_q:
        hi *= 2
    for _ in range(56):
        mid = (lo + hi) / 2
        b_mid, _, _ = eval_lambda(mid)
        if b_mid <= cap_q:
            hi = mid
        else:
            lo = mid
    tot_b, tot_e, chosen = eval_lambda(hi)
    # Deterministic MCKP residual fill: upgrade highest-benefit items while staying within exact cap_q
    chosen_idx: list[int] = []
    for item_i, (_nm, _nw, opts) in enumerate(items):
        cur_name = chosen[item_i][1]
        cur_k = next(k for k, o in enumerate(opts) if o[0] == cur_name)
        chosen_idx.append(cur_k)
    while True:
        rem_b = cap_q - tot_b
        best_upg: tuple[Fraction, int, int, Fraction, Fraction] | None = None
        for item_i, (_nm, _nw, opts) in enumerate(items):
            cur_o = opts[chosen_idx[item_i]]
            for k, nxt_o in enumerate(opts):
                db = nxt_o[2] - cur_o[2]
                de = cur_o[3] - nxt_o[3]
                if db > 0 and db <= rem_b and de > 0:
                    gain = de / db
                    if best_upg is None or gain > best_upg[0]:
                        best_upg = (gain, item_i, k, db, de)
        if best_upg is None:
            break
        _, up_i, up_k, db, de = best_upg
        chosen_idx[up_i] = up_k
        chosen[up_i] = (items[up_i][0], items[up_i][2][up_k][0], items[up_i][2][up_k][2], items[up_i][2][up_k][3])
        tot_b += db
        tot_e -= de

    counts = {s_name: sum(1 for _, sn, _, _ in chosen if sn == s_name) for s_name, _ in PURE_Q_SCHEMES}
    counts["total"] = len(chosen)
    eff_bpw = float((tot_b * 8) / tot_w)
    mse_delta_pct = float(((tot_e - base_sse_tot) / base_sse_tot) * 100)
    return {
        "pure_q_exact": True,
        "schemes": [s_name for s_name, _ in PURE_Q_SCHEMES],
        "cap_bytes": int(cap_bytes),
        "baseline_bytes": int(base_bytes_tot),
        "allocated_bytes": int(tot_b),
        "within_cap": bool(tot_b <= cap_q),
        "effective_bpw": eff_bpw,
        "base_mse_sum": float(base_sse_tot / tot_w),
        "pareto_mse_sum": float(tot_e / tot_w),
        "mse_delta_pct": mse_delta_pct,
        "tensor_counts": counts,
    }


def _eval_expr_trees(nums: tuple[int, ...], rng: random.Random) -> tuple[int, str] | None:
    ops = ("+", "-", "*", "/")
    cands: list[tuple[int, str]] = []

    def _ap(x: Fraction, op: str, y: Fraction) -> Fraction | None:
        if op == "+":
            return x + y
        if op == "-":
            return x - y
        if op == "*":
            return x * y
        return None if y == 0 else (x / y)

    for perm in itertools.permutations(nums):
        a, b, c, d = (Fraction(x) for x in perm)
        sa, sb, sc, sd = (str(x) for x in perm)
        for o1, o2, o3 in itertools.product(ops, repeat=3):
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
    return cands[rng.randrange(len(cands))] if cands else None


def _build_disjoint_countdown_splits(n_train: int, n_test: int, seed_train: int, seed_test: int) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    splits: list[list[dict[str, Any]]] = [[], []]
    used_global: set[tuple[int, ...]] = set()
    for s_idx, (seed, target_n) in enumerate(((seed_train, n_train), (seed_test, n_test))):
        rng = random.Random(int(seed))
        while len(splits[s_idx]) < target_n:
            nums = (rng.randint(2, 13), rng.randint(2, 19), rng.randint(5, 25), rng.randint(10, 75))
            key = tuple(sorted(nums))
            if key in used_global:
                continue
            sol = _eval_expr_trees(nums, rng)
            if sol is None:
                continue
            target, expr = sol
            used_global.add(key)
            prompt = f"Using numbers {list(nums)} at most once with + - * /, reach {target}. Expression:"
            comp = f" {expr} = {target}"
            splits[s_idx].append({"nums": list(nums), "target": int(target), "prompt": prompt, "completion": comp})
    return splits[0], splits[1]


def _verify_dataset_anchors_pure_cpu(prereg: dict[str, Any]) -> dict[str, Path]:
    """Locate & SHA-256 verify cached WT2 and GSM8K parquet splits using stdlib only."""
    hub_dir = Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))) / "hub"
    wt2_val_p = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/validation-*.parquet"))
    wt2_tst_p = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/test-*.parquet"))
    gsm_trn_p = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/train-*.parquet"))
    gsm_tst_p = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/test-*.parquet"))
    _require(bool(wt2_val_p and wt2_tst_p and gsm_trn_p and gsm_tst_p), "DATASETS_MISSING", "Parquet files missing")
    da = prereg["dataset_anchors"]
    _require(_sha256_file(wt2_val_p[0]) == da["wt2_val_sha256"], "WT2_VAL_SHA", "mismatch")
    _require(_sha256_file(wt2_tst_p[0]) == da["wt2_test_sha256"], "WT2_TEST_SHA", "mismatch")
    _require(_sha256_file(gsm_trn_p[0]) == da["gsm8k_train_sha256"], "GSM_TRN_SHA", "mismatch")
    _require(_sha256_file(gsm_tst_p[0]) == da["gsm8k_test_sha256"], "GSM_TST_SHA", "mismatch")
    return {"wt2_val": wt2_val_p[0], "wt2_test": wt2_tst_p[0], "gsm_train": gsm_trn_p[0], "gsm_test": gsm_tst_p[0]}


def _load_and_verify_datasets(prereg: dict[str, Any], load_parquets: bool = True) -> dict[str, Any]:
    """Verify dataset SHAs, optionally parse WT2/GSM8K parquets, and build disjoint Countdown cal/test splits."""
    paths = _verify_dataset_anchors_pure_cpu(prereg)
    da = prereg["dataset_anchors"]
    cd_train, cd_test = _build_disjoint_countdown_splits(
        int(da["cd_train_n"]), int(da["cd_test_n"]), int(da["cd_train_seed"]), int(da["cd_test_seed"])
    )
    _require(len(cd_train) == int(da["cd_train_n"]) and len(cd_test) == int(da["cd_test_n"]), "CD_LEN", "Countdown split length mismatch")
    _require(
        not ({tuple(sorted(x["nums"])) for x in cd_train} & {tuple(sorted(x["nums"])) for x in cd_test}),
        "CD_OVERLAP",
        "Countdown train/test number-set overlap",
    )
    _require(
        not ({x["prompt"] for x in cd_train} & {x["prompt"] for x in cd_test}),
        "CD_PROMPT_OVERLAP",
        "Countdown train/test prompt overlap",
    )
    if not load_parquets:
        return {"cd_train": cd_train, "cd_test": cd_test, "sha_verified": True}

    import pyarrow.parquet as pq

    wt2_val_texts = [str(x) for x in pq.read_table(paths["wt2_val"])["text"].to_pylist() if len(str(x).strip()) > 60]
    wt2_tst_texts = [str(x) for x in pq.read_table(paths["wt2_test"])["text"].to_pylist() if len(str(x).strip()) > 60]
    _require(not (set(wt2_val_texts) & set(wt2_tst_texts)), "WT2_TEXT_OVERLAP", "WT2 val/test text overlap")

    def _parse_gsm(tab: Any, lim: int) -> list[dict[str, str]]:
        out: list[dict[str, str]] = []
        for q, a in zip(tab["question"].to_pylist(), tab["answer"].to_pylist()):
            prompt = f"Question: {str(q).strip()}\nAnswer:"
            comp = f" {str(a).strip()}"
            out.append({"prompt": prompt, "completion": comp})
            if len(out) >= lim:
                break
        return out

    gsm_train = _parse_gsm(pq.read_table(paths["gsm_train"]), int(da["gsm_train_n"]))
    gsm_test = _parse_gsm(pq.read_table(paths["gsm_test"]), int(da["gsm_test_n"]))
    _require(len(gsm_train) == int(da["gsm_train_n"]) and len(gsm_test) == int(da["gsm_test_n"]), "GSM_LEN", "GSM8K split length mismatch")
    _require(not ({x["prompt"] for x in gsm_train} & {x["prompt"] for x in gsm_test}), "GSM_OVERLAP", "GSM8K train/test overlap")

    return {
        "wt2_val_texts": wt2_val_texts,
        "wt2_tst_texts": wt2_tst_texts,
        "gsm_train": gsm_train,
        "gsm_test": gsm_test,
        "cd_train": cd_train,
        "cd_test": cd_test,
        "sha_verified": True,
    }


def _check_gemma4_tokenizer_bos_guard(tok_dir: Path) -> Any:
    """Enforce explicit Gemma4Tokenizer bos_token_id=2 contract plus negative ValueError check."""
    from transformers import AutoTokenizer

    tok = AutoTokenizer.from_pretrained(str(tok_dir), local_files_only=True)
    bos_val = getattr(tok, "bos_token_id", None)
    _require(isinstance(bos_val, int) and bos_val == GEMMA4_BOS_ID, "TOK_BOS_ID", f"Gemma4Tokenizer bos_token_id={bos_val} != {GEMMA4_BOS_ID}")

    def encode_bos_strict(text: str) -> list[int]:
        ids = [int(x) for x in tok(text, add_special_tokens=False)["input_ids"]]
        return enforce_bos_prefix(ids, bos_id=int(bos_val))

    sample = encode_bos_strict("Hello SiliGemma V2")
    verify_seq_bos(sample)
    neg_raised = False
    try:
        verify_seq_bos(sample[1:] if len(sample) > 1 else [107, 108])
    except ValueError:
        neg_raised = True
    _require(neg_raised, "BOS_NEG_GUARD", "verify_seq_bos did not raise ValueError without BOS=2")
    return tok


def _parse_sass_metrics_text(res_txt: str, sass_txt: str, label: str) -> dict[str, int]:
    """Parse cuobjdump -res-usage and -sass output fail-closed without unguarded max()."""
    regs = [int(m.group(1)) for m in re.finditer(r"REG:(\d+)", res_txt)]
    stacks = [int(m.group(1)) for m in re.finditer(r"STACK:(\d+)", res_txt)]
    locs = [int(m.group(1)) for m in re.finditer(r"LOCAL:(\d+)", res_txt)]
    ldl_stl = len(re.findall(r"\b(?:LDL|STL)\b", sass_txt))
    max_regs = max(regs, default=999)
    max_stack = max(stacks, default=-1)
    max_local = max(locs, default=-1)
    _require(
        len(regs) >= 30
        and len(stacks) == len(regs)
        and len(locs) == len(regs)
        and max_regs <= 48
        and max_stack == 0
        and max_local == 0
        and ldl_stl == 0,
        f"SASS_GATE_{label}",
        f"kernels={len(regs)} stacks={len(stacks)} locs={len(locs)} regs={max_regs} stack={max_stack} loc={max_local} ldl_stl={ldl_stl}",
    )
    return {"kernels": len(regs), "max_regs": max_regs, "max_stack": max_stack, "max_local": max_local, "ldl_stl": ldl_stl}


def _parse_audit_sass_and_build(rebuild: bool = False) -> dict[str, Any]:
    """Build (if needed) and inspect cuobjdump -res-usage + -sass across BOTH bench binary and shared .so."""
    env = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}
    if "/opt/cuda/bin" not in env.get("PATH", "").split(":") and Path("/opt/cuda/bin/nvcc").exists():
        env["PATH"] = "/opt/cuda/bin:" + env.get("PATH", "")
    if rebuild:
        r0 = subprocess.run(["make", "-B", "test-cpu", "kernel-so"], cwd=str(TRACK_DIR), env=env, text=True, capture_output=True, check=False)
        _require(r0.returncode == 0 and "CPU_SELFTEST_PASS" in r0.stdout, "MAKE_TEST_CPU", (r0.stdout + r0.stderr)[-1500:])
    r1 = subprocess.run(["make", "audit-sass"], cwd=str(TRACK_DIR), env=env, text=True, capture_output=True, check=False)
    _require(r1.returncode == 0, "MAKE_AUDIT_SASS", (r1.stdout + r1.stderr)[-1500:])

    b_stat = _parse_sass_metrics_text(
        (BUILD_DIR / "res_usage.txt").read_text(encoding="utf-8"),
        (BUILD_DIR / "sass.txt").read_text(encoding="utf-8", errors="replace"),
        "BENCH",
    )
    s_stat = _parse_sass_metrics_text(
        (BUILD_DIR / "so_res_usage.txt").read_text(encoding="utf-8"),
        (BUILD_DIR / "so_sass.txt").read_text(encoding="utf-8", errors="replace"),
        "SO",
    )
    return {
        "kernels": b_stat["kernels"],
        "so_kernels": s_stat["kernels"],
        "max_regs": max(b_stat["max_regs"], s_stat["max_regs"]),
        "so_max_regs": s_stat["max_regs"],
        "max_stack_bytes": max(b_stat["max_stack"], s_stat["max_stack"]),
        "max_local_bytes": max(b_stat["max_local"], s_stat["max_local"]),
        "sass_ldl_stl": b_stat["ldl_stl"] + s_stat["ldl_stl"],
    }


def _paired_bootstrap_and_perm(a_arr: list[float], b_arr: list[float], n_boot: int = 10000, seed: int = 1753) -> dict[str, Any]:
    """Deterministic paired bootstrap (95% CI + p) and two-sided sign-flip permutation p-value."""
    import numpy as np

    a = np.asarray(a_arr, dtype=np.float64)
    b = np.asarray(b_arr, dtype=np.float64)
    _require(a.shape == b.shape and a.ndim == 1 and a.size > 0, "STATS_SHAPE", "Invalid paired arrays")
    diffs = b - a
    obs = float(np.mean(diffs))
    rng = np.random.default_rng(int(seed))
    n = int(diffs.size)
    idx = rng.integers(0, n, size=(int(n_boot), n))
    boot_means = diffs[idx].mean(axis=1)
    ci_lo = float(np.percentile(boot_means, 2.5))
    ci_hi = float(np.percentile(boot_means, 97.5))
    if obs < 0.0:
        boot_p = float(2.0 * min(np.mean(boot_means >= 0.0), np.mean(boot_means <= 0.0)))
    elif obs > 0.0:
        boot_p = float(2.0 * min(np.mean(boot_means <= 0.0), np.mean(boot_means >= 0.0)))
    else:
        boot_p = 1.0
    boot_p = min(1.0, max(boot_p, 1.0 / float(n_boot)))

    signs = rng.choice([-1.0, 1.0], size=(int(n_boot), n))
    perm_means = (signs * diffs[None, :]).mean(axis=1)
    perm_p = float((np.sum(np.abs(perm_means) >= abs(obs)) + 1.0) / (float(n_boot) + 1.0))
    return {
        "n": n,
        "mean_baseline": float(np.mean(a)),
        "mean_candidate": float(np.mean(b)),
        "mean_delta": obs,
        "ci95": [ci_lo, ci_hi],
        "boot_p": boot_p,
        "perm_p": perm_p,
    }


def _dry_run_mock_verdict_and_report() -> dict[str, Any]:
    """Kaizen #32: CPU mock verdict & _build_report_md() schema dry-run exercising real serializer without GPU."""
    arm_template = {
        "toks": 160.0,
        "ms": 6.25,
        "nvml_avg_power_w": 95.0,
        "energy_j_per_tok": 0.59,
        "energy_tok_per_j": 1.69,
        "energy_wh_run": 0.04,
        "peak_temp_c": 61.0,
        "nvml_hz": 100.0,
        "mean_k": 1.0,
        "nvml_samples": 150,
    }
    mock_arms = {
        "b1_k1_g32_t128": dict(arm_template),
        "b1_k1_bf16_t128": dict(arm_template, toks=125.0, ms=8.0),
        "b1_k2_g32_t128": dict(arm_template, toks=122.0, ms=8.2, mean_k=2.0),
        "b1_adaptive_live": dict(arm_template, toks=146.0, ms=6.85, mean_k=1.35),
        "b16_k1_g32_t128": dict(arm_template, toks=1000.0, ms=16.0),
        "b16_k1_bf16_t128": dict(arm_template, toks=820.0, ms=19.5),
        "b16_k2_g32_t128": dict(arm_template, toks=770.0, ms=20.8, mean_k=2.0),
    }
    st_mock = {"n": 16, "mean_baseline": 3.5, "mean_candidate": 3.4, "mean_delta": -0.1, "ci95": [-0.2, 0.0], "boot_p": 0.01, "perm_p": 0.01}
    mock_v = {
        "track": "S187",
        "experiment_id": "EXP-Q87",
        "model": "SiliGemma V2",
        "verdict": "PASS",
        "provenance_tag": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "energy_disclaimer": "UNCONTROLLED_LAPTOP_NOT_CLAIMED: RTX 3080 Laptop thermal/power cap unconstrained; NVML 100 Hz readings are empirical observations rather than controlled power-efficiency claims.",
        "upload_authorized": False,
        "prereg_sha256": EXPECTED_PREREG_SHA256,
        "arch_sha256": EXPECTED_ARCH_SHA256,
        "v1_slgb_sha256": "0" * 64,
        "v1_slgb_bytes": 2094062080,
        "h1_config_sha256": "0" * 64,
        "h1_model_safetensors_sha256": "0" * 64,
        "base_config_sha256": "0" * 64,
        "dataset_anchors": {
            "wt2_val_chunks": 8, "wt2_test_chunks": 16, "chunk_len": 256,
            "cd_train_n": 64, "cd_test_n": 128, "cd_train_seed": 175301, "cd_test_seed": 175302,
            "gsm_train_n": 64, "gsm_test_n": 128,
        },
        "v1_baseline": {"b1_k1_toks": 136.215, "b1_k1_ms": 7.34131, "b1_k2_toks": 107.839, "b1_k2_ms": 9.27309, "b16_k1_toks": 883.449, "b16_k1_ms": 18.1108, "b16_k2_toks": 709.228, "b16_k2_ms": 22.5597, "arena_128k_vram_mib": 2194.94},
        "sass_ptx_audit": {"kernels": 47, "so_kernels": 47, "max_regs": 48, "so_max_regs": 48, "max_stack_bytes": 0, "max_local_bytes": 0, "sass_ldl_stl": 0},
        "selftest_gpu": {"secded_sec_check": "3/3", "ecc_sec_check": "1/1", "secded_ded_check": "3/3", "iris_poison_check": "1/1", "max_ulp": 0},
        "pillar1_runtime": {
            "b1_k1_g32_t128_toks": 160.0, "b1_k1_g32_t128_ms": 6.25, "b1_k1_g32_adv_toks": 159.0,
            "b1_k2_g32_t128_toks": 122.0, "b1_k2_g32_t128_ms": 8.20, "b1_k3_g32_t128_toks": 100.0,
            "b1_adaptive_toks": 146.0, "b1_adaptive_ms": 6.85, "b1_adaptive_mean_k": 1.35,
            "b16_k1_g32_t128_toks": 1000.0, "b16_k1_g32_t128_ms": 16.0,
            "b16_k2_g32_t128_toks": 770.0, "b16_k2_g32_t128_ms": 20.8,
            "dynamic_vram_delta_bytes_1k": 0, "p5_128k_off_bytes": ARENA_P5_128K_BF16_BYTES, "p5_128k_off_verified": True,
            "exact_128k_alloc_bytes": 2259499660, "exact_128k_alloc_mib": 2154.83,
            "arena_128k_layout_with_ecc72_bytes": ARENA_128K_LAYOUT_WITH_ECC72_BYTES, "arena_128k_layout_with_ecc72_mib": 2158.80,
            "arena_vs_live_malloc_delta_bytes": 4161140, "arena_vs_live_malloc_delta_mib": 3.97,
            "device_mem_info_128k_mib": 2280.0, "arena_128k_vram_mib": 2154.83,
            "secded_sec_cnt": 0, "secded_ded_cnt": 0, "iris_poisoned": 0,
            "iris_live_verified": True, "iris_check_arms_passed": 29, "iris_check_arms_total": 29, "iris_golden_check": "1/1",
            "ple_dma_stall_pct": 0.1, "woodbury_overhead_pct": 0.5, "rho_cuda": 0.12, "u4_loaded": True,
        },
        "nvml_energy": {"arms": mock_arms},
        "logit_parity": {
            "b1_k1": {"max_abs_err": 1e-4, "top1_str": "6/6"},
            "b1_k2_loopcd": {"max_abs_err": 1e-4, "top1_str": "6/6", "max_abs_delta_vs_k1": 0.05},
            "b1_k3_dgs": {"max_abs_err": 1e-4, "top1_str": "6/6"},
            "b16_k1": {"max_abs_err": 1e-4, "top1_str": "48/48"},
        },
        "pillar2_recurrent": {
            "goodfire_guard_dims": list(GOODFIRE_GUARD_DIMS),
            "goodfire_outlier_dims_top8": [{"dim": d, "absmax": 100.0 - i * 10.0} for i, d in enumerate(GOODFIRE_GUARD_DIMS)],
            "u4_loopcd_cal": {"loopcd_w_opt": -0.20},
            "adaptive_thresholds": {"tau_sr": 0.25, "tau_cos": 0.90},
            "heldout_metrics": {
                "nll_weighting": "uniform_token_weighted",
                "k1": {"wt2_test_nll": 3.5, "cd_test_nll": 1.0, "gsm_test_nll": 2.0},
                "k2_raw": {"wt2_test_nll": 3.45, "cd_test_nll": 0.98, "gsm_test_nll": 1.98},
                "k2_u4": {"wt2_test_nll": 3.42, "cd_test_nll": 0.97, "gsm_test_nll": 1.96},
                "k2_u4_loopcd": {"wt2_test_nll": 3.40, "cd_test_nll": 0.95, "gsm_test_nll": 1.95},
                "adaptive_k12": {"wt2_test_nll": 3.42, "cd_test_nll": 0.96, "gsm_test_nll": 1.97, "mean_k": 1.35},
                "k3_dgs_qr": {"wt2_test_nll": 3.39, "cd_test_nll": 0.94, "gsm_test_nll": 1.94},
            },
            "paired_stats": {"wt2_test_k1_vs_k2_loopcd": st_mock, "cd_test_k1_vs_k2_loopcd": st_mock, "gsm_test_k1_vs_k2_loopcd": st_mock},
            "k3_double_gs_qr": {
                "gamma_k3": GAMMA_K3,
                "sgs_leak_max": 1e-4, "dgs_leak_max": 1e-7,
                "rho_raw_batch_median_max": 0.85, "rho_raw_token_max": 1.50,
                "rho_damped_batch_median_max": 0.25, "rho_damped_token_max": 0.45,
            },
        },
        "pillar3_hadamard_ablation": {
            "pure_q_orth_checks": "3/3",
            "tensors_evaluated": 277,
            "sloane_beats_block_h4_all3": False,
            "sylvester_beats_block_h4_all3": True,
            "repack_triggered": False,
            "pack_time_s": 0.0,
            "repack_scope_note": "immutable Block-H4 artifact",
            "pareto_15550": {"effective_bpw": 4.49, "allocated_bytes": 1280000000, "cap_bytes": WIRE_PLUS_LM_CAP_BYTES, "mse_delta_pct": 0.0, "within_cap": True, "tensor_counts": {"total": 277}},
            "weight_277_stats": {
                "block_h4": {"sqnr_db": 22.0, "linf": 0.1},
                "sylvester_h16": {"sqnr_db": 22.5, "linf": 0.08},
                "sloane_had16_3": {"sqnr_db": 22.4, "linf": 0.09},
            },
            "live_heldout_eval": {
                "block_h4": {"wt2_test_ppl": 300.0, "cd_test_nll": 1.0, "gsm_test_nll": 2.0},
                "sylvester_h16": {"wt2_test_ppl": 290.0, "cd_test_nll": 0.95, "gsm_test_nll": 1.95},
                "sloane_had16_3": {"wt2_test_ppl": 292.0, "cd_test_nll": 0.96, "gsm_test_nll": 1.96},
            },
        },
        "kill_gates": {"mock": True},
    }
    prereg_mock = json.loads(PREREG_PATH.read_text(encoding="utf-8"))
    mock_v["v1_slgb_sha256"] = prereg_mock["immutable_anchors"]["v1_slgb_sha256"]
    mock_v["kill_gates"] = _compute_kill_gates(mock_v, prereg_mock, live_v1_slgb_sha=mock_v["v1_slgb_sha256"])
    _require(all(mock_v["kill_gates"].values()), "DRY_RUN_GATES", f"Mock gates failed: {mock_v['kill_gates']}")
    txt = _build_report_md(mock_v)
    js = json.dumps(mock_v, sort_keys=True, allow_nan=False)
    _require("UNCONTROLLED_LAPTOP_NOT_CLAIMED" in txt and "160.00" in txt and len(js) > 100, "DRY_RUN_FAIL", "Mock report dry run invalid")
    return {"report_bytes": len(txt), "json_bytes": len(js), "mock_gates": len(mock_v["kill_gates"])}


def _cpu_selftest_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    """Run deterministic offline CPU selftest + Kaizen #32 AST & mock dry-run preflight (3x -I bit-identical)."""
    hygiene = _check_repo_hygiene(require_clean_build=False)
    ast_res = _audit_python_ast_scopes([TRACK_DIR / "verify_s187_siligemma_v2.py", TRACK_DIR / "test_s187_cpu.py"])
    dry_run = _dry_run_mock_verdict_and_report()
    pq = _check_pure_q_hadamard_and_pareto()
    ds = _load_and_verify_datasets(prereg, load_parquets=False)
    sass = _parse_audit_sass_and_build(rebuild=True)
    r_test = subprocess.run(["timeout", "-k", "5", "60", str(BUILD_DIR / "siligemma_v2_bench"), "--cpu-selftest"],
                            capture_output=True, text=True, check=False)
    _require(r_test.returncode == 0 and "CPU_SELFTEST_PASS" in r_test.stdout, "CPP_CPU_SELFTEST", r_test.stderr)
    r_cpu = subprocess.run([sys.executable, "-I", "-B", str(TRACK_DIR / "test_s187_cpu.py")],
                           capture_output=True, text=True, check=False)
    _require(r_cpu.returncode == 0 and "S187_CPU_TESTS_PASS" in r_cpu.stdout, "PY_CPU_SELFTEST", r_cpu.stdout + r_cpu.stderr)
    return {
        "mode": "cpu-selftest",
        "status": "PASS",
        "prereg_sha256": EXPECTED_PREREG_SHA256,
        "arch_sha256": EXPECTED_ARCH_SHA256,
        "hygiene_scanned_count": len(hygiene["scanned"]),
        "ast_audit": ast_res,
        "mock_dry_run": dry_run,
        "pure_q": pq,
        "datasets_sha_verified": bool(ds["sha_verified"]),
        "dataset_sizes": {"cd_train": len(ds["cd_train"]), "cd_test": len(ds["cd_test"])},
        "sass": sass,
        "cpp_selftest": "PASS",
    }


def _torch_selftest_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    """Run pre-run GPU smoke: CUDA selftest, BOS=2 guard, tiny-4L Gemma4, and 1-chunk real K=1/2/3 check."""
    import torch
    from transformers import AutoConfig
    from transformers.models.gemma4 import Gemma4ForCausalLM

    _require(torch.cuda.is_available(), "NO_CUDA", "CUDA unavailable")
    sass = _parse_audit_sass_and_build(rebuild=not (BUILD_DIR / "siligemma_v2_bench").is_file())
    bench_bin = str(BUILD_DIR / "siligemma_v2_bench")
    v1_slgb = HOME_DIR / prereg["immutable_anchors"]["v1_slgb_rel"]
    base_snap = HOME_DIR / prereg["immutable_anchors"]["base_snap_rel"]
    h1_dir = HOME_DIR / prereg["immutable_anchors"]["h1_dir_rel"]

    tok_base = _check_gemma4_tokenizer_bos_guard(base_snap)
    _ = _check_gemma4_tokenizer_bos_guard(h1_dir)

    r_gpu = subprocess.run(["timeout", "-k", "5", "60", bench_bin, "--selftest-gpu"], capture_output=True, text=True, check=False)
    _require(r_gpu.returncode == 0 and "GPU_SELFTEST_PASS" in r_gpu.stdout, "CPP_GPU_SELFTEST", r_gpu.stdout + r_gpu.stderr)

    r_bos_ok = subprocess.run(["timeout", "-k", "5", "60", bench_bin, "--run-slgb", str(v1_slgb), "--prompt-ids", "107,108", "--allow-no-bos-test"],
                              capture_output=True, text=True, check=False)
    _require(r_bos_ok.returncode == 0 and "BOS_FAIL_CLOSED_VERIFIED" in r_bos_ok.stdout, "BOS_ALLOW_TEST", r_bos_ok.stderr)
    r_bos_fail = subprocess.run(["timeout", "-k", "5", "60", bench_bin, "--run-slgb", str(v1_slgb), "--prompt-ids", "107,108"],
                                capture_output=True, text=True, check=False)
    _require(r_bos_fail.returncode != 0 and "BOS_GATE_FAIL" in r_bos_fail.stderr, "BOS_RAW_REJECT", r_bos_fail.stderr)

    # Kaizen #34 standalone CUDA binary 1-step --dump-logits + check_iris=true smoke
    smoke_logits = BUILD_DIR / "smoke_logits_selftest.bin"
    try:
        r_smoke = subprocess.run(
            ["timeout", "-k", "5", "60", bench_bin, "--run-slgb", str(v1_slgb), "--prompt-ids", "2,107", "--dump-logits", str(smoke_logits), "--dump-b", "1", "--dump-k", "1", "--dump-lm-bf16", "0"],
            capture_output=True, text=True, check=False,
        )
        _require(r_smoke.returncode == 0 and "iris_verified=1" in r_smoke.stdout and smoke_logits.is_file(), "CUDA_BENCH_SMOKE", r_smoke.stdout + r_smoke.stderr)
    finally:
        if smoke_logits.exists():
            smoke_logits.unlink()

    # Tiny-4L synthetic Gemma4ForCausalLM smoke
    cfg = AutoConfig.from_pretrained(str(base_snap), local_files_only=True)
    tcfg = getattr(cfg, "text_config", cfg)
    tcfg.num_hidden_layers = 4
    tcfg.vocab_size = 2048
    tcfg.hidden_size = 256
    tcfg.intermediate_size = 512
    tcfg.hidden_size_per_layer_input = 64
    tcfg.num_attention_heads = 4
    tcfg.num_key_value_heads = 1
    tcfg.head_dim = 64
    tcfg.global_head_dim = 64
    tcfg.num_kv_shared_layers = 2
    tcfg.layer_types = ["sliding_attention", "full_attention", "sliding_attention", "full_attention"]
    tiny_model = None
    inp = None
    try:
        tiny_model = Gemma4ForCausalLM(tcfg).to(device="cuda", dtype=torch.bfloat16)
        inp = torch.tensor([[2, 107, 108, 109]], device="cuda", dtype=torch.long)
        with torch.no_grad():
            out = tiny_model(input_ids=inp)
            _require(torch.isfinite(out.logits).all().item(), "TINY_NONFINITE", "tiny smoke nonfinite")
            del out
    finally:
        del tiny_model, inp
        gc.collect()
        torch.cuda.empty_cache()

    # 1-chunk real Gemma-4 Pillar-2 K=1/2/3 contraction & NLL smoke
    ds_one = _load_and_verify_datasets(prereg, load_parquets=True)
    tok_splits = _tokenize_splits(tok_base, ds_one, prereg)
    lm_s = ple_s = good_m = hoist_s = None
    try:
        lm_s, ple_s, _ = _load_gemma4_model_gpu(base_snap, rot16=None)
        good_m = torch.ones((1, 1, GEMMA4_HIDDEN), device="cuda", dtype=torch.float32)
        for gd in GOODFIRE_GUARD_DIMS:
            good_m[0, 0, gd] = 0.0
        hoist_s = _forward_k1_and_hoist(lm_s, ple_s, tok_splits["wt2_val"][:1], batch_size=1, keep_hoist=True)
        r_k2 = _replay_l25_34_hoisted(lm_s, hoist_s["hoist"], k_passes=2, loopcd_w=-0.20, good_mask=good_m, u4_params=None)
        r_k3 = _replay_l25_34_hoisted(lm_s, hoist_s["hoist"], k_passes=3, loopcd_w=-0.20, good_mask=good_m, u4_params=None, gamma_k3=GAMMA_K3)
        _require(r_k3["dgs_leak_max"] <= 1.0e-6 and r_k3["rho_damped_token_max"] < 0.618,
                 "SELFTEST_K3_STAB", f"dgs={r_k3['dgs_leak_max']} rho_damped_token_max={r_k3['rho_damped_token_max']}")
        one_chunk_stats = {
            "k1_nll": float(hoist_s["nll"]),
            "k2_raw_nll": float(r_k2["nll"]),
            "k3_nll": float(r_k3["nll"]),
            "dgs_leak_max": float(r_k3["dgs_leak_max"]),
            "rho_raw_batch_median_max": float(r_k3["rho_raw_batch_median_max"]),
            "rho_raw_token_max": float(r_k3["rho_raw_token_max"]),
            "rho_damped_batch_median_max": float(r_k3["rho_damped_batch_median_max"]),
            "rho_damped_token_max": float(r_k3["rho_damped_token_max"]),
        }
    finally:
        del lm_s, ple_s, good_m, hoist_s
        gc.collect()
        torch.cuda.empty_cache()

    _require(int(torch.cuda.memory_allocated()) == 0, "VRAM_LEAK", f"allocated={torch.cuda.memory_allocated()}")
    return {
        "mode": "torch-selftest",
        "status": "PASS",
        "sass": sass,
        "gpu_selftest_line": r_gpu.stdout.strip().splitlines()[-1],
        "bos_fail_closed": "PASS",
        "tiny_4l_smoke": "PASS",
        "one_chunk_real_gemma4": one_chunk_stats,
        "cuda_allocated_after": int(torch.cuda.memory_allocated()),
    }


def _extract_ple_bin_numpy(h1_dir: Path, token_ids_2d: list[list[int]], out_bin: Path) -> None:
    """Slice exact [n_steps, B, 35 * 256] FP32 PLE token embeddings via pure CPU mmap before CUDA init."""
    import numpy as np

    B = len(token_ids_2d)
    n_steps = len(token_ids_2d[0])
    scale = math.sqrt(float(GEMMA4_PLE_DIM))
    row_elems = GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM
    with (h1_dir / "model.safetensors").open("rb") as f:
        hdr_len = struct.unpack("<Q", f.read(8))[0]
        st_meta = json.loads(f.read(hdr_len).decode("utf-8"))
        key = "model.language_model.embed_tokens_per_layer.weight" if "model.language_model.embed_tokens_per_layer.weight" in st_meta else "model.embed_tokens_per_layer.weight"
        data_base = 8 + hdr_len + int(st_meta[key]["data_offsets"][0])
        buf = np.empty((n_steps, B, row_elems), dtype=np.float32)
        for s in range(n_steps):
            for b in range(B):
                tid = int(token_ids_2d[b][s])
                f.seek(data_base + tid * row_elems * 2)
                row_u16 = np.frombuffer(f.read(row_elems * 2), dtype=np.uint16)
                buf[s, b, :] = (row_u16.astype(np.uint32) << 16).view(np.float32) * scale
    out_bin.write_bytes(buf.tobytes())


def _write_u4_sidecar(
    path: Path,
    loopcd_w: float,
    tau_sr: float,
    tau_cos: float,
    u4_alpha: Any,
    u4_V: Any,
    u4_U: Any,
) -> None:
    """Serialize calibrated SLU4 binary sidecar for bare-metal CUDA --u4-sidecar consumption."""
    import numpy as np

    a_np = u4_alpha.detach().cpu().float().numpy().reshape(9).astype(np.float32)
    v_np = u4_V.detach().cpu().float().numpy().reshape(9, 16, GEMMA4_HIDDEN).astype(np.float32)
    u_np = u4_U.detach().cpu().float().numpy().reshape(9, 16, GEMMA4_HIDDEN).astype(np.float32)
    head_f = np.array([float(loopcd_w), float(tau_sr), float(tau_cos)], dtype=np.float32)
    payload_bytes = b"".join([head_f.tobytes(), a_np.tobytes(), v_np.tobytes(), u_np.tobytes()])
    crc = zlib.crc32(payload_bytes) & 0xFFFFFFFF
    hdr = struct.pack("<4I", SLU4_MAGIC, 1, 0, crc)
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    with tmp.open("wb") as f:
        f.write(hdr)
        f.write(payload_bytes)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def _read_u4_sidecar_torch(path: Path) -> tuple[Any, Any, Any, float, float, float]:
    """Read and CRC-verify calibrated SLU4 sidecar into CUDA FP32 tensors."""
    import numpy as np
    import torch

    raw = path.read_bytes()
    magic, ver, _flags, crc_exp = struct.unpack_from("<4I", raw, 0)
    _require(magic == SLU4_MAGIC and ver == 1, "SLU4_HDR", "Invalid SLU4 sidecar header")
    payload = raw[16:]
    _require((zlib.crc32(payload) & 0xFFFFFFFF) == crc_exp, "SLU4_CRC", "Invalid SLU4 CRC32")
    vals = np.frombuffer(payload, dtype=np.float32).copy()
    loopcd_w, tau_sr, tau_cos = float(vals[0]), float(vals[1]), float(vals[2])
    a_np = vals[3:12]
    mat_n = 9 * 16 * GEMMA4_HIDDEN
    v_np = vals[12 : 12 + mat_n].reshape(9, 16, GEMMA4_HIDDEN)
    u_np = vals[12 + mat_n : 12 + 2 * mat_n].reshape(9, 16, GEMMA4_HIDDEN)
    return (
        torch.from_numpy(v_np).cuda(),
        torch.from_numpy(u_np).cuda(),
        torch.from_numpy(a_np).cuda(),
        loopcd_w,
        tau_sr,
        tau_cos,
    )


def _apply_dgs_k3_torch(
    h0: Any,
    h1: Any,
    h2: Any,
    h3_raw: Any,
    valid_mask: Any | None = None,
    gamma_k3: float = GAMMA_K3,
) -> dict[str, Any]:
    """Vectorized per-token 2-mode Double-GS QR orthogonalization & fixed geometric damping (NO norm clamping)."""
    import torch

    d0 = (h1.float() - h0.float()).reshape(-1, GEMMA4_HIDDEN)
    d1 = (h2.float() - h1.float()).reshape(-1, GEMMA4_HIDDEN)
    d2_raw = (h3_raw.float() - h2.float()).reshape(-1, GEMMA4_HIDDEN)

    q0 = d0 / d0.norm(dim=-1, keepdim=True).clamp_min(1.0e-12)
    r1 = d1 - (d1 * q0).sum(dim=-1, keepdim=True) * q0
    r1 = r1 - (r1 * q0).sum(dim=-1, keepdim=True) * q0
    q1 = r1 / r1.norm(dim=-1, keepdim=True).clamp_min(1.0e-12)

    v_sgs = d2_raw - (d2_raw * q0).sum(dim=-1, keepdim=True) * q0 - (d2_raw * q1).sum(dim=-1, keepdim=True) * q1
    v_dgs = v_sgs - (v_sgs * q0).sum(dim=-1, keepdim=True) * q0 - (v_sgs * q1).sum(dim=-1, keepdim=True) * q1
    d2_damped = float(gamma_k3) * v_dgs
    h_k3 = h2.float() + d2_damped.reshape_as(h2)

    if valid_mask is not None:
        m_flat = valid_mask.reshape(-1) > 0.5
        if not bool(m_flat.any().item()):
            m_flat = torch.ones_like(m_flat, dtype=torch.bool)
    else:
        m_flat = torch.ones((d0.shape[0],), device=d0.device, dtype=torch.bool)

    q0v, q1v = q0[m_flat], q1[m_flat]
    q2_sgs = v_sgs[m_flat] / v_sgs[m_flat].norm(dim=-1, keepdim=True).clamp_min(1.0e-12)
    q2_dgs = v_dgs[m_flat] / v_dgs[m_flat].norm(dim=-1, keepdim=True).clamp_min(1.0e-12)
    sgs_leak = max(
        float((q2_sgs * q0v).sum(dim=-1).abs().max().item()),
        float((q2_sgs * q1v).sum(dim=-1).abs().max().item()),
    )
    dgs_leak = max(
        float((q2_dgs * q0v).sum(dim=-1).abs().max().item()),
        float((q2_dgs * q1v).sum(dim=-1).abs().max().item()),
        float((q1v * q0v).sum(dim=-1).abs().max().item()),
    )
    n1v = d1[m_flat].norm(dim=-1).clamp_min(1.0e-8)
    n2_raw_v = d2_raw[m_flat].norm(dim=-1)
    n2_dmp_v = d2_damped[m_flat].norm(dim=-1)
    rho_raw_ratios = n2_raw_v / n1v
    rho_dmp_ratios = n2_dmp_v / n1v
    return {
        "h_k3": h_k3,
        "sgs_leak_max": sgs_leak,
        "dgs_leak_max": dgs_leak,
        "rho_raw_med": float(rho_raw_ratios.median().item()),
        "rho_raw_max": float(rho_raw_ratios.max().item()),
        "rho_damped_med": float(rho_dmp_ratios.median().item()),
        "rho_damped_max": float(rho_dmp_ratios.max().item()),
    }


def _verify_slgb_fp32_parity(
    v1_slgb: Path,
    h1_dir: Path,
    b1_seq: list[int],
    b16_seqs: list[list[int]],
    logits_b1_bin: Path,
    logits_b1_lcd_bin: Path,
    logits_b1_k3_bin: Path,
    logits_b16_bin: Path,
    loopcd_w_ref: float,
    u4_sidecar_path: Path,
) -> dict[str, Any]:
    """Compare CUDA --dump-logits against independent FP32 reference dequantized directly from .slgb."""
    import numpy as np
    import torch
    import torch.nn.functional as F
    from safetensors import safe_open

    u4_V, u4_U, u4_alpha, _w_sc, _tsr, _tcos = _read_u4_sidecar_torch(u4_sidecar_path)
    u4_params = (u4_V, u4_U, u4_alpha)

    h4_np = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]], dtype=np.float32) * 0.5
    h4 = torch.from_numpy(h4_np).cuda()
    shifts = torch.arange(0, 64, 4, dtype=torch.int64, device="cuda")

    def rmsnorm(x: torch.Tensor, w: torch.Tensor | None, eps: float = GEMMA4_RMS_EPS) -> torch.Tensor:
        xf = x.float()
        inv = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + eps)
        y = xf * inv
        return y * w.float() if w is not None else y

    def rope_apply(x: torch.Tensor, inv_freq: torch.Tensor, pos: torch.Tensor) -> torch.Tensor:
        D_ = x.shape[-1]
        freqs = pos.float().unsqueeze(-1) * inv_freq.view(1, 1, -1)
        emb = torch.cat([freqs, freqs], dim=-1)
        cos = emb.cos().unsqueeze(1)
        sin = emb.sin().unsqueeze(1)
        x1, x2 = x[..., : D_ // 2], x[..., D_ // 2 :]
        rot = torch.cat([-x2, x1], dim=-1)
        return x * cos + rot * sin

    inv_slide = (1.0 / (10000.0 ** (torch.arange(0, 256, 2, device="cuda", dtype=torch.float64) / 256.0))).float()
    inv_full_rot = (1.0 / (1000000.0 ** (torch.arange(0, 128, 2, device="cuda", dtype=torch.float64) / 128.0))).float()
    inv_full = torch.cat([inv_full_rot, torch.zeros(192, device="cuda", dtype=torch.float32)], dim=0)

    norms_gpu = None
    with v1_slgb.open("rb") as f:
        mm = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
        try:
            hdr_t = struct.unpack_from("<7I6H2fQ2I", mm, 0)
            _require(hdr_t[0] == SLGB_MAGIC and hdr_t[1] == 1 and hdr_t[2] == 2, "SLGB_HDR", "Bad header")
            hdr_zero = mm[:60] + b"\x00\x00\x00\x00"
            _require((zlib.crc32(hdr_zero) & 0xFFFFFFFF) == hdr_t[17], "SLGB_CRC", "Bad CRC32")
            flags = hdr_t[16]
            has_lm = (flags & 1) != 0
            total_wire = hdr_t[15]

            layers: list[dict[str, Any]] = []
            off = 64
            for _ in range(GEMMA4_NUM_LAYERS):
                vals = struct.unpack_from("<6I17i", mm, off)
                off += 92
                layers.append({
                    "layer_idx": vals[0], "is_full": vals[1], "is_shared": vals[2], "kv_src": vals[3],
                    "hd": vals[4], "ff": vals[5], "lin_idx": list(vals[6:15]), "norm_off": list(vals[15:23]),
                })
            linears: list[dict[str, Any]] = []
            for _ in range(LIVE_LINEAR_COUNT):
                vals = struct.unpack_from("<2Q3i3I8x", mm, off)
                off += 48
                linears.append({"w_off": vals[0], "s_off": vals[1], "m": vals[2], "k": vals[3]})

            off_p1 = _align_up_256(off)
            off_p2_emb = _align_up_256(off_p1 + total_wire)
            off_p2_lm = _align_up_256(off_p2_emb + EMBED_BF16_BYTES) if has_lm else 0
            off_p3_norms = _align_up_256((off_p2_lm + LM_SHADOW_G32_BYTES) if has_lm else (off_p2_emb + EMBED_BF16_BYTES))

            norms_np = np.frombuffer(mm, dtype=np.float32, count=NORM_PARAMS_FP32, offset=off_p3_norms)
            norms_gpu = torch.from_numpy(np.array(norms_np, copy=True)).cuda()
            del norms_np
            final_nw = norms_gpu[-GEMMA4_HIDDEN - GEMMA4_PLE_DIM : -GEMMA4_PLE_DIM]
            ple_nw = norms_gpu[-GEMMA4_PLE_DIM :]

            def deq_linear(idx: int) -> torch.Tensor:
                d = linears[idx]
                m, k = int(d["m"]), int(d["k"])
                w_np = np.frombuffer(mm, dtype=np.uint64, count=m * (k // 16), offset=off_p1 + int(d["w_off"]))
                s_np = np.frombuffer(mm, dtype=np.uint16, count=m * (k // 32), offset=off_p1 + int(d["s_off"]))
                t_w = torch.from_numpy(np.array(w_np, copy=True)).view(torch.int64).cuda().reshape(m, k // 32, 2)
                nibs = ((t_w.unsqueeze(-1) >> shifts) & 0xF).to(torch.int32)
                signed = torch.where(nibs >= 8, nibs - 16, nibs).reshape(m, k // 32, 32).float()
                sc = torch.from_numpy(np.array(s_np, copy=True)).view(torch.float16).cuda().float().reshape(m, k // 32, 1)
                return ((signed * sc).reshape(m, k // 4, 4) @ h4).reshape(m, k)

            def deq_lm_head_rows(r0: int, r1: int) -> torch.Tensor:
                cnt = r1 - r0
                w_base = off_p2_lm + r0 * (GEMMA4_HIDDEN // 16) * 8
                s_base = off_p2_lm + GEMMA4_VOCAB * (GEMMA4_HIDDEN // 16) * 8 + r0 * (GEMMA4_HIDDEN // 32) * 2
                w_np = np.frombuffer(mm, dtype=np.uint64, count=cnt * (GEMMA4_HIDDEN // 16), offset=w_base)
                s_np = np.frombuffer(mm, dtype=np.uint16, count=cnt * (GEMMA4_HIDDEN // 32), offset=s_base)
                t_w = torch.from_numpy(np.array(w_np, copy=True)).view(torch.int64).cuda().reshape(cnt, GEMMA4_HIDDEN // 32, 2)
                nibs = ((t_w.unsqueeze(-1) >> shifts) & 0xF).to(torch.int32)
                signed = torch.where(nibs >= 8, nibs - 16, nibs).reshape(cnt, GEMMA4_HIDDEN // 32, 32).float()
                sc = torch.from_numpy(np.array(s_np, copy=True)).view(torch.float16).cuda().float().reshape(cnt, GEMMA4_HIDDEN // 32, 1)
                return ((signed * sc).reshape(cnt, GEMMA4_HIDDEN // 4, 4) @ h4).reshape(cnt, GEMMA4_HIDDEN)

            def get_embed_f32(tok_2d: list[list[int]]) -> torch.Tensor:
                B_ = len(tok_2d)
                S_ = len(tok_2d[0])
                out = np.empty((B_, S_, GEMMA4_HIDDEN), dtype=np.float32)
                for b in range(B_):
                    for s in range(S_):
                        t = int(tok_2d[b][s])
                        u16 = np.frombuffer(mm, dtype=np.uint16, count=GEMMA4_HIDDEN, offset=off_p2_emb + t * GEMMA4_HIDDEN * 2)
                        out[b, s] = (u16.astype(np.uint32) << 16).view(np.float32)
                return torch.from_numpy(out).cuda() * math.sqrt(float(GEMMA4_HIDDEN))

            with safe_open(str(h1_dir / "model.safetensors"), framework="pt", device="cpu") as sf:
                keys = set(sf.keys())
                ple_k = "model.language_model.embed_tokens_per_layer.weight" if "model.language_model.embed_tokens_per_layer.weight" in keys else "model.embed_tokens_per_layer.weight"
                ple_sl = sf.get_slice(ple_k)

                def eval_ref(seqs: list[list[int]], k_passes: int, loopcd_w: float) -> torch.Tensor:
                    B_, S_ = len(seqs), len(seqs[0])
                    tok_ple = np.empty((B_, S_, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), dtype=np.float32)
                    ple_scale = math.sqrt(float(GEMMA4_PLE_DIM))
                    for b in range(B_):
                        for s in range(S_):
                            tok_ple[b, s] = (ple_sl[int(seqs[b][s])].float().numpy() * ple_scale).reshape(GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM)
                    t_ple = torch.from_numpy(tok_ple).cuda()
                    h = get_embed_f32(seqs)
                    w_ple_m = deq_linear(LIVE_LINEAR_COUNT - 1)
                    ctx = (h @ w_ple_m.t()) * (1.0 / math.sqrt(float(GEMMA4_HIDDEN)))
                    del w_ple_m
                    ctx = rmsnorm(ctx.reshape(B_, S_, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), ple_nw)
                    ple_in = (ctx + t_ple) * math.sqrt(0.5)
                    pos = torch.arange(S_, device="cuda", dtype=torch.long).unsqueeze(0).expand(B_, S_)
                    kv_slots: dict[int, tuple[torch.Tensor, torch.Tensor]] = {}
                    mask_full = torch.triu(torch.full((S_, S_), float("-inf"), device="cuda"), diagonal=1)
                    good_mask = torch.ones((1, 1, GEMMA4_HIDDEN), device="cuda", dtype=torch.float32)
                    for gd in GOODFIRE_GUARD_DIMS:
                        good_mask[0, 0, gd] = 0.0

                    def run_one_layer(l_idx: int, h_in: torch.Tensor, ro_kv: bool) -> torch.Tensor:
                        L = layers[l_idx]
                        hd = int(L["hd"])
                        no = L["norm_off"]
                        li = L["lin_idx"]
                        res = h_in
                        xn = rmsnorm(h_in, norms_gpu[no[0] : no[0] + GEMMA4_HIDDEN])
                        wq = deq_linear(li[0])
                        q = (xn @ wq.t()).view(B_, S_, GEMMA4_NUM_HEADS, hd)
                        del wq
                        q = rmsnorm(q, norms_gpu[no[5] : no[5] + hd])
                        invf = inv_full if L["is_full"] else inv_slide
                        q = rope_apply(q.transpose(1, 2), invf, pos)
                        if ro_kv or L["is_shared"]:
                            k_s, v_s = kv_slots[int(L["kv_src"])]
                        else:
                            wk = deq_linear(li[1])
                            wv = deq_linear(li[2])
                            k_s = (xn @ wk.t()).view(B_, S_, GEMMA4_NUM_KV_HEADS, hd)
                            v_s = (xn @ wv.t()).view(B_, S_, GEMMA4_NUM_KV_HEADS, hd)
                            del wk, wv
                            k_s = rmsnorm(k_s, norms_gpu[no[6] : no[6] + hd])
                            k_s = rope_apply(k_s.transpose(1, 2), invf, pos)
                            v_s = rmsnorm(v_s, None).transpose(1, 2)
                            kv_slots[l_idx] = (k_s, v_s)
                        attn_sc = torch.matmul(q, k_s.expand(-1, GEMMA4_NUM_HEADS, -1, -1).transpose(-1, -2))
                        attn_sc = attn_sc + mask_full.view(1, 1, S_, S_)
                        probs = torch.softmax(attn_sc, dim=-1, dtype=torch.float32)
                        ao = torch.matmul(probs, v_s.expand(-1, GEMMA4_NUM_HEADS, -1, -1)).transpose(1, 2).reshape(B_, S_, GEMMA4_NUM_HEADS * hd)
                        wo = deq_linear(li[3])
                        ao = ao @ wo.t()
                        del wo
                        h_a = res + rmsnorm(ao, norms_gpu[no[1] : no[1] + GEMMA4_HIDDEN])

                        res = h_a
                        xf = rmsnorm(h_a, norms_gpu[no[2] : no[2] + GEMMA4_HIDDEN])
                        wg, wu, wd = deq_linear(li[4]), deq_linear(li[5]), deq_linear(li[6])
                        mlp_h = (F.gelu(xf @ wg.t(), approximate="tanh") * (xf @ wu.t())) @ wd.t()
                        del wg, wu, wd
                        h_f = res + rmsnorm(mlp_h, norms_gpu[no[3] : no[3] + GEMMA4_HIDDEN])

                        res = h_f
                        wpg, wpp = deq_linear(li[7]), deq_linear(li[8])
                        pg = F.gelu(h_f @ wpg.t(), approximate="tanh") * ple_in[:, :, l_idx, :]
                        pp = pg @ wpp.t()
                        del wpg, wpp
                        h_o = res + rmsnorm(pp, norms_gpu[no[4] : no[4] + GEMMA4_HIDDEN])
                        return h_o * float(norms_gpu[no[7]].item())

                    def run_l25_33_chain(h_s: torch.Tensor, steer_u4: bool) -> torch.Tensor:
                        hc = h_s
                        V_m, U_m, al_m = u4_params
                        for l2 in range(25, 34):
                            hc = run_one_layer(l2, hc, True)
                            if steer_u4:
                                kk = l2 - 25
                                z = torch.tanh(hc.float() @ V_m[kk].t())
                                hc = hc.float() + float(al_m[kk].item()) * (z @ U_m[kk])
                        return hc

                    h_pre24 = None
                    for l_idx in range(GEMMA4_NUM_LAYERS):
                        if k_passes >= 2 and l_idx == 25:
                            h_pre24 = h.clone()
                        h = run_one_layer(l_idx, h, False)
                        if k_passes >= 2 and l_idx == 33:
                            h_b33 = h.clone()
                            h2 = run_l25_33_chain(h_b33.clone(), steer_u4=True)
                            if k_passes == 2:
                                h = h2 + float(loopcd_w) * (h2 - h_b33) * good_mask
                            else:
                                h3_raw = run_l25_33_chain(h2.clone(), steer_u4=True)
                                h = _apply_dgs_k3_torch(h_pre24, h_b33, h2, h3_raw, valid_mask=None, gamma_k3=GAMMA_K3)["h_k3"]

                    hn = rmsnorm(h, final_nw)
                    logits_out = torch.empty((S_, B_, GEMMA4_VOCAB), dtype=torch.float32, device="cuda")
                    for r0 in range(0, GEMMA4_VOCAB, 32768):
                        r1 = min(GEMMA4_VOCAB, r0 + 32768)
                        w_chunk = deq_lm_head_rows(r0, r1)
                        chunk_l = torch.matmul(hn.transpose(0, 1), w_chunk.t())
                        logits_out[:, :, r0:r1] = GEMMA4_SOFTCAP * torch.tanh(chunk_l / GEMMA4_SOFTCAP)
                        del w_chunk
                    return logits_out.cpu()

                def cmp_logits(ref_t: torch.Tensor, dump_bin: Path, B_: int, S_: int, ref_base_t: Any | None = None) -> dict[str, Any]:
                    arr = np.fromfile(str(dump_bin), dtype=np.float32)
                    _require(arr.size == S_ * B_ * GEMMA4_VOCAB, "LOGIT_SHAPE", f"size={arr.size} != {S_ * B_ * GEMMA4_VOCAB}")
                    cuda_t = torch.from_numpy(arr.reshape(S_, B_, GEMMA4_VOCAB))
                    diff = (ref_t - cuda_t).abs()
                    max_err = float(diff.max().item())
                    mean_err = float(diff.mean().item())
                    ref_top1 = ref_t.argmax(dim=-1)
                    cuda_top1 = cuda_t.argmax(dim=-1)
                    matches = int((ref_top1 == cuda_top1).sum().item())
                    total = S_ * B_
                    out_d: dict[str, Any] = {"max_abs_err": max_err, "mean_abs_err": mean_err, "top1_matches": matches, "total": total, "top1_str": f"{matches}/{total}"}
                    if ref_base_t is not None:
                        out_d["max_abs_delta_vs_k1"] = float((cuda_t - ref_base_t).abs().max().item())
                    return out_d

                with torch.no_grad():
                    ref_b1 = eval_ref([b1_seq], 1, 0.0)
                    ref_b1_lcd = eval_ref([b1_seq], 2, loopcd_w_ref)
                    ref_b1_k3 = eval_ref([b1_seq], 3, loopcd_w_ref)
                    ref_b16 = eval_ref(b16_seqs, 1, 0.0)
                    arr_k1 = torch.from_numpy(np.fromfile(str(logits_b1_bin), dtype=np.float32).reshape(len(b1_seq), 1, GEMMA4_VOCAB))
                return {
                    "b1_k1": cmp_logits(ref_b1, logits_b1_bin, 1, len(b1_seq)),
                    "b1_k2_loopcd": cmp_logits(ref_b1_lcd, logits_b1_lcd_bin, 1, len(b1_seq), ref_base_t=arr_k1),
                    "b1_k3_dgs": cmp_logits(ref_b1_k3, logits_b1_k3_bin, 1, len(b1_seq), ref_base_t=arr_k1),
                    "b16_k1": cmp_logits(ref_b16, logits_b16_bin, len(b16_seqs), len(b16_seqs[0])),
                    "loopcd_w_parity": float(loopcd_w_ref),
                }
        finally:
            del u4_V, u4_U, u4_alpha, h4, shifts, inv_slide, inv_full, inv_full_rot, norms_gpu
            gc.collect()
            mm.close()
            torch.cuda.empty_cache()


def _load_gemma4_model_gpu(model_dir: Path, rot16: Any | None = None) -> tuple[Any, Any, torch.Tensor]:
    """Load Gemma4ForCausalLM text backbone onto RTX 3080 (PLE embed kept on CPU)."""
    import numpy as np
    import torch
    from safetensors import safe_open
    from transformers import AutoConfig
    from transformers.models.gemma4 import Gemma4ForCausalLM, modeling_gemma4

    tcfg_full = AutoConfig.from_pretrained(str(model_dir), local_files_only=True)
    tcfg = getattr(tcfg_full, "text_config", tcfg_full)
    tcfg.bos_token_id = GEMMA4_BOS_ID
    with torch.device("meta"):
        lm = Gemma4ForCausalLM(tcfg)
    ple_cpu = None
    with safe_open(str(model_dir / "model.safetensors"), framework="pt", device="cpu") as sf:
        keys = set(sf.keys())
        pref = "model.language_model." if "model.language_model.embed_tokens.weight" in keys else "model."

        def set_param(mod: Any, attr: str, tensor_cpu: torch.Tensor, to_cuda: bool = True, dtype: Any = torch.bfloat16) -> None:
            t = tensor_cpu.to(dtype=dtype)
            if to_cuda:
                t = t.cuda()
            mod._parameters[attr] = torch.nn.Parameter(t, requires_grad=False)

        def quantize_rot(t_cpu: torch.Tensor) -> torch.Tensor:
            if rot16 is None:
                return t_cpu
            wf = t_cpu.cuda().float()
            M, K = wf.shape
            wr = wf.reshape(M, K // 16, 16) @ rot16.t()
            wg = wr.reshape(M, K // 32, 32)
            sc = (wg.abs().amax(dim=-1, keepdim=True) / 7.25).clamp_min(1.0e-7).to(torch.float16).float()
            wq = ((torch.round(wg / sc).clamp(-8, 7) * sc).reshape(M, K // 16, 16) @ rot16).reshape(M, K)
            return wq.bfloat16().cpu()

        set_param(lm.model.embed_tokens, "weight", sf.get_tensor(pref + "embed_tokens.weight"))
        lm.lm_head.weight = lm.model.embed_tokens.weight
        lm.model.embed_tokens._buffers["embed_scale"] = torch.tensor(math.sqrt(tcfg.hidden_size), device="cuda", dtype=torch.float32)
        set_param(lm.model.norm, "weight", sf.get_tensor(pref + "norm.weight"), dtype=torch.float32)

        set_param(lm.model.per_layer_model_projection, "weight", quantize_rot(sf.get_tensor(pref + "per_layer_model_projection.weight")), dtype=torch.bfloat16)
        set_param(lm.model.per_layer_projection_norm, "weight", sf.get_tensor(pref + "per_layer_projection_norm.weight"), dtype=torch.float32)
        ple_cpu = sf.get_tensor(pref + "embed_tokens_per_layer.weight").to(torch.bfloat16).cpu()
        lm.model.embed_tokens_per_layer._parameters["weight"] = torch.nn.Parameter(torch.empty((1, 1), dtype=torch.bfloat16), requires_grad=False)
        lm.model.embed_tokens_per_layer._buffers["embed_scale"] = torch.tensor(math.sqrt(tcfg.hidden_size_per_layer_input), device="cpu", dtype=torch.float32)

        for li in range(tcfg.num_hidden_layers):
            L = lm.model.layers[li]
            lp = f"{pref}layers.{li}."
            set_param(L.input_layernorm, "weight", sf.get_tensor(lp + "input_layernorm.weight"), dtype=torch.float32)
            set_param(L.post_attention_layernorm, "weight", sf.get_tensor(lp + "post_attention_layernorm.weight"), dtype=torch.float32)
            set_param(L.pre_feedforward_layernorm, "weight", sf.get_tensor(lp + "pre_feedforward_layernorm.weight"), dtype=torch.float32)
            set_param(L.post_feedforward_layernorm, "weight", sf.get_tensor(lp + "post_feedforward_layernorm.weight"), dtype=torch.float32)
            set_param(L.post_per_layer_input_norm, "weight", sf.get_tensor(lp + "post_per_layer_input_norm.weight"), dtype=torch.float32)
            set_param(L.self_attn.q_norm, "weight", sf.get_tensor(lp + "self_attn.q_norm.weight"), dtype=torch.float32)
            if hasattr(L.self_attn, "k_norm") and L.self_attn.k_norm is not None and (lp + "self_attn.k_norm.weight") in keys:
                set_param(L.self_attn.k_norm, "weight", sf.get_tensor(lp + "self_attn.k_norm.weight"), dtype=torch.float32)
            L._buffers["layer_scalar"] = sf.get_tensor(lp + "layer_scalar").cuda().float()

            for proj in ("q_proj", "o_proj", "k_proj", "v_proj"):
                sub = getattr(L.self_attn, proj, None)
                kname = f"{lp}self_attn.{proj}.weight"
                if sub is not None and kname in keys:
                    set_param(sub, "weight", quantize_rot(sf.get_tensor(kname)), dtype=torch.bfloat16)
            for proj in ("gate_proj", "up_proj", "down_proj"):
                set_param(getattr(L.mlp, proj), "weight", quantize_rot(sf.get_tensor(f"{lp}mlp.{proj}.weight")), dtype=torch.bfloat16)
            for proj in ("per_layer_input_gate", "per_layer_projection"):
                set_param(getattr(L, proj), "weight", quantize_rot(sf.get_tensor(f"{lp}{proj}.weight")), dtype=torch.bfloat16)

    lm.model.rotary_emb = modeling_gemma4.Gemma4TextRotaryEmbedding(tcfg, device="cuda")
    lm.eval()
    return lm, ple_cpu, tcfg


def _get_rot16_torch(name: str) -> Any:
    import numpy as np
    import torch

    if name == "block_h4":
        h4 = np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]], dtype=np.float32) * 0.5
        mat = np.zeros((16, 16), dtype=np.float32)
        for b in range(4):
            mat[b * 4 : (b + 1) * 4, b * 4 : (b + 1) * 4] = h4
        return torch.from_numpy(mat).cuda()
    if name == "sylvester_h16":
        m = np.array([[1.0]], dtype=np.float32)
        for _ in range(4):
            m = np.block([[m, m], [m, -m]])
        return torch.from_numpy(m * 0.25).cuda()
    if name == "sloane_had16_3":
        arr = np.array([[1.0 if ch == "+" else -1.0 for ch in r] for r in HAD_16_3_STR], dtype=np.float32) * 0.25
        return torch.from_numpy(arr).cuda()
    raise ValueError(name)


def _compute_ce_chunked(lm: Any, h_final: Any, labels: Any, mask: Any, chunk_tokens: int = 128) -> tuple[float, list[float]]:
    """Compute token-weighted NLL and per-example NLLs without materializing full [B*S, 262144] logits."""
    import torch
    import torch.nn.functional as F

    B, S, D = h_final.shape
    hn = lm.model.norm(h_final[:, :-1, :])
    tgt = labels[:, 1:]
    msk = mask[:, 1:].float()
    softcap = float(getattr(lm.config, "final_logit_softcapping", 30.0) or 30.0)

    ex_nll: list[float] = []
    tot_loss = 0.0
    tot_tok = 0.0
    for b in range(B):
        hb = hn[b]
        tb = tgt[b]
        mb = msk[b]
        b_loss = 0.0
        b_tok = float(mb.sum().item())
        for s0 in range(0, S - 1, chunk_tokens):
            s1 = min(S - 1, s0 + chunk_tokens)
            lg = lm.lm_head(hb[s0:s1]).float()
            lg = softcap * torch.tanh(lg / softcap)
            ce = F.cross_entropy(lg, tb[s0:s1], reduction="none") * mb[s0:s1]
            b_loss += float(ce.sum().item())
        ex_nll.append(b_loss / max(b_tok, 1.0))
        tot_loss += b_loss
        tot_tok += b_tok
    return (tot_loss / max(tot_tok, 1.0)), ex_nll


def _forward_k1_and_hoist(
    lm: Any,
    ple_cpu: Any,
    items: list[dict[str, Any]],
    batch_size: int = 4,
    keep_hoist: bool = False,
) -> dict[str, Any]:
    """Run K=1 forward across variable-length or fixed-length items, optionally caching L25 prefix."""
    import torch
    from transformers.models.gemma4 import modeling_gemma4

    pad_id = int(getattr(lm.config, "pad_token_id", 0) or 0)
    scale_ple = float(lm.model.embed_tokens_per_layer._buffers["embed_scale"].item())
    ch_absmax = torch.zeros((GEMMA4_NUM_LAYERS, GEMMA4_HIDDEN), device="cuda", dtype=torch.float32)
    ex_nlls: list[float] = []
    ex_toks: list[float] = []
    hoist_batches: list[dict[str, Any]] = []
    tot_loss = 0.0
    tot_tok = 0.0

    with torch.no_grad():
        for i0 in range(0, len(items), batch_size):
            batch = items[i0 : i0 + batch_size]
            max_len = max(len(x["ids"]) for x in batch)
            B = len(batch)
            inp = torch.full((B, max_len), pad_id, dtype=torch.long)
            msk = torch.zeros((B, max_len), dtype=torch.float32)
            for bi, ex in enumerate(batch):
                seq = ex["ids"]
                inp[bi, : len(seq)] = torch.tensor(seq, dtype=torch.long)
                p_start = int(ex["loss_start"])
                msk[bi, p_start : len(seq)] = 1.0

            ple_emb = torch.nn.functional.embedding(inp, ple_cpu) * scale_ple
            ple_gpu = ple_emb.to(device="cuda", dtype=torch.bfloat16).reshape(B, max_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM)
            inp_gpu = inp.cuda()
            msk_gpu = msk.cuda()

            h = lm.model.embed_tokens(inp_gpu)
            ctx = lm.model.per_layer_model_projection(h) * float(lm.model.per_layer_model_projection_scale)
            ctx = ctx.reshape(B, max_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM)
            ctx = lm.model.per_layer_projection_norm(ctx)
            per_layer_in = (ctx + ple_gpu) * float(lm.model.per_layer_input_scale)

            pos_ids = torch.arange(max_len, device="cuda").unsqueeze(0).expand(B, max_len)
            mk_kw = {"config": lm.model.config, "inputs_embeds": h, "attention_mask": None, "cache": None, "position_ids": pos_ids}
            cmask = {
                "full_attention": modeling_gemma4.create_causal_mask(**mk_kw),
                "sliding_attention": modeling_gemma4.create_sliding_window_causal_mask(**mk_kw),
            }
            pemb = {lt: lm.model.rotary_emb(h, pos_ids, lt) for lt in lm.model.unique_layer_types}
            skv = modeling_gemma4.KVSharingDict()

            h_pre24 = None
            h_b33 = None
            for li in range(GEMMA4_NUM_LAYERS):
                if li == 25:
                    h_pre24 = h.clone()
                L = lm.model.layers[li]
                lt = lm.model.config.layer_types[li]
                h = L(
                    h,
                    per_layer_in[:, :, li, :],
                    shared_kv_states=skv,
                    position_embeddings=pemb[lt],
                    attention_mask=cmask[lt],
                    position_ids=pos_ids,
                    cache=None,
                )
                ch_absmax[li] = torch.maximum(ch_absmax[li], h.abs().amax(dim=(0, 1)).float())
                if li == 33:
                    h_b33 = h.clone()

            _, b_ex = _compute_ce_chunked(lm, h, inp_gpu, msk_gpu)
            ex_nlls.extend(b_ex)
            for bi, bn in enumerate(b_ex):
                nt = float(msk[bi, 1:].sum().item())
                ex_toks.append(nt)
                tot_loss += bn * nt
                tot_tok += nt

            if keep_hoist:
                kv_keep = {k: (v[0].clone(), v[1].clone()) for k, v in skv.items()}
                hoist_batches.append({
                    "h_pre24": h_pre24,
                    "h_b33": h_b33,
                    "h_k1": h.clone(),
                    "pli_25_34": per_layer_in[:, :, 25:35, :].clone(),
                    "cmask": cmask,
                    "pemb": pemb,
                    "pos_ids": pos_ids,
                    "skv": kv_keep,
                    "inp_gpu": inp_gpu,
                    "msk_gpu": msk_gpu,
                    "k1_ex_nll": list(b_ex),
                })

    return {
        "nll": tot_loss / max(tot_tok, 1.0),
        "ppl": math.exp(min(tot_loss / max(tot_tok, 1.0), 20.0)),
        "ex_nll": ex_nlls,
        "ex_toks": ex_toks,
        "tot_tok": tot_tok,
        "ch_absmax": ch_absmax,
        "hoist": hoist_batches,
    }


def _replay_l25_34_hoisted(
    lm: Any,
    hoist_batches: list[dict[str, Any]],
    k_passes: int,
    loopcd_w: float,
    good_mask: Any,
    u4_params: tuple[Any, Any, Any] | None = None,
    gamma_k3: float = GAMMA_K3,
) -> dict[str, Any]:
    """Run chained L25..34 pass 2 (U-4 + LoopCD-Hidden) and optional pass 3 (Double-GS QR Riccati) on hoisted prefix."""
    import torch
    from transformers.models.gemma4 import modeling_gemma4

    ex_nlls: list[float] = []
    ex_toks: list[float] = []
    tot_loss = 0.0
    tot_tok = 0.0
    sr_all: list[float] = []
    cos_all: list[float] = []
    sgs_leak_max = 0.0
    dgs_leak_max = 0.0
    rho_raw_vals: list[float] = []
    rho_raw_max_vals: list[float] = []
    rho_damped_vals: list[float] = []
    rho_damped_max_vals: list[float] = []
    V_mat, U_mat, alphas = u4_params if u4_params is not None else (None, None, None)

    def run_l25_33(h_start: Any, hb: dict[str, Any], steer: bool) -> Any:
        h_c = h_start
        for li in range(25, 34):
            L = lm.model.layers[li]
            lt = lm.model.config.layer_types[li]
            skv = modeling_gemma4.KVSharingDict()
            for sk_k, sk_v in hb["skv"].items():
                skv[sk_k] = sk_v
            h_c = L(
                h_c,
                hb["pli_25_34"][:, :, li - 25, :],
                shared_kv_states=skv,
                position_embeddings=hb["pemb"][lt],
                attention_mask=hb["cmask"][lt],
                position_ids=hb["pos_ids"],
                cache=None,
            )
            if steer and V_mat is not None and U_mat is not None and alphas is not None:
                k = li - 25
                z = torch.tanh(h_c.float() @ V_mat[k].t())
                h_c = (h_c.float() + alphas[k] * (z @ U_mat[k])).to(h_c.dtype)
        return h_c

    with torch.no_grad():
        for hb in hoist_batches:
            h_pre24 = hb["h_pre24"]
            h_b33 = hb["h_b33"]
            msk = hb["msk_gpu"]

            # P233c clean-band stability diagnostics from pass 1 (h_pre24 -> h_b33) masking Goodfire outliers
            d_c = (h_b33.float() - h_pre24.float()) * good_mask
            a_c = h_pre24.float() * good_mask
            b_c = h_b33.float() * good_mask
            tok_w = msk.float().unsqueeze(-1)
            n_t = tok_w.sum(dim=1).clamp_min(1.0)
            a_vec = (a_c * tok_w).sum(dim=1) / n_t
            b_vec = (b_c * tok_w).sum(dim=1) / n_t
            d_vec = (d_c * tok_w).sum(dim=1) / n_t
            sr_ex = d_vec.norm(dim=-1) / a_vec.norm(dim=-1).clamp_min(1.0e-12)
            cos_ex = (a_vec * b_vec).sum(dim=-1) / (a_vec.norm(dim=-1) * b_vec.norm(dim=-1)).clamp_min(1.0e-24)
            sr_all.extend(sr_ex.detach().cpu().tolist())
            cos_all.extend(cos_ex.detach().cpu().tolist())

            if k_passes == 1:
                h_final = hb["h_k1"]
            else:
                # Chained Pass 2: h_b33 -> L25..33 (+ U-4)
                h_33_p2 = run_l25_33(h_b33.clone(), hb, steer=True)
                if k_passes == 2:
                    h_mix = (h_33_p2.float() + float(loopcd_w) * (h_33_p2.float() - h_b33.float()) * good_mask).to(h_33_p2.dtype)
                else:
                    # Chained Pass 3 + Full-Matrix Per-Token Double-GS QR + Fixed Geometric Damping (NO norm clamp)
                    h_33_p3_raw = run_l25_33(h_33_p2.clone(), hb, steer=True)
                    dgs = _apply_dgs_k3_torch(h_pre24, h_b33, h_33_p2, h_33_p3_raw, valid_mask=msk, gamma_k3=gamma_k3)
                    sgs_leak_max = max(sgs_leak_max, dgs["sgs_leak_max"])
                    dgs_leak_max = max(dgs_leak_max, dgs["dgs_leak_max"])
                    rho_raw_vals.append(dgs["rho_raw_med"])
                    rho_raw_max_vals.append(dgs["rho_raw_max"])
                    rho_damped_vals.append(dgs["rho_damped_med"])
                    rho_damped_max_vals.append(dgs["rho_damped_max"])
                    h_mix = dgs["h_k3"].to(h_33_p2.dtype)

                L34 = lm.model.layers[34]
                lt34 = lm.model.config.layer_types[34]
                skv34 = modeling_gemma4.KVSharingDict()
                for sk_k, sk_v in hb["skv"].items():
                    skv34[sk_k] = sk_v
                h_final = L34(
                    h_mix,
                    hb["pli_25_34"][:, :, 9, :],
                    shared_kv_states=skv34,
                    position_embeddings=hb["pemb"][lt34],
                    attention_mask=hb["cmask"][lt34],
                    position_ids=hb["pos_ids"],
                    cache=None,
                )

            _, b_ex = _compute_ce_chunked(lm, h_final, hb["inp_gpu"], msk)
            ex_nlls.extend(b_ex)
            for bi, bn in enumerate(b_ex):
                nt = float(msk[bi, 1:].sum().item())
                ex_toks.append(nt)
                tot_loss += bn * nt
                tot_tok += nt

    return {
        "nll": tot_loss / max(tot_tok, 1.0),
        "ppl": math.exp(min(tot_loss / max(tot_tok, 1.0), 20.0)),
        "ex_nll": ex_nlls,
        "ex_toks": ex_toks,
        "tot_tok": tot_tok,
        "sr_vals": sr_all,
        "cos_vals": cos_all,
        "sgs_leak_max": sgs_leak_max,
        "dgs_leak_max": dgs_leak_max,
        "rho_raw_batch_median_max": max(rho_raw_vals) if rho_raw_vals else 0.0,
        "rho_raw_token_max": max(rho_raw_max_vals) if rho_raw_max_vals else 0.0,
        "rho_damped_batch_median_max": max(rho_damped_vals) if rho_damped_vals else 0.0,
        "rho_damped_token_max": max(rho_damped_max_vals) if rho_damped_max_vals else 0.0,
    }


def _pillar3_weight_metrics(h1_dir: Path, cap_bytes: int = WIRE_PLUS_LM_CAP_BYTES) -> dict[str, Any]:
    """Measure exact 277-tensor SQNR/l_inf across Block-H4, Sylvester H_16, Sloane Had.16.3 & exact #15550 Pareto."""
    import torch
    from safetensors import safe_open

    rots = {
        "block_h4": _get_rot16_torch("block_h4"),
        "sylvester_h16": _get_rot16_torch("sylvester_h16"),
        "sloane_had16_3": _get_rot16_torch("sloane_had16_3"),
    }
    agg: dict[str, dict[str, float]] = {k: {"sse": 0.0, "sig": 0.0, "linf": 0.0} for k in rots}
    pareto_records: list[dict[str, Any]] = []
    n_tensors = 0

    with safe_open(str(h1_dir / "model.safetensors"), framework="pt", device="cpu") as sf:
        keys = sorted(sf.keys())
        pref = "model.language_model." if "model.language_model.embed_tokens.weight" in keys else "model."
        target_names: list[str] = []
        for li in range(GEMMA4_NUM_LAYERS):
            lp = f"{pref}layers.{li}."
            for su in ("self_attn.q_proj.weight", "self_attn.k_proj.weight", "self_attn.v_proj.weight",
                       "self_attn.o_proj.weight", "mlp.gate_proj.weight", "mlp.up_proj.weight",
                       "mlp.down_proj.weight", "per_layer_input_gate.weight", "per_layer_projection.weight"):
                if li >= 15 and su in ("self_attn.k_proj.weight", "self_attn.v_proj.weight"):
                    continue
                kname = lp + su
                if kname in keys:
                    target_names.append(kname)
        target_names.append(pref + "per_layer_model_projection.weight")
        target_names.append(pref + "embed_tokens.weight")  # tensor #277 (tied lm_head)

        def eval_tensor_chunked(t_cpu: torch.Tensor, name: str) -> None:
            nonlocal n_tensors
            n_tensors += 1
            M, K = t_cpu.shape
            row_blk = 16384 if M > 32768 else M
            sse_scheme: dict[str, float] = {sn: 0.0 for sn, _ in PURE_Q_SCHEMES}
            for r0 in range(0, M, row_blk):
                r1 = min(M, r0 + row_blk)
                wf = t_cpu[r0:r1].cuda().float()
                mc = r1 - r0
                sig_c = float(wf.pow(2).sum().item())

                # 16.000 bpw BF16 scheme MSE
                err_bf = wf.to(torch.bfloat16).float() - wf
                sse_scheme["16.000bpw_bf16"] += float(err_bf.pow(2).sum().item())

                # Rotated Hadamard evaluations
                for rname, rot in rots.items():
                    wr = wf.reshape(mc, K // 16, 16) @ rot.t()
                    wg32 = wr.reshape(mc, K // 32, 32)
                    sc4_32 = (wg32.abs().amax(dim=-1, keepdim=True) / 7.25).clamp_min(1.0e-7).to(torch.float16).float()
                    wq4_32 = ((torch.round(wg32 / sc4_32).clamp(-8, 7) * sc4_32).reshape(mc, K // 16, 16) @ rot).reshape(mc, K)
                    err = wq4_32 - wf
                    sse_c = float(err.pow(2).sum().item())
                    linf_c = float(err.abs().max().item())
                    agg[rname]["sse"] += sse_c
                    agg[rname]["sig"] += sig_c
                    agg[rname]["linf"] = max(agg[rname]["linf"], linf_c)
                    if rname == "block_h4":
                        sse_scheme["4.500bpw_g32"] += sse_c
                        # Measured g=128 schemes (3.125 bpw INT3 and 4.125 bpw INT4) under Block-H4
                        wg128 = wr.reshape(mc, K // 128, 128)
                        sc3 = (wg128.abs().amax(dim=-1, keepdim=True) / 3.5).clamp_min(1.0e-7).to(torch.float16).float()
                        wq3 = ((torch.round(wg128 / sc3).clamp(-4, 3) * sc3).reshape(mc, K // 16, 16) @ rot).reshape(mc, K)
                        sse_scheme["3.125bpw_g128"] += float((wq3 - wf).pow(2).sum().item())

                        sc4_128 = (wg128.abs().amax(dim=-1, keepdim=True) / 7.25).clamp_min(1.0e-7).to(torch.float16).float()
                        wq4_128 = ((torch.round(wg128 / sc4_128).clamp(-8, 7) * sc4_128).reshape(mc, K // 16, 16) @ rot).reshape(mc, K)
                        sse_scheme["4.125bpw_g128"] += float((wq4_128 - wf).pow(2).sum().item())
                del wf

            nw_f = float(M * K)
            pareto_records.append({
                "name": name,
                "n_weights": int(M * K),
                "mse_by_scheme": {sn: sse_v / nw_f for sn, sse_v in sse_scheme.items()},
            })

        with torch.no_grad():
            for kn in target_names:
                eval_tensor_chunked(sf.get_tensor(kn), kn)

    _require(n_tensors == 277, "TENSOR_COUNT_277", f"Expected 277 tensors, got {n_tensors}")
    weight_stats: dict[str, Any] = {}
    for rname, v in agg.items():
        sqnr_db = 10.0 * math.log10(v["sig"] / max(v["sse"], 1.0e-30))
        weight_stats[rname] = {"sqnr_db": sqnr_db, "linf": v["linf"], "sse": v["sse"]}
    pareto_res = _solve_pure_q_pareto_15550(pareto_records, cap_bytes=cap_bytes)
    del rots
    gc.collect()
    torch.cuda.empty_cache()
    return {"tensors_evaluated": n_tensors, "weight_277_stats": weight_stats, "pareto_15550": pareto_res}


def verify_split_disjointness(tok_splits: dict[str, list[dict[str, Any]]], prereg: dict[str, Any]) -> None:
    """R3/M7: Enforce exact PREREG calibration/eval lengths and zero sequence overlap across cal & eval splits."""
    da = prereg["dataset_anchors"]
    exp_counts = {
        "wt2_val": int(da["wt2_val_chunks"]),
        "wt2_test": int(da["wt2_test_chunks"]),
        "cd_train": int(da["cd_train_n"]),
        "cd_test": int(da["cd_test_n"]),
        "gsm_train": int(da["gsm_train_n"]),
        "gsm_test": int(da["gsm_test_n"]),
    }
    for sp_name, exp_n in exp_counts.items():
        _require(sp_name in tok_splits, "SPLIT_MISSING", f"Missing split {sp_name}")
        _require(len(tok_splits[sp_name]) == exp_n, "SPLIT_LEN", f"{sp_name}: len={len(tok_splits[sp_name])} != {exp_n}")

    for cal_name, eval_name in (("wt2_val", "wt2_test"), ("cd_train", "cd_test"), ("gsm_train", "gsm_test")):
        cal_seqs = {tuple(int(t) for t in ex["ids"]) for ex in tok_splits[cal_name]}
        eval_seqs = {tuple(int(t) for t in ex["ids"]) for ex in tok_splits[eval_name]}
        overlap = cal_seqs & eval_seqs
        _require(not overlap, "CAL_EVAL_OVERLAP", f"Calibration/eval overlap between {cal_name} and {eval_name}: {len(overlap)}")

    all_cal = {tuple(int(t) for t in ex["ids"]) for k in ("wt2_val", "cd_train", "gsm_train") for ex in tok_splits[k]}
    all_eval = {tuple(int(t) for t in ex["ids"]) for k in ("wt2_test", "cd_test", "gsm_test") for ex in tok_splits[k]}
    cross_overlap = all_cal & all_eval
    _require(not cross_overlap, "CAL_EVAL_CROSS_OVERLAP", f"Cross-split cal/eval overlap: {len(cross_overlap)}")


def _tokenize_splits(tok: Any, ds: dict[str, Any], prereg: dict[str, Any]) -> dict[str, list[dict[str, Any]]]:
    """Tokenize WT2 chunks + GSM8K/Countdown train/test splits with explicit BOS=2 enforcement & disjointness guard."""
    da = prereg["dataset_anchors"]

    def pack_wt2(texts: list[str], n_chunks: int) -> list[dict[str, Any]]:
        ids_all: list[int] = []
        for txt in texts:
            ids_all.extend(tok(txt, add_special_tokens=False)["input_ids"])
            if len(ids_all) >= n_chunks * 255 + 16:
                break
        chunks: list[dict[str, Any]] = []
        for i in range(n_chunks):
            seq = enforce_bos_prefix([int(x) for x in ids_all[i * 255 : (i + 1) * 255]])
            _require(len(seq) == 256, "WT2_LEN", f"WT2 chunk len={len(seq)} != 256")
            chunks.append({"ids": seq, "loss_start": 1})
        return chunks

    def pack_qa(rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for r in rows:
            p_ids = enforce_bos_prefix([int(x) for x in tok(r["prompt"], add_special_tokens=False)["input_ids"]])
            c_ids = [int(x) for x in tok(r["completion"], add_special_tokens=False)["input_ids"]]
            if not c_ids:
                c_ids = [int(tok.eos_token_id or 1)]
            seq = p_ids + c_ids
            if len(seq) > 384:
                c_ids = c_ids[: max(8, 384 - len(p_ids))]
                seq = p_ids + c_ids
            verify_seq_bos(seq)
            _require(len(seq) > len(p_ids), "QA_BOS", "bad QA tokenization")
            out.append({"ids": seq, "loss_start": len(p_ids)})
        return out

    splits = {
        "wt2_val": pack_wt2(ds["wt2_val_texts"], int(da["wt2_val_chunks"])),
        "wt2_test": pack_wt2(ds["wt2_tst_texts"], int(da["wt2_test_chunks"])),
        "cd_train": pack_qa(ds["cd_train"]),
        "cd_test": pack_qa(ds["cd_test"]),
        "gsm_train": pack_qa(ds["gsm_train"]),
        "gsm_test": pack_qa(ds["gsm_test"]),
    }
    verify_split_disjointness(splits, prereg)
    return splits


def _build_report_md(verdict: dict[str, Any]) -> str:
    """Render concise V2_REPORT.md grounded directly in V2_VERDICT.json measurements."""
    p1 = verdict["pillar1_runtime"]
    p1b = verdict["v1_baseline"]
    sass = verdict["sass_ptx_audit"]
    nv = verdict["nvml_energy"]
    par = verdict["logit_parity"]
    p2 = verdict["pillar2_recurrent"]
    p3 = verdict["pillar3_hadamard_ablation"]
    kg = verdict["kill_gates"]

    b1_delta_pct = 100.0 * (p1["b1_k1_g32_t128_toks"] - p1b["b1_k1_toks"]) / p1b["b1_k1_toks"]
    b16_delta_pct = 100.0 * (p1["b16_k1_g32_t128_toks"] - p1b["b16_k1_toks"]) / p1b["b16_k1_toks"]
    nv_b1 = nv["arms"]["b1_k1_g32_t128"]
    nv_b1k2 = nv["arms"]["b1_k2_g32_t128"]
    nv_adp = nv["arms"]["b1_adaptive_live"]
    nv_b16 = nv["arms"]["b16_k1_g32_t128"]
    nv_b16k2 = nv["arms"]["b16_k2_g32_t128"]

    wt2_st = p2["paired_stats"]["wt2_test_k1_vs_k2_loopcd"]
    cd_st = p2["paired_stats"]["cd_test_k1_vs_k2_loopcd"]
    gsm_st = p2["paired_stats"]["gsm_test_k1_vs_k2_loopcd"]
    w277 = p3["weight_277_stats"]
    p3_live = p3["live_heldout_eval"]

    lines = [
        f"# Track S187 — `SiliGemma V2` Verification Report (`VERDICT: {verdict['verdict']}`)",
        "",
        f"- **Provenance / Energy Control:** `{verdict['provenance_tag']}` — {verdict['energy_disclaimer']}",
        f"- **Immutable Anchors:** `PREREG={verdict['prereg_sha256'][:16]}...`, `ARCH={verdict['arch_sha256'][:16]}...`, `SLGB={verdict['v1_slgb_sha256'][:16]}...` (`2.09 GB`), `repack_triggered={p3['repack_triggered']}` (`pack_time_s={p3['pack_time_s']:.1f}s`)",
        f"- **SASS/PTX Audit (`bench` + `.so`):** `bench_kernels={sass['kernels']}`, `so_kernels={sass['so_kernels']}`, `max_regs={sass['max_regs']}` (`<=48`), `stack_bytes={sass['max_stack_bytes']}`, `local_bytes={sass['max_local_bytes']}`, `sass_ldl_stl={sass['sass_ldl_stl']}`",
        "",
        "## Pillar 1 — B=1 & B=16 Kernel Throughput & Memory Safety vs SiliGemma 1.0",
        "",
        "| Arm | V1 Baseline (`tok/s` / `ms`) | V2 Measured (`tok/s` / `ms`) | Delta vs V1 | NVML Avg Power | J/tok | tok/J | Wh/run | Hz |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
        f"| `B=1 K=1 g=32` | {p1b['b1_k1_toks']:.2f} / {p1b['b1_k1_ms']:.3f} | **{p1['b1_k1_g32_t128_toks']:.2f}** / {p1['b1_k1_g32_t128_ms']:.3f} | **{b1_delta_pct:+.2f}%** | {nv_b1['nvml_avg_power_w']:.2f} W | {nv_b1['energy_j_per_tok']:.4f} | {nv_b1['energy_tok_per_j']:.2f} | {nv_b1['energy_wh_run']:.5f} | {nv_b1['nvml_hz']:.1f} |",
        f"| `B=1 K=2 g=32` | {p1b['b1_k2_toks']:.2f} / {p1b['b1_k2_ms']:.3f} | **{p1['b1_k2_g32_t128_toks']:.2f}** / {p1['b1_k2_g32_t128_ms']:.3f} | {100.0*(p1['b1_k2_g32_t128_toks']-p1b['b1_k2_toks'])/p1b['b1_k2_toks']:+.2f}% | {nv_b1k2['nvml_avg_power_w']:.2f} W | {nv_b1k2['energy_j_per_tok']:.4f} | {nv_b1k2['energy_tok_per_j']:.2f} | {nv_b1k2['energy_wh_run']:.5f} | {nv_b1k2['nvml_hz']:.1f} |",
        f"| `B=1 Adaptive (live)` (`mean K={nv_adp['mean_k']:.3f}`) | — | **{nv_adp['toks']:.2f}** / {nv_adp['ms']:.3f} | hardware | {nv_adp['nvml_avg_power_w']:.2f} W | {nv_adp['energy_j_per_tok']:.4f} | {nv_adp['energy_tok_per_j']:.2f} | {nv_adp['energy_wh_run']:.5f} | {nv_adp['nvml_hz']:.1f} |",
        f"| `B=16 K=1 g=32` | {p1b['b16_k1_toks']:.2f} / {p1b['b16_k1_ms']:.3f} | **{p1['b16_k1_g32_t128_toks']:.2f}** / {p1['b16_k1_g32_t128_ms']:.3f} | **{b16_delta_pct:+.2f}%** | {nv_b16['nvml_avg_power_w']:.2f} W | {nv_b16['energy_j_per_tok']:.4f} | {nv_b16['energy_tok_per_j']:.2f} | {nv_b16['energy_wh_run']:.5f} | {nv_b16['nvml_hz']:.1f} |",
        f"| `B=16 K=2 g=32` | {p1b['b16_k2_toks']:.2f} / {p1b['b16_k2_ms']:.3f} | **{p1['b16_k2_g32_t128_toks']:.2f}** / {p1['b16_k2_g32_t128_ms']:.3f} | {100.0*(p1['b16_k2_g32_t128_toks']-p1b['b16_k2_toks'])/p1b['b16_k2_toks']:+.2f}% | {nv_b16k2['nvml_avg_power_w']:.2f} W | {nv_b16k2['energy_j_per_tok']:.4f} | {nv_b16k2['energy_tok_per_j']:.2f} | {nv_b16k2['energy_wh_run']:.5f} | {nv_b16k2['nvml_hz']:.1f} |",
        "",
        f"- **VRAM, Adv Decode & SECDED(72,64):** `dynamic_vram_delta_bytes_1k={p1['dynamic_vram_delta_bytes_1k']} B`, `b1_k1_adv={p1['b1_k1_g32_adv_toks']:.2f} tok/s`, `b1_k3={p1['b1_k3_g32_t128_toks']:.2f} tok/s`, `p5_128k_off={p1['p5_128k_off_bytes']} B (verified={p1['p5_128k_off_verified']})`, `exact_128k_alloc_mib={p1['exact_128k_alloc_mib']:.2f} MiB` vs `arena_layout+ecc72={p1['arena_128k_layout_with_ecc72_mib']:.2f} MiB` (delta `{p1['arena_vs_live_malloc_delta_mib']:+.2f} MiB` from P4/P6/P8 vs FP32 U-4/Woodbury, `<= 2457.6`, `device_mem_info={p1['device_mem_info_128k_mib']:.2f} MiB`), `secded_sec={p1['secded_sec_cnt']}`, `ded={p1['secded_ded_cnt']}`, `iris_poisoned={p1['iris_poisoned']}`, `iris_live_verified={p1['iris_live_verified']} ({p1['iris_check_arms_passed']}/{p1['iris_check_arms_total']} check_iris=true)`, `ple_dma_stall={p1['ple_dma_stall_pct']:+.2f}%`, `woodbury_overhead={p1['woodbury_overhead_pct']:+.2f}%`, `rho_cuda={p1['rho_cuda']:.4f}`.",
        f"- **FP32 .slgb Parity:** `B=1 K=1 max_err={par['b1_k1']['max_abs_err']:.3e} ({par['b1_k1']['top1_str']})`, `B=1 K=2 U4+LoopCD max_err={par['b1_k2_loopcd']['max_abs_err']:.3e} ({par['b1_k2_loopcd']['top1_str']}, delta_vs_k1={par['b1_k2_loopcd']['max_abs_delta_vs_k1']:.3e})`, `B=1 K=3 DGS max_err={par['b1_k3_dgs']['max_abs_err']:.3e} ({par['b1_k3_dgs']['top1_str']})`, `B=16 K=1 max_err={par['b16_k1']['max_abs_err']:.3e} ({par['b16_k1']['top1_str']})`.",
        "",
        "## Pillar 2 — Goodfire Outlier Guard + U-4 ES + LoopCD-Hidden + P233c Adaptive + K=3 Double-GS QR",
        "",
        f"- **Goodfire Top-8 Outlier Channels:** `{p2['goodfire_outlier_dims_top8']}` (top-4 `{list(GOODFIRE_GUARD_DIMS)}` kept FP32-invariant inside CUDA `LoopCD-Hidden` & `P233c` kernels).",
        f"- **Calibrated Parameters (disjoint `wt2_val[8]`/`cd_train[64]`/`gsm_train[64]`):** `loopcd_w*={p2['u4_loopcd_cal']['loopcd_w_opt']:.3f}`, `tau_sr={p2['adaptive_thresholds']['tau_sr']:.4f}`, `tau_cos={p2['adaptive_thresholds']['tau_cos']:.4f}`.",
        f"- **Held-Out NLL (uniform token-weighted denominator across `K=1`, `K=2`, `Adaptive K in {{1,2}}`, `K=3 DGS-QR`):**",
        f"  - `WT2 test` (`N=16`): `K=1={p2['heldout_metrics']['k1']['wt2_test_nll']:.4f}`, `K=2_raw={p2['heldout_metrics']['k2_raw']['wt2_test_nll']:.4f}`, `K=2+U4+LoopCD={p2['heldout_metrics']['k2_u4_loopcd']['wt2_test_nll']:.4f}` (`delta={wt2_st['mean_delta']:+.4f}`, `95% CI=[{wt2_st['ci95'][0]:+.4f}, {wt2_st['ci95'][1]:+.4f}]`, `boot_p={wt2_st['boot_p']:.4g}`, `perm_p={wt2_st['perm_p']:.4g}`), `Adaptive={p2['heldout_metrics']['adaptive_k12']['wt2_test_nll']:.4f}`, `K=3_DGS={p2['heldout_metrics']['k3_dgs_qr']['wt2_test_nll']:.4f}`.",
        f"  - `Countdown test` (`N=128`): `K=1={p2['heldout_metrics']['k1']['cd_test_nll']:.4f}`, `K=2+U4+LoopCD={p2['heldout_metrics']['k2_u4_loopcd']['cd_test_nll']:.4f}` (`delta={cd_st['mean_delta']:+.4f}`, `perm_p={cd_st['perm_p']:.4g}`), `Adaptive={p2['heldout_metrics']['adaptive_k12']['cd_test_nll']:.4f}`, `K=3_DGS={p2['heldout_metrics']['k3_dgs_qr']['cd_test_nll']:.4f}`.",
        f"  - `GSM8K test` (`N=128`): `K=1={p2['heldout_metrics']['k1']['gsm_test_nll']:.4f}`, `K=2+U4+LoopCD={p2['heldout_metrics']['k2_u4_loopcd']['gsm_test_nll']:.4f}` (`delta={gsm_st['mean_delta']:+.4f}`, `perm_p={gsm_st['perm_p']:.4g}`), `Adaptive={p2['heldout_metrics']['adaptive_k12']['gsm_test_nll']:.4f}`, `K=3_DGS={p2['heldout_metrics']['k3_dgs_qr']['gsm_test_nll']:.4f}`.",
        f"- **K=3 Double-GS QR Stability (`gamma_k3={p2['k3_double_gs_qr']['gamma_k3']:.2f}`, zero norm clamping):** `sgs_leak={p2['k3_double_gs_qr']['sgs_leak_max']:.3e}`, `dgs_leak={p2['k3_double_gs_qr']['dgs_leak_max']:.3e}` (`<= 1e-6`), `rho_raw_batch_median_max={p2['k3_double_gs_qr']['rho_raw_batch_median_max']:.4f}` (`token_max={p2['k3_double_gs_qr']['rho_raw_token_max']:.4f}`), `rho_damped_batch_median_max={p2['k3_double_gs_qr']['rho_damped_batch_median_max']:.4f}`, **`rho_damped_token_max={p2['k3_double_gs_qr']['rho_damped_token_max']:.4f}`** (`< 0.618`).",
        "",
        "## Pillar 3 — Pure-Q Hadamard (`Block-H4` vs `Sylvester H_16` vs `Sloane Had.16.3`) & `#15550` Pareto-BPW",
        "",
        f"- **Pure-Q Orthogonality:** `{p3['pure_q_orth_checks']}`; **Pure-Q `#15550` Pareto-BPW (`277` tensors):** `{p3['pareto_15550']['effective_bpw']:.4f} bpw` (`{p3['pareto_15550']['allocated_bytes']} B <= {p3['pareto_15550']['cap_bytes']} B`, MSE delta `{p3['pareto_15550']['mse_delta_pct']:+.4f}%`).",
        f"- **277-Tensor Weight SQNR (`dB` / `l_inf`):** `Block-H4={w277['block_h4']['sqnr_db']:.4f} dB` (`{w277['block_h4']['linf']:.4f}`), `Sylvester H_16={w277['sylvester_h16']['sqnr_db']:.4f} dB` (`{w277['sylvester_h16']['linf']:.4f}`), `Sloane Had.16.3={w277['sloane_had16_3']['sqnr_db']:.4f} dB` (`{w277['sloane_had16_3']['linf']:.4f}`).",
        f"- **Live Held-Out `WT2 test` PPL / `CD` / `GSM` NLL:** `Block-H4={p3_live['block_h4']['wt2_test_ppl']:.2f}` / `{p3_live['block_h4']['cd_test_nll']:.4f}` / `{p3_live['block_h4']['gsm_test_nll']:.4f}` vs `Sylvester={p3_live['sylvester_h16']['wt2_test_ppl']:.2f}` / `{p3_live['sylvester_h16']['cd_test_nll']:.4f}` / `{p3_live['sylvester_h16']['gsm_test_nll']:.4f}` vs `Sloane Had.16.3={p3_live['sloane_had16_3']['wt2_test_ppl']:.2f}` / `{p3_live['sloane_had16_3']['cd_test_nll']:.4f}` / `{p3_live['sloane_had16_3']['gsm_test_nll']:.4f}`.",
        f"- **Scope Note (`repack_triggered={p3['repack_triggered']}`):** {p3['repack_scope_note']}",
        "",
        "## Kill Gates",
        f"`{json.dumps(kg, sort_keys=True)}`",
        "",
    ]
    return "\n".join(lines) + "\n"


def _run_pillar2_gpu(h1_dir: Path, tok_splits: dict[str, list[dict[str, Any]]], u4_sidecar_path: Path | None = None) -> dict[str, Any]:
    """Run Pillar 2 Goodfire profiling, disjoint cal U-4 + LoopCD ES calibration, optional SLU4 export, and held-out eval."""
    import numpy as np
    import torch

    lm = None
    ple_cpu = None
    ch_peak = top8_v = top8_i = good_mask = u4_V = u4_U = u4_alpha = best_alpha = u4_tuple = eps = None
    cal_wt2 = cal_cd = cal_gsm = cal_all_hoist = None
    try:
        lm, ple_cpu, _ = _load_gemma4_model_gpu(h1_dir, rot16=None)
        cal_wt2 = _forward_k1_and_hoist(lm, ple_cpu, tok_splits["wt2_val"], batch_size=4, keep_hoist=True)
        cal_cd = _forward_k1_and_hoist(lm, ple_cpu, tok_splits["cd_train"], batch_size=4, keep_hoist=True)
        cal_gsm = _forward_k1_and_hoist(lm, ple_cpu, tok_splits["gsm_train"], batch_size=4, keep_hoist=True)

        ch_peak = torch.maximum(cal_wt2["ch_absmax"], torch.maximum(cal_cd["ch_absmax"], cal_gsm["ch_absmax"])).amax(dim=0)
        top8_v, top8_i = torch.topk(ch_peak, 8)
        top8_list = [{"dim": int(i), "absmax": float(v)} for i, v in zip(top8_i.tolist(), top8_v.tolist())]
        _require(
            [x["dim"] for x in top8_list[:4]] == list(GOODFIRE_GUARD_DIMS),
            "GOODFIRE_TOP4_MISMATCH",
            f"top4={[x['dim'] for x in top8_list[:4]]} != {list(GOODFIRE_GUARD_DIMS)}",
        )

        good_mask = torch.ones((1, 1, GEMMA4_HIDDEN), device="cuda", dtype=torch.float32)
        for gd in GOODFIRE_GUARD_DIMS:
            good_mask[0, 0, gd] = 0.0

        cal_all_hoist = cal_wt2["hoist"] + cal_cd["hoist"] + cal_gsm["hoist"]

        gen = torch.Generator(device="cuda").manual_seed(175387)
        u4_V = torch.randn((9, 16, GEMMA4_HIDDEN), generator=gen, device="cuda", dtype=torch.float32) / math.sqrt(float(GEMMA4_HIDDEN))
        u4_U = torch.randn((9, 16, GEMMA4_HIDDEN), generator=gen, device="cuda", dtype=torch.float32) / math.sqrt(float(GEMMA4_HIDDEN))
        u4_U = torch.nn.functional.normalize(u4_U, dim=-1)
        u4_alpha = torch.full((9,), 0.006, device="cuda", dtype=torch.float32)
        best_alpha = u4_alpha.clone()
        es_base = float(_replay_l25_34_hoisted(lm, cal_all_hoist, k_passes=2, loopcd_w=-0.20, good_mask=good_mask,
                                               u4_params=(u4_V, u4_U, u4_alpha))["nll"])
        sigma_es = 0.010
        for _step in range(8):
            eps = torch.randn(9, generator=gen, device="cuda", dtype=torch.float32)
            r_p = _replay_l25_34_hoisted(lm, cal_all_hoist, k_passes=2, loopcd_w=-0.20, good_mask=good_mask,
                                         u4_params=(u4_V, u4_U, torch.clamp(u4_alpha + sigma_es * eps, -0.05, 0.05)))["nll"]
            r_m = _replay_l25_34_hoisted(lm, cal_all_hoist, k_passes=2, loopcd_w=-0.20, good_mask=good_mask,
                                         u4_params=(u4_V, u4_U, torch.clamp(u4_alpha - sigma_es * eps, -0.05, 0.05)))["nll"]
            grad_sign = (r_m - r_p) / (2.0 * sigma_es)
            u4_alpha = torch.clamp(u4_alpha + 0.005 * grad_sign * eps, -0.05, 0.05)
            cur_nll = _replay_l25_34_hoisted(lm, cal_all_hoist, k_passes=2, loopcd_w=-0.20, good_mask=good_mask,
                                             u4_params=(u4_V, u4_U, u4_alpha))["nll"]
            if cur_nll <= es_base:
                es_base = cur_nll
                best_alpha = u4_alpha.clone()
        u4_alpha_norm = float(best_alpha.norm().item())
        _require(float(best_alpha.abs().max().item()) > 1.0e-5, "U4_ALPHA_ZERO", "U-4 calibrated alphas collapsed to zero")
        u4_tuple = (u4_V, u4_U, best_alpha)

        best_w = -0.20
        best_cal_nll = 1.0e9
        w_sweep: dict[str, float] = {}
        for w_cand in (-0.95, -0.90, -0.80, -0.70, -0.60, -0.50, -0.35, -0.20, -0.10, 0.0):
            res_w = _replay_l25_34_hoisted(lm, cal_all_hoist, k_passes=2, loopcd_w=w_cand, good_mask=good_mask, u4_params=u4_tuple)
            w_sweep[f"{w_cand:.2f}"] = float(res_w["nll"])
            if float(res_w["nll"]) < best_cal_nll:
                best_cal_nll = float(res_w["nll"])
                best_w = float(w_cand)

        cal_k2_diag = _replay_l25_34_hoisted(lm, cal_all_hoist, k_passes=2, loopcd_w=best_w, good_mask=good_mask, u4_params=u4_tuple)
        sr_cal = np.asarray(cal_k2_diag["sr_vals"], dtype=np.float64)
        cos_cal = np.asarray(cal_k2_diag["cos_vals"], dtype=np.float64)
        tau_sr = float(np.quantile(sr_cal, 0.55))
        tau_cos = float(np.quantile(cos_cal, 0.40))

        if u4_sidecar_path is not None:
            _write_u4_sidecar(u4_sidecar_path, best_w, tau_sr, tau_cos, best_alpha, u4_V, u4_U)

        del cal_wt2, cal_cd, cal_gsm, cal_all_hoist
        cal_wt2 = cal_cd = cal_gsm = cal_all_hoist = None
        torch.cuda.empty_cache()

        held_out: dict[str, dict[str, Any]] = {}
        k1_ex_map: dict[str, list[float]] = {}
        k2_raw_ex_map: dict[str, list[float]] = {}
        k2_lcd_ex_map: dict[str, list[float]] = {}
        k3_stats: dict[str, float] = {
            "gamma_k3": float(GAMMA_K3),
            "sgs_leak_max": 0.0,
            "dgs_leak_max": 0.0,
            "rho_raw_batch_median_max": 0.0,
            "rho_raw_token_max": 0.0,
            "rho_damped_batch_median_max": 0.0,
            "rho_damped_token_max": 0.0,
        }
        adaptive_ex_map: dict[str, list[float]] = {}
        adaptive_k_list: list[int] = []

        for split_nm in ("wt2_test", "cd_test", "gsm_test"):
            sp_hoist_res = _forward_k1_and_hoist(lm, ple_cpu, tok_splits[split_nm], batch_size=4, keep_hoist=True)
            sp_hoist = sp_hoist_res["hoist"]
            r_k2_raw = _replay_l25_34_hoisted(lm, sp_hoist, k_passes=2, loopcd_w=0.0, good_mask=good_mask, u4_params=None)
            r_k2_u4 = _replay_l25_34_hoisted(lm, sp_hoist, k_passes=2, loopcd_w=0.0, good_mask=good_mask, u4_params=u4_tuple)
            r_k2_lcd = _replay_l25_34_hoisted(lm, sp_hoist, k_passes=2, loopcd_w=best_w, good_mask=good_mask, u4_params=u4_tuple)
            r_k3 = _replay_l25_34_hoisted(lm, sp_hoist, k_passes=3, loopcd_w=best_w, good_mask=good_mask, u4_params=u4_tuple, gamma_k3=GAMMA_K3)

            k3_stats["sgs_leak_max"] = max(k3_stats["sgs_leak_max"], float(r_k3["sgs_leak_max"]))
            k3_stats["dgs_leak_max"] = max(k3_stats["dgs_leak_max"], float(r_k3["dgs_leak_max"]))
            k3_stats["rho_raw_batch_median_max"] = max(k3_stats["rho_raw_batch_median_max"], float(r_k3["rho_raw_batch_median_max"]))
            k3_stats["rho_raw_token_max"] = max(k3_stats["rho_raw_token_max"], float(r_k3["rho_raw_token_max"]))
            k3_stats["rho_damped_batch_median_max"] = max(k3_stats["rho_damped_batch_median_max"], float(r_k3["rho_damped_batch_median_max"]))
            k3_stats["rho_damped_token_max"] = max(k3_stats["rho_damped_token_max"], float(r_k3["rho_damped_token_max"]))

            ex_toks = sp_hoist_res["ex_toks"]
            _require(len(ex_toks) == len(sp_hoist_res["ex_nll"]) == len(r_k2_lcd["ex_nll"]), "ADP_LEN", "adaptive length mismatch")
            _require(ex_toks == r_k2_lcd["ex_toks"], "ADP_TOKS", "adaptive k1 vs k2 ex_toks mismatch")
            adp_ex: list[float] = []
            adp_tot_loss = 0.0
            adp_tot_tok = 0.0
            for idx_e in range(len(sp_hoist_res["ex_nll"])):
                nt = float(ex_toks[idx_e])
                halt1 = (r_k2_lcd["sr_vals"][idx_e] <= tau_sr) and (r_k2_lcd["cos_vals"][idx_e] >= tau_cos)
                if halt1:
                    ex_val = float(sp_hoist_res["ex_nll"][idx_e])
                    adaptive_k_list.append(1)
                else:
                    ex_val = float(r_k2_lcd["ex_nll"][idx_e])
                    adaptive_k_list.append(2)
                adp_ex.append(ex_val)
                adp_tot_loss += ex_val * nt
                adp_tot_tok += nt
            _require(abs(adp_tot_tok - float(sp_hoist_res["tot_tok"])) < 1.0e-6, "ADP_DENOM", "adaptive token denominator mismatch")
            adp_nll = adp_tot_loss / max(adp_tot_tok, 1.0)

            k1_ex_map[split_nm] = list(sp_hoist_res["ex_nll"])
            k2_raw_ex_map[split_nm] = list(r_k2_raw["ex_nll"])
            k2_lcd_ex_map[split_nm] = list(r_k2_lcd["ex_nll"])
            adaptive_ex_map[split_nm] = adp_ex
            held_out[split_nm] = {
                "k1": {"nll": float(sp_hoist_res["nll"]), "ppl": float(sp_hoist_res["ppl"])},
                "k2_raw": {"nll": float(r_k2_raw["nll"]), "ppl": float(r_k2_raw["ppl"])},
                "k2_u4": {"nll": float(r_k2_u4["nll"]), "ppl": float(r_k2_u4["ppl"])},
                "k2_u4_loopcd": {"nll": float(r_k2_lcd["nll"]), "ppl": float(r_k2_lcd["ppl"])},
                "adaptive_k12": {"nll": float(adp_nll), "ppl": math.exp(min(float(adp_nll), 20.0))},
                "k3_dgs_qr": {"nll": float(r_k3["nll"]), "ppl": float(r_k3["ppl"])},
            }
            del sp_hoist_res, sp_hoist
            torch.cuda.empty_cache()

        return {
            "top8_list": top8_list,
            "best_w": best_w,
            "w_sweep": w_sweep,
            "u4_alpha_norm": u4_alpha_norm,
            "tau_sr": tau_sr,
            "tau_cos": tau_cos,
            "held_out": held_out,
            "k1_ex_map": k1_ex_map,
            "k2_raw_ex_map": k2_raw_ex_map,
            "k2_lcd_ex_map": k2_lcd_ex_map,
            "adaptive_ex_map": adaptive_ex_map,
            "adaptive_k_list": adaptive_k_list,
            "k3_stats": k3_stats,
        }
    finally:
        del lm, ple_cpu, ch_peak, top8_v, top8_i, good_mask, u4_V, u4_U, u4_alpha, best_alpha, u4_tuple, eps
        del cal_wt2, cal_cd, cal_gsm, cal_all_hoist
        gc.collect()
        torch.cuda.empty_cache()


def _run_pillar3_live_gpu(h1_dir: Path, tok_splits: dict[str, list[dict[str, Any]]]) -> dict[str, Any]:
    """Run Pillar 3 live held-out comparison across Block-H4, Sylvester H_16, and Sloane Had.16.3."""
    import torch

    p3_live: dict[str, Any] = {}
    for rot_name in ("block_h4", "sylvester_h16", "sloane_had16_3"):
        lm_q = ple_q = rot = None
        try:
            rot = _get_rot16_torch(rot_name)
            lm_q, ple_q, _ = _load_gemma4_model_gpu(h1_dir, rot16=rot)
            rw = _forward_k1_and_hoist(lm_q, ple_q, tok_splits["wt2_test"], batch_size=4, keep_hoist=False)
            rc = _forward_k1_and_hoist(lm_q, ple_q, tok_splits["cd_test"], batch_size=4, keep_hoist=False)
            rg = _forward_k1_and_hoist(lm_q, ple_q, tok_splits["gsm_test"], batch_size=4, keep_hoist=False)
            p3_live[rot_name] = {
                "wt2_test_nll": float(rw["nll"]),
                "wt2_test_ppl": float(rw["ppl"]),
                "cd_test_nll": float(rc["nll"]),
                "gsm_test_nll": float(rg["nll"]),
            }
        finally:
            del lm_q, ple_q, rot
            gc.collect()
            torch.cuda.empty_cache()
    return p3_live


def _internal_p2_gpu_flow(prereg: dict[str, Any], out_dir: Path) -> dict[str, Any]:
    """Child-process Pillar 2 calibration & eval isolating PyTorch CUDA context before C++ CUDA bench."""
    import torch
    from transformers import AutoTokenizer

    out_dir.mkdir(parents=True, exist_ok=True)
    anc = prereg["immutable_anchors"]
    base_snap = HOME_DIR / anc["base_snap_rel"]
    ds = _load_and_verify_datasets(prereg)
    tok = AutoTokenizer.from_pretrained(str(base_snap), local_files_only=True)
    _require(int(getattr(tok, "bos_token_id", -1) or -1) == GEMMA4_BOS_ID, "BOS_GUARD", "bos_token_id != 2")
    tok_splits = _tokenize_splits(tok, ds, prereg)
    sidecar_p = out_dir / "u4_sidecar.bin"
    p2_res = _run_pillar2_gpu(base_snap, tok_splits, u4_sidecar_path=sidecar_p)
    _write_json_strict(out_dir / "p2_results.json", p2_res)
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "P2_SUB_VRAM", f"allocated={torch.cuda.memory_allocated()}")
    return {"mode": "internal-p2-gpu", "status": "PASS", "sidecar": str(sidecar_p.name)}


def _run_live_gpu_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    """Single clean live GPU run: P2 calibration -> isolated CUDA sole-occupant bench/dumps -> P1 parity + P3 -> flush."""
    anc = prereg["immutable_anchors"]
    gates = prereg["gates"]
    v1_slgb = HOME_DIR / anc["v1_slgb_rel"]
    h1_dir = HOME_DIR / anc["h1_dir_rel"]
    base_snap = HOME_DIR / anc["base_snap_rel"]
    bench_bin = str(BUILD_DIR / "siligemma_v2_bench")
    ds = _load_and_verify_datasets(prereg)
    pq_orth = _check_pure_q_hadamard_and_pareto()

    sass_audit = _parse_audit_sass_and_build(rebuild=True)

    # 1. Calibrate Pillar 2 + export SLU4 sidecar in clean subprocess BEFORE parent touches CUDA
    r_p2 = subprocess.run(
        [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--internal-p2-gpu", "--out-p2-dir", str(BUILD_DIR)],
        capture_output=True, text=True, check=False,
    )
    _require(r_p2.returncode == 0, "P2_SUBPROCESS_FAIL", r_p2.stdout + r_p2.stderr)
    u4_sidecar_bin = BUILD_DIR / "u4_sidecar.bin"
    p2_res = json.loads((BUILD_DIR / "p2_results.json").read_text(encoding="utf-8"))
    best_w = float(p2_res["best_w"])
    tau_sr = float(p2_res["tau_sr"])
    tau_cos = float(p2_res["tau_cos"])

    from transformers import AutoTokenizer

    tok = AutoTokenizer.from_pretrained(str(base_snap), local_files_only=True)
    _require(int(getattr(tok, "bos_token_id", -1) or -1) == GEMMA4_BOS_ID, "BOS_GUARD", "bos_token_id != 2")
    p_ids_raw = [int(x) for x in tok("Explain the Hadamard transform cleanly.", add_special_tokens=False)["input_ids"]]
    b1_seq = ([GEMMA4_BOS_ID] + p_ids_raw)[:6]
    _require(len(b1_seq) == 6 and b1_seq[0] == GEMMA4_BOS_ID, "B1_SEQ", "bad B=1 seq")
    b16_seqs: list[list[int]] = []
    for b_i in range(16):
        s_ids = [GEMMA4_BOS_ID, 107 + (b_i % 37), 500 + (b_i * 19) % 2000]
        _require(s_ids[0] == GEMMA4_BOS_ID, "B16_BOS", "missing BOS=2")
        b16_seqs.append(s_ids)

    ple_b1_bin = BUILD_DIR / "ple_b1.bin"
    ple_b16_bin = BUILD_DIR / "ple_b16.bin"
    _extract_ple_bin_numpy(h1_dir, [b1_seq], ple_b1_bin)
    _extract_ple_bin_numpy(h1_dir, b16_seqs, ple_b16_bin)

    # 2. Pure C++/CUDA sole-occupant benchmark (--bench-all) + 4x logit dumps (with timeout -k 5 guards)
    cuda_bench_json = BUILD_DIR / "v2_cuda_bench.json"
    cmd_bench = [
        "timeout", "-k", "5", "120",
        bench_bin,
        "--run-slgb", str(v1_slgb),
        "--u4-sidecar", str(u4_sidecar_bin),
        "--loopcd-w", f"{best_w:.6f}",
        "--tau-sr", f"{tau_sr:.6f}",
        "--tau-cos", f"{tau_cos:.6f}",
        "--bench-all",
        "--out-json", str(cuda_bench_json),
    ]
    r_bench = subprocess.run(cmd_bench, capture_output=True, text=True, check=False)
    _require(r_bench.returncode == 0 and cuda_bench_json.is_file(), "CUDA_BENCH_FAIL", r_bench.stdout + r_bench.stderr)
    p1_cuda = json.loads(cuda_bench_json.read_text(encoding="utf-8"))

    logits_b1_bin = BUILD_DIR / "logits_b1_k1.bin"
    logits_b1_lcd_bin = BUILD_DIR / "logits_b1_k2_lcd.bin"
    logits_b1_k3_bin = BUILD_DIR / "logits_b1_k3_dgs.bin"
    logits_b16_bin = BUILD_DIR / "logits_b16_k1.bin"
    b1_csv = ",".join(str(x) for x in b1_seq)
    b16_csv = ",".join(str(x) for seq in b16_seqs for x in seq)
    for extra in (
        ["--prompt-ids", b1_csv, "--ple-tok-bin", str(ple_b1_bin), "--dump-logits", str(logits_b1_bin), "--dump-b", "1", "--dump-k", "1", "--dump-lm-bf16", "0"],
        ["--u4-sidecar", str(u4_sidecar_bin), "--prompt-ids", b1_csv, "--ple-tok-bin", str(ple_b1_bin), "--dump-logits", str(logits_b1_lcd_bin), "--dump-b", "1", "--dump-k", "2", "--loopcd-w", f"{best_w:.6f}", "--dump-lm-bf16", "0"],
        ["--u4-sidecar", str(u4_sidecar_bin), "--prompt-ids", b1_csv, "--ple-tok-bin", str(ple_b1_bin), "--dump-logits", str(logits_b1_k3_bin), "--dump-b", "1", "--dump-k", "3", "--dump-lm-bf16", "0"],
        ["--prompt-ids", b16_csv, "--ple-tok-bin", str(ple_b16_bin), "--dump-logits", str(logits_b16_bin), "--dump-b", "16", "--dump-k", "1", "--dump-lm-bf16", "0"],
    ):
        r_d = subprocess.run(["timeout", "-k", "5", "60", bench_bin, "--run-slgb", str(v1_slgb)] + extra,
                             capture_output=True, text=True, check=False)
        _require(r_d.returncode == 0, "DUMP_LOGITS_FAIL", r_d.stdout + r_d.stderr)

    # 3. Verify FP32 .slgb parity (K=1, K=2+U4+LoopCD, K=3+DGS, B=16) + Pillar 3 metrics & live comparison
    import torch

    parity = _verify_slgb_fp32_parity(
        v1_slgb=v1_slgb,
        h1_dir=h1_dir,
        b1_seq=b1_seq,
        b16_seqs=b16_seqs,
        logits_b1_bin=logits_b1_bin,
        logits_b1_lcd_bin=logits_b1_lcd_bin,
        logits_b1_k3_bin=logits_b1_k3_bin,
        logits_b16_bin=logits_b16_bin,
        loopcd_w_ref=best_w,
        u4_sidecar_path=u4_sidecar_bin,
    )
    tok_splits = _tokenize_splits(tok, ds, prereg)

    top8_list = p2_res["top8_list"]
    w_sweep = p2_res["w_sweep"]
    u4_alpha_norm = p2_res["u4_alpha_norm"]
    held_out = p2_res["held_out"]
    k1_ex_map = p2_res["k1_ex_map"]
    k2_raw_ex_map = p2_res["k2_raw_ex_map"]
    k2_lcd_ex_map = p2_res["k2_lcd_ex_map"]
    adaptive_ex_map = p2_res["adaptive_ex_map"]
    adaptive_k_list = p2_res["adaptive_k_list"]
    k3_stats = p2_res["k3_stats"]

    mean_k_adp = float(sum(adaptive_k_list) / max(len(adaptive_k_list), 1))
    heldout_summary = {
        "k1": {f"{s}_nll": held_out[s]["k1"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
        "k2_raw": {f"{s}_nll": held_out[s]["k2_raw"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
        "k2_u4": {f"{s}_nll": held_out[s]["k2_u4"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
        "k2_u4_loopcd": {f"{s}_nll": held_out[s]["k2_u4_loopcd"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
        "adaptive_k12": {**{f"{s}_nll": held_out[s]["adaptive_k12"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")}, "mean_k": mean_k_adp},
        "k3_dgs_qr": {f"{s}_nll": held_out[s]["k3_dgs_qr"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
    }
    paired_stats = {
        "wt2_test_k1_vs_k2_loopcd": _paired_bootstrap_and_perm(k1_ex_map["wt2_test"], k2_lcd_ex_map["wt2_test"]),
        "cd_test_k1_vs_k2_loopcd": _paired_bootstrap_and_perm(k1_ex_map["cd_test"], k2_lcd_ex_map["cd_test"]),
        "gsm_test_k1_vs_k2_loopcd": _paired_bootstrap_and_perm(k1_ex_map["gsm_test"], k2_lcd_ex_map["gsm_test"]),
        "wt2_test_k1_vs_adaptive": _paired_bootstrap_and_perm(k1_ex_map["wt2_test"], adaptive_ex_map["wt2_test"]),
        "wt2_test_k2raw_vs_k2loopcd": _paired_bootstrap_and_perm(k2_raw_ex_map["wt2_test"], k2_lcd_ex_map["wt2_test"]),
    }

    nv_arms = dict(p1_cuda["nvml_arms"])
    p3_weights = _pillar3_weight_metrics(base_snap, cap_bytes=WIRE_PLUS_LM_CAP_BYTES)
    p3_live = _run_pillar3_live_gpu(base_snap, tok_splits)

    syl_beats_all3 = bool(
        p3_live["sylvester_h16"]["wt2_test_ppl"] < p3_live["block_h4"]["wt2_test_ppl"]
        and p3_live["sylvester_h16"]["cd_test_nll"] < p3_live["block_h4"]["cd_test_nll"]
        and p3_live["sylvester_h16"]["gsm_test_nll"] < p3_live["block_h4"]["gsm_test_nll"]
    )
    sloane_beats_all3 = bool(
        p3_live["sloane_had16_3"]["wt2_test_ppl"] < p3_live["block_h4"]["wt2_test_ppl"]
        and p3_live["sloane_had16_3"]["cd_test_nll"] < p3_live["block_h4"]["cd_test_nll"]
        and p3_live["sloane_had16_3"]["gsm_test_nll"] < p3_live["block_h4"]["gsm_test_nll"]
    )
    best_rot_live = min(("block_h4", "sylvester_h16", "sloane_had16_3"), key=lambda r: p3_live[r]["wt2_test_ppl"])
    repack_triggered = False
    repack_scope_note = (
        f"Immutable SiliGemma 1.0 archive gemma4_formb_g32.slgb uses pinned Block-H4 wiring; "
        f"16x16 runtime FWHT kernels and offline Sylvester/Sloane re-packing are deferred out of V2 scope "
        f"(best_rot_live={best_rot_live}, sylvester_beats_all3={syl_beats_all3}, sloane_beats_all3={sloane_beats_all3})."
    )
    slgb_deployed = "$HOME/hf-releases/staging-siligemma-1.0/gemma4_formb_g32.slgb"

    nvml_req = prereg["nvml_telemetry_fields"]
    nvml_all_present = bool("b1_adaptive_live" in nv_arms and len(nv_arms) >= 7) and all(
        all(k in arm and float(arm[k]) > 0.0 for k in nvml_req) and float(arm.get("nvml_hz", 0.0)) >= 95.0
        for arm in nv_arms.values()
    )
def _compute_kill_gates(verdict: dict[str, Any], prereg: dict[str, Any], live_v1_slgb_sha: str) -> dict[str, bool]:
    """Unconditionally re-derive ALL 20 kill gates from raw measurements against PREREG thresholds."""
    anc = prereg["immutable_anchors"]
    gates = prereg["gates"]
    nvml_req = prereg["nvml_telemetry_fields"]

    p1 = verdict["pillar1_runtime"]
    sass = verdict["sass_ptx_audit"]
    st_gpu = verdict["selftest_gpu"]
    nv_arms = verdict["nvml_energy"]["arms"]
    par = verdict["logit_parity"]
    p2 = verdict["pillar2_recurrent"]
    k3_stats = p2["k3_double_gs_qr"]
    p3 = verdict["pillar3_hadamard_ablation"]

    nvml_all_present = bool("b1_adaptive_live" in nv_arms and len(nv_arms) >= 7 and "b1_adaptive_weighted" not in nv_arms) and all(
        all(k in arm and float(arm[k]) > 0.0 for k in nvml_req) and float(arm["nvml_hz"]) >= 95.0
        for arm in nv_arms.values()
    )
    return {
        "b1_k1_ge_135": bool(float(p1["b1_k1_g32_t128_toks"]) >= float(gates["b1_k1_toks_min"])),
        "b1_k1_ge_150_kg_gfb3": bool(float(p1["b1_k1_g32_t128_toks"]) >= float(gates["b1_k1_kg_gfb3_target_toks"])),
        "b16_k1_ge_870": bool(float(p1["b16_k1_g32_t128_toks"]) >= float(gates["b16_k1_toks_min"])),
        "b16_k1_ge_920_v2": bool(float(p1["b16_k1_g32_t128_toks"]) >= float(gates["b16_k1_v2_target_toks"])),
        "sass_regs_le_48": bool(
            int(sass["kernels"]) >= 30
            and int(sass["so_kernels"]) >= 30
            and int(sass["max_regs"]) <= int(gates["max_regs"])
            and int(sass["so_max_regs"]) <= int(gates["max_regs"])
        ),
        "sass_zero_stack_spill_ldl_stl": bool(
            int(sass["max_stack_bytes"]) == int(gates["max_stack_bytes"])
            and int(sass["max_local_bytes"]) == int(gates["max_spill_bytes"])
            and int(sass["sass_ldl_stl"]) == int(gates["max_sass_ldl_stl"])
        ),
        "zero_dynamic_alloc_1k": bool(int(p1["dynamic_vram_delta_bytes_1k"]) == 0),
        "arena_128k_le_cap": bool(
            bool(p1["p5_128k_off_verified"])
            and int(p1["p5_128k_off_bytes"]) == ARENA_P5_128K_BF16_BYTES
            and float(p1["exact_128k_alloc_mib"]) <= float(gates["max_128k_vram_mib"])
            and float(p1["arena_128k_layout_with_ecc72_mib"]) <= float(gates["max_128k_vram_mib"])
            and float(p1["device_mem_info_128k_mib"]) <= float(gates["max_128k_vram_mib"])
        ),
        "secded_iris_zero_poison": bool(
            int(p1["secded_ded_cnt"]) == 0
            and int(p1["iris_poisoned"]) == 0
            and bool(p1["iris_live_verified"])
            and int(p1["iris_check_arms_passed"]) == int(p1["iris_check_arms_total"])
            and int(p1["iris_check_arms_total"]) >= 13
            and st_gpu["secded_sec_check"] == gates["secded_sec_check"]
            and st_gpu["secded_ded_check"] == gates["secded_ded_check"]
            and st_gpu["iris_poison_check"] == gates["iris_poison_check"]
        ),
        "parity_b1_top1_and_err": bool(
            par["b1_k1"]["top1_str"] == gates["top1_match_b1_min"] and float(par["b1_k1"]["max_abs_err"]) <= float(gates["max_logit_err_b1"])
        ),
        "parity_b16_top1_and_err": bool(
            par["b16_k1"]["top1_str"] == gates["top1_match_b16_min"] and float(par["b16_k1"]["max_abs_err"]) <= float(gates["max_logit_err_b16"])
        ),
        "parity_b1_k2_loopcd_top1_and_err": bool(
            par["b1_k2_loopcd"]["top1_str"] == gates["top1_match_b1_min"] and float(par["b1_k2_loopcd"]["max_abs_err"]) <= float(gates["max_logit_err_b1"])
        ),
        "parity_b1_k3_dgs_top1_and_err": bool(
            par["b1_k3_dgs"]["top1_str"] == gates["top1_match_b1_min"] and float(par["b1_k3_dgs"]["max_abs_err"]) <= float(gates["max_logit_err_b1"])
        ),
        "non_vacuous_k2_u4_loopcd": bool(
            float(par["b1_k2_loopcd"]["max_abs_delta_vs_k1"]) > 1.0e-3 and float(p1["rho_cuda"]) > 0.0 and p1["u4_loaded"] is True
        ),
        "s97_double_gs_leak_le_1e6": bool(float(k3_stats["dgs_leak_max"]) <= float(gates["s97_orth_leak_max"])),
        "riccati_rho_damped_lt_0618": bool(
            float(k3_stats["rho_damped_token_max"]) < float(gates["riccati_rho_max"])
            and float(k3_stats["rho_damped_batch_median_max"]) < float(gates["riccati_rho_max"])
        ),
        "pure_q_had_3of3": bool(p3["pure_q_orth_checks"] == "3/3"),
        "pareto_15550_within_cap": bool(
            bool(p3["pareto_15550"]["within_cap"])
            and int(p3["pareto_15550"]["allocated_bytes"]) <= int(p3["pareto_15550"]["cap_bytes"])
            and int(p3["tensors_evaluated"]) == 277
            and int(p3["pareto_15550"]["tensor_counts"]["total"]) == 277
        ),
        "nvml_100hz_all_arms_present": bool(nvml_all_present),
        "v1_slgb_unmodified": bool(verdict["v1_slgb_sha256"] == anc["v1_slgb_sha256"] and live_v1_slgb_sha == anc["v1_slgb_sha256"]),
    }


def _run_live_gpu_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    """Single clean live GPU run: P2 calibration -> isolated CUDA sole-occupant bench/dumps -> P1 parity + P3 -> flush."""
    anc = prereg["immutable_anchors"]
    v1_slgb = HOME_DIR / anc["v1_slgb_rel"]
    h1_dir = HOME_DIR / anc["h1_dir_rel"]
    base_snap = HOME_DIR / anc["base_snap_rel"]
    bench_bin = str(BUILD_DIR / "siligemma_v2_bench")
    ds = _load_and_verify_datasets(prereg)
    pq_orth = _check_pure_q_hadamard_and_pareto()

    sass_audit = _parse_audit_sass_and_build(rebuild=True)

    r_selftest_gpu = subprocess.run(["timeout", "-k", "5", "60", bench_bin, "--selftest-gpu"], capture_output=True, text=True, check=False)
    _require(r_selftest_gpu.returncode == 0 and "GPU_SELFTEST_PASS" in r_selftest_gpu.stdout, "LIVE_GPU_SELFTEST", r_selftest_gpu.stdout + r_selftest_gpu.stderr)
    st_line = r_selftest_gpu.stdout.strip().splitlines()[-1]
    m_st = re.search(r"max_ulp=(\d+).*?sec=(\d+/\d+)\s+ecc_sec=(\d+/\d+).*?ded=(\d+/\d+)\s+iris=(\d+/\d+)", st_line)
    _require(m_st is not None, "GPU_SELFTEST_PARSE", f"Could not parse GPU_SELFTEST_PASS: {st_line}")
    selftest_gpu_stats = {
        "max_ulp": int(m_st.group(1)),
        "secded_sec_check": m_st.group(2),
        "ecc_sec_check": m_st.group(3),
        "secded_ded_check": m_st.group(4),
        "iris_poison_check": m_st.group(5),
    }

    u4_sidecar_bin = BUILD_DIR / "u4_sidecar.bin"
    p2_results_json = BUILD_DIR / "p2_results.json"
    ple_b1_bin = BUILD_DIR / "ple_b1.bin"
    ple_b16_bin = BUILD_DIR / "ple_b16.bin"
    cuda_bench_json = BUILD_DIR / "v2_cuda_bench.json"
    logits_b1_bin = BUILD_DIR / "logits_b1_k1.bin"
    logits_b1_lcd_bin = BUILD_DIR / "logits_b1_k2_lcd.bin"
    logits_b1_k3_bin = BUILD_DIR / "logits_b1_k3_dgs.bin"
    logits_b16_bin = BUILD_DIR / "logits_b16_k1.bin"
    temp_files = [
        u4_sidecar_bin, p2_results_json, ple_b1_bin, ple_b16_bin, cuda_bench_json,
        logits_b1_bin, logits_b1_lcd_bin, logits_b1_k3_bin, logits_b16_bin,
    ]

    try:
        # 1. Calibrate Pillar 2 + export SLU4 sidecar in clean subprocess BEFORE parent touches CUDA
        r_p2 = subprocess.run(
            [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--internal-p2-gpu", "--out-p2-dir", str(BUILD_DIR)],
            capture_output=True, text=True, check=False,
        )
        _require(r_p2.returncode == 0, "P2_SUBPROCESS_FAIL", r_p2.stdout + r_p2.stderr)
        p2_res = json.loads(p2_results_json.read_text(encoding="utf-8"))
        best_w = float(p2_res["best_w"])
        tau_sr = float(p2_res["tau_sr"])
        tau_cos = float(p2_res["tau_cos"])

        from transformers import AutoTokenizer

        tok = AutoTokenizer.from_pretrained(str(base_snap), local_files_only=True)
        _require(int(getattr(tok, "bos_token_id", -1) or -1) == GEMMA4_BOS_ID, "BOS_GUARD", "bos_token_id != 2")
        p_ids_raw = [int(x) for x in tok("Explain the Hadamard transform cleanly.", add_special_tokens=False)["input_ids"]]
        b1_seq = enforce_bos_prefix(p_ids_raw)[:6]
        _require(len(b1_seq) == 6, "B1_SEQ", "bad B=1 seq")
        verify_seq_bos(b1_seq)
        b16_seqs: list[list[int]] = []
        for b_i in range(16):
            s_ids = enforce_bos_prefix([107 + (b_i % 37), 500 + (b_i * 19) % 2000])
            verify_seq_bos(s_ids)
            b16_seqs.append(s_ids)

        _extract_ple_bin_numpy(h1_dir, [b1_seq], ple_b1_bin)
        _extract_ple_bin_numpy(h1_dir, b16_seqs, ple_b16_bin)

        # 2. Pure C++/CUDA sole-occupant benchmark (--bench-all) + 4x logit dumps (with timeout -k 5 guards)
        cmd_bench = [
            "timeout", "-k", "5", "120",
            bench_bin,
            "--run-slgb", str(v1_slgb),
            "--u4-sidecar", str(u4_sidecar_bin),
            "--loopcd-w", f"{best_w:.6f}",
            "--tau-sr", f"{tau_sr:.6f}",
            "--tau-cos", f"{tau_cos:.6f}",
            "--bench-all",
            "--out-json", str(cuda_bench_json),
        ]
        r_bench = subprocess.run(cmd_bench, capture_output=True, text=True, check=False)
        _require(r_bench.returncode == 0 and cuda_bench_json.is_file(), "CUDA_BENCH_FAIL", r_bench.stdout + r_bench.stderr)
        p1_cuda = json.loads(cuda_bench_json.read_text(encoding="utf-8"))

        b1_csv = ",".join(str(x) for x in b1_seq)
        b16_csv = ",".join(str(x) for seq in b16_seqs for x in seq)
        for extra in (
            ["--prompt-ids", b1_csv, "--ple-tok-bin", str(ple_b1_bin), "--dump-logits", str(logits_b1_bin), "--dump-b", "1", "--dump-k", "1", "--dump-lm-bf16", "0"],
            ["--u4-sidecar", str(u4_sidecar_bin), "--prompt-ids", b1_csv, "--ple-tok-bin", str(ple_b1_bin), "--dump-logits", str(logits_b1_lcd_bin), "--dump-b", "1", "--dump-k", "2", "--loopcd-w", f"{best_w:.6f}", "--dump-lm-bf16", "0"],
            ["--u4-sidecar", str(u4_sidecar_bin), "--prompt-ids", b1_csv, "--ple-tok-bin", str(ple_b1_bin), "--dump-logits", str(logits_b1_k3_bin), "--dump-b", "1", "--dump-k", "3", "--dump-lm-bf16", "0"],
            ["--prompt-ids", b16_csv, "--ple-tok-bin", str(ple_b16_bin), "--dump-logits", str(logits_b16_bin), "--dump-b", "16", "--dump-k", "1", "--dump-lm-bf16", "0"],
        ):
            r_d = subprocess.run(["timeout", "-k", "5", "60", bench_bin, "--run-slgb", str(v1_slgb)] + extra,
                                 capture_output=True, text=True, check=False)
            _require(r_d.returncode == 0 and "iris_verified=1" in r_d.stdout, "DUMP_LOGITS_FAIL", r_d.stdout + r_d.stderr)

        # 3. Verify FP32 .slgb parity (K=1, K=2+U4+LoopCD, K=3+DGS, B=16) + Pillar 3 metrics & live comparison
        import torch

        parity = _verify_slgb_fp32_parity(
            v1_slgb=v1_slgb,
            h1_dir=h1_dir,
            b1_seq=b1_seq,
            b16_seqs=b16_seqs,
            logits_b1_bin=logits_b1_bin,
            logits_b1_lcd_bin=logits_b1_lcd_bin,
            logits_b1_k3_bin=logits_b1_k3_bin,
            logits_b16_bin=logits_b16_bin,
            loopcd_w_ref=best_w,
            u4_sidecar_path=u4_sidecar_bin,
        )
        tok_splits = _tokenize_splits(tok, ds, prereg)

        top8_list = p2_res["top8_list"]
        w_sweep = p2_res["w_sweep"]
        u4_alpha_norm = p2_res["u4_alpha_norm"]
        held_out = p2_res["held_out"]
        k1_ex_map = p2_res["k1_ex_map"]
        k2_raw_ex_map = p2_res["k2_raw_ex_map"]
        k2_lcd_ex_map = p2_res["k2_lcd_ex_map"]
        adaptive_ex_map = p2_res["adaptive_ex_map"]
        adaptive_k_list = p2_res["adaptive_k_list"]
        k3_stats = p2_res["k3_stats"]

        mean_k_adp = float(sum(adaptive_k_list) / max(len(adaptive_k_list), 1))
        heldout_summary = {
            "nll_weighting": "uniform_token_weighted",
            "k1": {f"{s}_nll": held_out[s]["k1"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
            "k2_raw": {f"{s}_nll": held_out[s]["k2_raw"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
            "k2_u4": {f"{s}_nll": held_out[s]["k2_u4"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
            "k2_u4_loopcd": {f"{s}_nll": held_out[s]["k2_u4_loopcd"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
            "adaptive_k12": {**{f"{s}_nll": held_out[s]["adaptive_k12"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")}, "mean_k": mean_k_adp},
            "k3_dgs_qr": {f"{s}_nll": held_out[s]["k3_dgs_qr"]["nll"] for s in ("wt2_test", "cd_test", "gsm_test")},
        }
        paired_stats = {
            "wt2_test_k1_vs_k2_loopcd": _paired_bootstrap_and_perm(k1_ex_map["wt2_test"], k2_lcd_ex_map["wt2_test"]),
            "cd_test_k1_vs_k2_loopcd": _paired_bootstrap_and_perm(k1_ex_map["cd_test"], k2_lcd_ex_map["cd_test"]),
            "gsm_test_k1_vs_k2_loopcd": _paired_bootstrap_and_perm(k1_ex_map["gsm_test"], k2_lcd_ex_map["gsm_test"]),
            "wt2_test_k1_vs_adaptive": _paired_bootstrap_and_perm(k1_ex_map["wt2_test"], adaptive_ex_map["wt2_test"]),
            "wt2_test_k2raw_vs_k2loopcd": _paired_bootstrap_and_perm(k2_raw_ex_map["wt2_test"], k2_lcd_ex_map["wt2_test"]),
        }

        nv_arms = dict(p1_cuda["nvml_arms"])
        p3_weights = _pillar3_weight_metrics(base_snap, cap_bytes=WIRE_PLUS_LM_CAP_BYTES)
        p3_live = _run_pillar3_live_gpu(base_snap, tok_splits)

        syl_beats_all3 = bool(
            p3_live["sylvester_h16"]["wt2_test_ppl"] < p3_live["block_h4"]["wt2_test_ppl"]
            and p3_live["sylvester_h16"]["cd_test_nll"] < p3_live["block_h4"]["cd_test_nll"]
            and p3_live["sylvester_h16"]["gsm_test_nll"] < p3_live["block_h4"]["gsm_test_nll"]
        )
        sloane_beats_all3 = bool(
            p3_live["sloane_had16_3"]["wt2_test_ppl"] < p3_live["block_h4"]["wt2_test_ppl"]
            and p3_live["sloane_had16_3"]["cd_test_nll"] < p3_live["block_h4"]["cd_test_nll"]
            and p3_live["sloane_had16_3"]["gsm_test_nll"] < p3_live["block_h4"]["gsm_test_nll"]
        )
        best_rot_live = min(("block_h4", "sylvester_h16", "sloane_had16_3"), key=lambda r: p3_live[r]["wt2_test_ppl"])
        pareto_beats = float(p3_weights["pareto_15550"]["mse_delta_pct"]) < 0.0
        repack_triggered = bool(sloane_beats_all3 or pareto_beats)
        pack_time_s = 0.0
        if repack_triggered:
            _require(False, "REPACK_16X16_DEFERRED", "16x16 Sloane/Pareto packer requires explicit V2 repack path")

        repack_scope_note = (
            f"Immutable SiliGemma 1.0 archive gemma4_formb_g32.slgb uses pinned Block-H4 wiring; "
            f"16x16 runtime FWHT kernels and offline Sylvester/Sloane re-packing are deferred out of V2 scope "
            f"(best_rot_live={best_rot_live}, sylvester_beats_all3={syl_beats_all3}, sloane_beats_all3={sloane_beats_all3})."
        )
        slgb_deployed = "$HOME/hf-releases/staging-siligemma-1.0/gemma4_formb_g32.slgb"
        live_v1_slgb_sha = _sha256_file(v1_slgb)

        verdict: dict[str, Any] = {
            "track": prereg["track"],
            "experiment_id": prereg["experiment_id"],
            "model": "SiliGemma V2",
            "provenance_tag": prereg["provenance_tag"],
            "energy_disclaimer": prereg["energy_disclaimer"],
            "upload_authorized": False,
            "prereg_sha256": EXPECTED_PREREG_SHA256,
            "arch_sha256": EXPECTED_ARCH_SHA256,
            "v1_slgb_sha256": anc["v1_slgb_sha256"],
            "v1_slgb_bytes": int(anc["v1_slgb_bytes"]),
            "h1_config_sha256": anc["h1_config_sha256"],
            "h1_model_safetensors_sha256": anc["h1_model_safetensors_sha256"],
            "base_config_sha256": anc["base_config_sha256"],
            "dataset_anchors": prereg["dataset_anchors"],
            "v1_baseline": prereg["v1_baseline"],
            "sass_ptx_audit": sass_audit,
            "selftest_gpu": selftest_gpu_stats,
            "pillar1_runtime": {k: v for k, v in p1_cuda.items() if k != "nvml_arms"},
            "nvml_energy": {
                "energy_control_tag": prereg["provenance_tag"],
                "energy_disclaimer": prereg["energy_disclaimer"],
                "arms": nv_arms,
            },
            "logit_parity": parity,
            "pillar2_recurrent": {
                "goodfire_guard_dims": list(GOODFIRE_GUARD_DIMS),
                "goodfire_outlier_dims_top8": top8_list,
                "u4_loopcd_cal": {"loopcd_w_opt": float(best_w), "cal_w_sweep_joint": w_sweep, "u4_alpha_norm": float(u4_alpha_norm)},
                "adaptive_thresholds": {"tau_sr": tau_sr, "tau_cos": tau_cos},
                "heldout_metrics": heldout_summary,
                "paired_stats": paired_stats,
                "k3_double_gs_qr": k3_stats,
            },
            "pillar3_hadamard_ablation": {
                "pure_q_orth_checks": f"{pq_orth['orth_checks_passed']}/3",
                "tensors_evaluated": p3_weights["tensors_evaluated"],
                "weight_277_stats": p3_weights["weight_277_stats"],
                "pareto_15550": p3_weights["pareto_15550"],
                "live_heldout_eval": p3_live,
                "best_rotation_live": best_rot_live,
                "sylvester_beats_block_h4_all3": syl_beats_all3,
                "sloane_beats_block_h4_all3": sloane_beats_all3,
                "repack_triggered": repack_triggered,
                "pack_time_s": float(pack_time_s),
                "repack_scope_note": repack_scope_note,
                "slgb_deployed_path": slgb_deployed,
            },
        }
        kill_gates = _compute_kill_gates(verdict, prereg, live_v1_slgb_sha=live_v1_slgb_sha)
        all_pass = all(kill_gates.values())
        verdict["kill_gates"] = kill_gates
        verdict["verdict"] = "PASS" if all_pass else "FAIL"

        # Atomically flush V2_VERDICT.json + V2_REPORT.md BEFORE CUDA teardown & VRAM-zero assertion
        _write_json_strict(VERDICT_PATH, verdict)
        _atomic_write_text(REPORT_PATH, _build_report_md(verdict))

        gc.collect()
        torch.cuda.empty_cache()
        _require(int(torch.cuda.memory_allocated()) == 0, "VRAM_LEAK_EXIT", f"allocated={torch.cuda.memory_allocated()}")
        return verdict
    finally:
        for tf in temp_files:
            if tf.exists():
                tf.unlink()


def _check_artifacts_flow(
    prereg: dict[str, Any],
    verdict_path: Path,
    report_path: Path = REPORT_PATH,
    require_clean_build: bool = True,
) -> dict[str, Any]:
    """Offline artifact, hygiene, schema, unconditional PREREG gate re-derivation, and anchor verification (--check, 3x -I deterministic)."""
    hygiene = _check_repo_hygiene(require_clean_build=require_clean_build)
    ast_res = _audit_python_ast_scopes([TRACK_DIR / "verify_s187_siligemma_v2.py", TRACK_DIR / "test_s187_cpu.py"])
    _require(verdict_path.is_file() and report_path.is_file(), "MISSING_OUT", "Verdict or Report missing")
    v = json.loads(verdict_path.read_text(encoding="utf-8"))
    rep_txt = report_path.read_text(encoding="utf-8")

    # Unconditionally require every PREREG top-level key and cross-field match (zero optional skips)
    for req_p in (
        "track", "experiment_id", "provenance_tag", "architecture_doc_sha256",
        "immutable_anchors", "dataset_anchors", "v1_baseline", "gates",
        "nvml_telemetry_fields", "energy_disclaimer",
    ):
        _require(req_p in prereg, "PREREG_KEY", f"Missing PREREG key {req_p}")
    anc = prereg["immutable_anchors"]
    _require(v["track"] == prereg["track"], "V_TRACK", "track mismatch")
    _require(v["experiment_id"] == prereg["experiment_id"], "V_EXP", "experiment_id mismatch")
    _require(v["prereg_sha256"] == EXPECTED_PREREG_SHA256, "V_PREREG_SHA", "prereg_sha256 mismatch")
    _require(v["arch_sha256"] == prereg["architecture_doc_sha256"] == EXPECTED_ARCH_SHA256, "V_ARCH_SHA", "arch_sha256 mismatch")
    _require(v["v1_slgb_sha256"] == anc["v1_slgb_sha256"], "V_SLGB_SHA", "v1_slgb_sha256 mismatch")
    _require(int(v["v1_slgb_bytes"]) == int(anc["v1_slgb_bytes"]), "V_SLGB_BYTES", "v1_slgb_bytes mismatch")
    _require(v["h1_config_sha256"] == anc["h1_config_sha256"], "V_H1_CFG_SHA", "h1_config_sha256 mismatch")
    _require(v["h1_model_safetensors_sha256"] == anc["h1_model_safetensors_sha256"], "V_H1_ST_SHA", "h1_model_safetensors_sha256 mismatch")
    _require(v["base_config_sha256"] == anc["base_config_sha256"], "V_BASE_CFG_SHA", "base_config_sha256 mismatch")
    _require(v["dataset_anchors"] == prereg["dataset_anchors"], "V_DA", "dataset_anchors mismatch")
    _require(v["v1_baseline"] == prereg["v1_baseline"], "V_BASE", "v1_baseline mismatch")
    _require(v["upload_authorized"] is False, "V_UPLOAD_AUTH", "must be False")
    _require(v["provenance_tag"] == prereg["provenance_tag"] == "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "V_PROV", "unexpected tag")
    _require(v["energy_disclaimer"] == prereg["energy_disclaimer"], "V_DISC", "disclaimer mismatch")
    _require(prereg["energy_disclaimer"] in rep_txt and "UNCONTROLLED_LAPTOP_NOT_CLAIMED" in rep_txt, "REP_DISC", "missing disclaimer in report")

    p1 = v["pillar1_runtime"]
    _require(p1["p5_128k_off_verified"] is True and int(p1["p5_128k_off_bytes"]) == ARENA_P5_128K_BF16_BYTES, "V_P5_OFF", "bad p5_off check")
    _require(int(p1["arena_128k_layout_with_ecc72_bytes"]) == ARENA_128K_LAYOUT_WITH_ECC72_BYTES, "V_ARENA_ECC72", "bad arena+ecc72 bytes")
    _require(
        int(p1["arena_128k_layout_with_ecc72_bytes"]) - int(p1["exact_128k_alloc_bytes"]) == int(p1["arena_vs_live_malloc_delta_bytes"]),
        "V_ARENA_DELTA",
        "arena vs live malloc delta inconsistent",
    )
    _require(p1["arena_128k_vram_mib"] == p1["exact_128k_alloc_mib"], "V_ARENA_MIB", "arena_128k_vram_mib != exact_128k_alloc_mib")
    _require(
        p1["iris_live_verified"] is True
        and int(p1["iris_check_arms_passed"]) == int(p1["iris_check_arms_total"])
        and int(p1["iris_check_arms_total"]) >= 13,
        "V_IRIS_LIVE",
        f"iris_live_verified={p1['iris_live_verified']} ({p1['iris_check_arms_passed']}/{p1['iris_check_arms_total']})",
    )
    _require(float(p1["rho_cuda"]) > 0.0 and p1["u4_loaded"] is True, "V_RHO_CUDA", "rho_cuda must be > 0 with U4 loaded")

    arms = v["nvml_energy"]["arms"]
    for arm_nm, arm in arms.items():
        b_arm = 16.0 if arm_nm.startswith("b16_") else 1.0
        exp_toks = (1000.0 * b_arm) / float(arm["ms"])
        _require(abs(float(arm["toks"]) - exp_toks) <= 0.05 * exp_toks, "V_ARM_TOKS", f"{arm_nm}: toks={arm['toks']} vs {exp_toks}")
        ej = float(arm["energy_j_per_tok"]) * float(arm["energy_tok_per_j"])
        _require(abs(ej - 1.0) <= 1.0e-3, "V_ARM_ENERGY", f"{arm_nm}: J/tok*tok/J={ej}")

    p2 = v["pillar2_recurrent"]
    _require(p2["goodfire_guard_dims"] == list(GOODFIRE_GUARD_DIMS), "V_GOODFIRE_DIMS", "goodfire_guard_dims mismatch")
    _require([int(x["dim"]) for x in p2["goodfire_outlier_dims_top8"][:4]] == list(GOODFIRE_GUARD_DIMS), "V_TOP4_DIMS", "top4 outlier dims mismatch")
    _require(p2["heldout_metrics"]["nll_weighting"] == "uniform_token_weighted", "V_NLL_WEIGHT", "nll_weighting must be uniform_token_weighted")
    k3 = p2["k3_double_gs_qr"]
    _require(abs(float(k3["gamma_k3"]) - GAMMA_K3) < 1.0e-9, "V_GAMMA_K3", f"gamma_k3={k3['gamma_k3']} != {GAMMA_K3}")

    p3 = v["pillar3_hadamard_ablation"]
    _require(
        p3["repack_triggered"] == (bool(p3["sloane_beats_block_h4_all3"]) or float(p3["pareto_15550"]["mse_delta_pct"]) < 0.0),
        "V_REPACK_TRIG",
        "repack_triggered inconsistent with ablation/pareto outcomes",
    )

    _require(
        f"{p1['b1_k1_g32_t128_toks']:.2f}" in rep_txt
        and f"{p1['b16_k1_g32_t128_toks']:.2f}" in rep_txt
        and f"{p1['exact_128k_alloc_mib']:.2f}" in rep_txt
        and f"{k3['rho_damped_token_max']:.4f}" in rep_txt
        and f"{p2['heldout_metrics']['adaptive_k12']['gsm_test_nll']:.4f}" in rep_txt,
        "REP_MATCH",
        "Report numbers mismatch JSON",
    )

    live_v1_slgb_sha = _sha256_file(HOME_DIR / anc["v1_slgb_rel"])
    recomputed_kg = _compute_kill_gates(v, prereg, live_v1_slgb_sha=live_v1_slgb_sha)
    kg = v["kill_gates"]
    _require(set(kg.keys()) == set(recomputed_kg.keys()) and len(kg) == 20, "V_KG_KEYS", f"kill_gates keys mismatch: {sorted(kg.keys())}")
    for gname, exp_bool in recomputed_kg.items():
        _require(type(kg[gname]) is bool and kg[gname] is exp_bool, "V_KG_MISMATCH", f"Gate {gname}: stored={kg[gname]} != recomputed={exp_bool}")
    expected_verdict = "PASS" if all(recomputed_kg.values()) else "FAIL"
    _require(v["verdict"] == expected_verdict, "V_VERDICT_CONSISTENCY", f"{v['verdict']} != {expected_verdict}")
    return {
        "mode": "check",
        "status": "PASS",
        "verdict": v["verdict"],
        "kill_gates": kg,
        "hygiene_scanned_count": len(hygiene["scanned"]),
        "ast_scopes_checked": ast_res["scopes_checked"],
        "elf_count": hygiene["elf_count"],
        "weights_count": hygiene["weights_count"],
        "pycache_count": hygiene["pycache_count"],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="SiliGemma V2 (Track S187) Verification Suite")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--internal-p2-gpu", action="store_true")
    parser.add_argument("--out-p2-dir", default=str(BUILD_DIR))
    parser.add_argument("--check", nargs="?", const=str(VERDICT_PATH), default=None)
    args = parser.parse_args()

    prereg = _load_and_verify_prereg(verify_large_blobs=bool(args.run_live_gpu or args.internal_p2_gpu or args.check is not None))
    if args.check is not None:
        res = _check_artifacts_flow(prereg, Path(args.check))
    elif args.internal_p2_gpu:
        res = _internal_p2_gpu_flow(prereg, Path(args.out_p2_dir))
    elif args.torch_selftest:
        res = _torch_selftest_flow(prereg)
    elif args.run_live_gpu:
        v = _run_live_gpu_flow(prereg)
        res = {"mode": "run-live-gpu", "status": "PASS", "verdict": v["verdict"], "kill_gates": v["kill_gates"]}
    else:
        res = _cpu_selftest_flow(prereg)
    print(json.dumps(res, sort_keys=True))
    return 0 if res.get("status") == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
