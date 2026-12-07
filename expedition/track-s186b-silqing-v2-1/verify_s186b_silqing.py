#!/usr/bin/env python3
"""Track S186b / EXP-Q86b-V2.1 (Silqing V2.1 Pareto Fusion) Verification Suite."""

from __future__ import annotations

import argparse
import ast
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
import time
from typing import Any


HOME_DIR = Path.home()
TRACK_DIR = Path(__file__).resolve().parent
STAGE1_DIR = TRACK_DIR.parent / "track-s185-silqing-formb-native"
STAGE2_V1_DIR = TRACK_DIR.parent / "track-s185b-silqing-formb-s2"
STAGE2_V2_DIR = TRACK_DIR.parent / "track-s186-silqing-v2"
PREREG_PATH = TRACK_DIR / "PREREG_W22_SILQING_V2_1.json"
ARCH_PATH = TRACK_DIR / "ARCHITECTURE_SILQING_V2_1.md"
FORM_A_DIR = HOME_DIR / "hf-releases" / "staging-siliinkling-2-mini-forma"
SLQI_PATH = HOME_DIR / "hf-releases" / "staging-silqing-1.0" / "inkling2_formb.slqi"
BUILD_DIR = Path("/tmp/s186b_build")
PARTIAL_METRICS_PATH = TRACK_DIR / "partial_metrics.json"
VERDICT_PATH = TRACK_DIR / "V2_1_VERDICT.json"
REPORT_PATH = TRACK_DIR / "V2_1_REPORT.md"

EXPECTED_PREREG_SHA256 = "1ec765bc1de043b36667bb0a9f082f9b9292e1366cbff9bce5ef31cbe2e7ac52"
EXPECTED_ARCH_SHA256 = "a18c3fbc7562e33cd475db5e641e2bcef197020903f34fc220c1d199b8d5f73c"
PRIOR_R2_PREREG_SHA256 = "8c800256b1da258f46127b2a9fb4ebee4f679864c6d7b75a8a64a940a9e48936"
PRIOR_R2_ARCH_SHA256 = "68ac069fe99c6151b24d66cff32fe6bfa301f1adccae983862f54d07503408e5"
EXPECTED_S1_PREREG_SHA256 = "cb758f1fbc101a2bad113779f05708a76eb04221d07a0f4bfb9aab8ed55ee90d"
EXPECTED_V1_PREREG_SHA256 = "2ec15518fea680cb94d23c25d205a79a0b25934a10ecbbdbc84c893c2766f5ff"
EXPECTED_V1_VERDICT_SHA256 = "45ddafef4a30456509350b9c53d3e53c561a0dc8a264d36dfc4bc48632c862e7"
EXPECTED_V2_PREREG_SHA256 = "bf465b047fa8284db1ddc01ea308b97e3895823743abcdc639a0929bf7170ed4"
EXPECTED_V2_VERDICT_SHA256 = "f00841aabe99d656e1d646d5f5ba6c50003ec3e1f756fd1f1f4649696271115b"
EXPECTED_SLQI_SHA256 = "87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf"
EXPECTED_SLQI_BYTES = 12067738528

S183C_BASELINE_NLL = {"countdown": 1.490299, "gsm8k": 1.283221, "wikitext2": 2.886044}
ENERGY_CONTROL_TAG = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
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
VRAM_CAP_BYTES = 6657199308


def _require(cond: bool, code: str, msg: str) -> None:
    """Fail-closed invariant check without using Python assert statements."""
    if not cond:
        raise ValueError(f"[{code}] {msg}")


def _sha256_file(path: Path) -> str:
    """Compute buffered SHA256 hex digest of a file."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            blk = f.read(8 * 1024 * 1024)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _sanitize_home_str(val: Path | str) -> str:
    """Replace local user home prefix with $HOME for portable audit logs."""
    s = str(val)
    h = str(HOME_DIR)
    return s.replace(h, "$HOME") if h and h != "$HOME" else s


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
    """Serialize JSON strictly rejecting NaN/Inf and home-path leaks."""
    payload = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    h = str(HOME_DIR)
    if h and h != "$HOME":
        _require(h not in payload, "HOME_LEAK_JSON", f"Home prefix leaked in {path.name}")
    _atomic_write_text(path, payload)


def _load_and_verify_prereg() -> dict[str, Any]:
    """Load locked Stage-2 preregistration and verify Stage-2/Stage-1 SHA256 anchors."""
    _require(PREREG_PATH.is_file() and ARCH_PATH.is_file(), "MISSING_DOC", "Prereg or Architecture doc missing")
    p_sha = _sha256_file(PREREG_PATH)
    a_sha = _sha256_file(ARCH_PATH)
    _require(p_sha == EXPECTED_PREREG_SHA256, "PREREG_SHA", f"prereg sha={p_sha}")
    _require(a_sha == EXPECTED_ARCH_SHA256, "ARCH_SHA", f"arch sha={a_sha}")
    prereg = json.loads(PREREG_PATH.read_text(encoding="utf-8"))
    _require(prereg.get("architecture_sha256") == EXPECTED_ARCH_SHA256, "PREREG_ARCH_LINK", "arch link mismatch")
    _require(
        prereg.get("governance", {}).get("energy_power_status") == ENERGY_CONTROL_TAG,
        "PREREG_ENERGY_TAG",
        "unexpected energy tag",
    )
    _require(
        prereg.get("governance", {}).get("energy_disclaimer") == ENERGY_DISCLAIMER,
        "PREREG_DISCLAIMER",
        "unexpected disclaimer",
    )
    s1_prereg = STAGE1_DIR / "PREREG_W22_SILQING_FORMB.json"
    _require(s1_prereg.is_file(), "S1_MISSING", "Immutable Stage-1 prereg missing")
    _require(_sha256_file(s1_prereg) == EXPECTED_S1_PREREG_SHA256, "S1_TAMPER", "Stage-1 prereg SHA mismatch")
    v1_prereg = STAGE2_V1_DIR / "PREREG_W22_SILQING_S2.json"
    v1_verdict = STAGE2_V1_DIR / "STAGE2_VERDICT.json"
    _require(v1_prereg.is_file() and v1_verdict.is_file(), "V1_MISSING", "Immutable Stage-2 V1 files missing")
    _require(_sha256_file(v1_prereg) == EXPECTED_V1_PREREG_SHA256, "V1_PREREG_TAMPER", "Stage-2 V1 prereg SHA mismatch")
    _require(_sha256_file(v1_verdict) == EXPECTED_V1_VERDICT_SHA256, "V1_VERDICT_TAMPER", "Stage-2 V1 verdict SHA mismatch")
    v2_prereg = STAGE2_V2_DIR / "PREREG_W22_SILQING_V2.json"
    v2_verdict = STAGE2_V2_DIR / "V2_VERDICT.json"
    _require(v2_prereg.is_file() and v2_verdict.is_file(), "V2_MISSING", "Immutable Stage-2 V2 files missing")
    _require(_sha256_file(v2_prereg) == EXPECTED_V2_PREREG_SHA256, "V2_PREREG_TAMPER", "Stage-2 V2 prereg SHA mismatch")
    _require(_sha256_file(v2_verdict) == EXPECTED_V2_VERDICT_SHA256, "V2_VERDICT_TAMPER", "Stage-2 V2 verdict SHA mismatch")
    return prereg


def _const_str_expr(node: ast.AST) -> str | None:
    """Fold constant string literals, concatenations, and constant f-strings."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        lhs = _const_str_expr(node.left)
        rhs = _const_str_expr(node.right)
        if lhs is not None and rhs is not None:
            return lhs + rhs
    if isinstance(node, ast.JoinedStr):
        parts: list[str] = []
        for v in node.values:
            if isinstance(v, ast.Constant) and isinstance(v.value, str):
                parts.append(v.value)
            elif isinstance(v, ast.FormattedValue) and not v.format_spec and v.conversion == -1:
                sub = _const_str_expr(v.value)
                if sub is None:
                    return None
                parts.append(sub)
            else:
                return None
        return "".join(parts)
    return None


def _scan_backprop_calls_py(txt: str, filename: str = "<mem>") -> int:
    """Count AST backprop/autograd.grad calls, aliases, and constant-folded getattr traps."""
    bw_attr = "back" + "ward"
    ag_mod = "auto" + "grad"
    tree = ast.parse(txt, filename=filename)
    ag_aliases: set[str] = {ag_mod}
    imported_hits = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name == ag_mod or al.name.endswith("." + ag_mod):
                    ag_aliases.add(al.asname or al.name.split(".")[-1])
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod == ag_mod or mod.endswith("." + ag_mod):
                for al in node.names:
                    if al.name in (bw_attr, "grad"):
                        imported_hits += 1
            elif mod.split(".")[0] == "torch":
                for al in node.names:
                    if al.name == ag_mod:
                        ag_aliases.add(al.asname or ag_mod)
        elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            val = node.value
            if isinstance(val, ast.Attribute) and val.attr == ag_mod:
                ag_aliases.add(node.targets[0].id)
            elif isinstance(val, ast.Name) and val.id in ag_aliases:
                ag_aliases.add(node.targets[0].id)

    hits = imported_hits
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            if node.attr == bw_attr:
                hits += 1
            elif node.attr == "grad":
                base = node.value
                if (isinstance(base, ast.Attribute) and base.attr == ag_mod) or (
                    isinstance(base, ast.Name) and base.id in ag_aliases
                ):
                    hits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == bw_attr:
                hits += 1
            elif isinstance(fn, ast.Name) and fn.id == "getattr" and len(node.args) >= 2:
                attr_s = _const_str_expr(node.args[1])
                if attr_s in (bw_attr, ag_mod):
                    hits += 1
                elif attr_s == "grad":
                    target = node.args[0]
                    if (isinstance(target, ast.Attribute) and target.attr == ag_mod) or (
                        isinstance(target, ast.Name) and target.id in ag_aliases
                    ):
                        hits += 1
    return hits


def _strip_c_comments_and_strings(txt: str) -> str:
    """Strip C/CUDA // comments, /* */ comments, and string/char literals safely."""
    out: list[str] = []
    i = 0
    n = len(txt)
    while i < n:
        c = txt[i]
        nxt = txt[i + 1] if i + 1 < n else ""
        if c == "/" and nxt == "/":
            i += 2
            while i < n and txt[i] != "\n":
                i += 1
            out.append(" ")
        elif c == "/" and nxt == "*":
            i += 2
            while i + 1 < n and not (txt[i] == "*" and txt[i + 1] == "/"):
                if txt[i] == "\n":
                    out.append("\n")
                i += 1
            i += 2 if i + 1 < n else 1
            out.append(" ")
        elif c in ('"', "'"):
            q = c
            i += 1
            while i < n:
                if txt[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if txt[i] == q:
                    i += 1
                    break
                i += 1
            out.append(" ")
        else:
            out.append(c)
            i += 1
    return "".join(out)


def _scan_backprop_calls_c(txt: str) -> int:
    """Count comment/string-stripped C/CUDA backprop calls including whitespace before '('."""
    stripped = _strip_c_comments_and_strings(txt)
    c_call_pat = re.compile(r"\b" + ("back" + "ward") + r"\s*\(")
    return len(c_call_pat.findall(stripped))


def _scan_backprop_free_sources(root_dir: Path) -> int:
    """Scan tracked Python AST calls and comment-stripped C/CUDA sources for backprop invocations."""
    c_exts = {".c", ".cpp", ".cu", ".cuh", ".hpp", ".h"}
    hits = 0
    for p in sorted(root_dir.rglob("*")):
        if ".git" in p.parts or not p.is_file():
            continue
        rel = p.relative_to(root_dir).as_posix()
        if p.suffix == ".py":
            hits += _scan_backprop_calls_py(p.read_text(encoding="utf-8"), filename=rel)
        elif p.suffix in c_exts:
            hits += _scan_backprop_calls_c(p.read_text(encoding="utf-8", errors="replace"))
    return hits


def _check_repo_hygiene(require_clean_build: bool = False) -> dict[str, Any]:
    """Enforce zero symlinks, CRLF, bare asserts, home-path/secret leaks, outer torch imports, ELF/weights/pycache."""
    slash = "/"
    home_pat = re.compile(
        r"(?:" + slash + "ho" + "me" + slash + r"|" + slash + "Us" + "ers" + slash + r")[A-Za-z0-9._-]+"
    )
    banned_user_prefix = slash + "ho" + "me" + slash + HOME_DIR.name
    secret_pat = re.compile(
        r"(?:"
        + ("hf" + "_")
        + r"[A-Za-z0-9]{16,}|"
        + ("gh" + "p_")
        + r"[A-Za-z0-9]{16,}|"
        + ("gh" + "o_")
        + r"[A-Za-z0-9]{16,}|"
        + ("github_" + "pat_")
        + r"[A-Za-z0-9_]{16,}|"
        + ("AK" + "IA")
        + r"[0-9A-Z]{16})"
    )
    checked_exts = {".py", ".c", ".cpp", ".cu", ".cuh", ".hpp", ".h", ".md", ".json", ".yml", ".yaml", ".sh"}
    weight_exts = {".slqi", ".safetensors", ".gguf", ".bin", ".pt", ".pth", ".onnx", ".npz", ".npy", ".so", ".o", ".a"}
    scanned: list[str] = []
    elf_cnt = 0
    wt_cnt = 0
    pycache_cnt = 0
    for p in sorted(TRACK_DIR.rglob("*")):
        rel = p.relative_to(TRACK_DIR)
        if ".git" in rel.parts:
            continue
        _require(not p.is_symlink(), "SYMLINK_FOUND", f"Symlink detected: {rel.as_posix()}")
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
            _require(b"\r" not in raw, "CRLF_FOUND", f"CRLF detected in {rel.as_posix()}")
            txt = raw.decode("utf-8")
            _require(banned_user_prefix not in txt, "HOME_LEAK", f"Forbidden user home path in {rel.as_posix()}")
            _require(home_pat.search(txt) is None, "HOME_LEAK_GENERIC", f"Generic home path in {rel.as_posix()}")
            _require(secret_pat.search(txt) is None, "SECRET_LEAK", f"Token-like secret in {rel.as_posix()}")
            if p.suffix == ".py":
                tree = ast.parse(txt, filename=rel.as_posix())
                for node in ast.walk(tree):
                    _require(not isinstance(node, ast.Assert), "BARE_ASSERT", f"Bare assert in {rel.as_posix()}")
                for stmt in tree.body:
                    if isinstance(stmt, ast.Import):
                        for al in stmt.names:
                            _require(al.name.split(".")[0] != "torch", "OUTER_TORCH", f"Top-level torch import in {rel.as_posix()}")
                    elif isinstance(stmt, ast.ImportFrom):
                        mod = (stmt.module or "").split(".")[0]
                        _require(mod != "torch", "OUTER_TORCH", f"Top-level from torch import in {rel.as_posix()}")
            scanned.append(rel.as_posix())
    _require(elf_cnt == 0 and wt_cnt == 0, "ARTIFACT_LEAK", f"ELF={elf_cnt} WEIGHTS={wt_cnt}")
    if require_clean_build:
        _require(pycache_cnt == 0, "PYCACHE_LEAK", f"PYCACHE={pycache_cnt}")
    return {"scanned": scanned, "elf_count": elf_cnt, "weights_count": wt_cnt, "pycache_count": pycache_cnt}


def _eval_expr_trees(nums: tuple[int, ...], rng: random.Random) -> tuple[int, str] | None:
    """Enumerate valid 4-number arithmetic expression trees matching Stage-1 generator."""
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


def _verify_countdown_expr(text: str, nums: tuple[int, ...], target: int) -> bool:
    """Verify exact arithmetic expression syntax, operand multiset, and target match."""
    m = re.match(r"^\s*([0-9+\-*/()\s]+)=\s*(-?\d+)\s*$", text)
    if not m or int(m.group(2)) != target:
        return False
    if tuple(sorted(int(x) for x in re.findall(r"\d+", m.group(1)))) != tuple(sorted(nums)):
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
    """Build disjoint calibration/held-out Countdown splits seeded at 183091/183092."""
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
                {
                    "nums": list(nums),
                    "target": int(target),
                    "expr": expr,
                    "prompt": prompt,
                    "completion": completion,
                    "full_text": prompt + completion,
                }
            )
    return splits[0], splits[1]


def _load_and_verify_datasets(prereg: dict[str, Any], max_wt2: int = 8, max_gsm: int = 8) -> dict[str, Any]:
    """Load cached WT2/GSM8K parquets with SHA256 verification and disjoint Countdown splits."""
    import pyarrow.parquet as pq

    hub_dir = Path(os.environ.get("HF_HOME", str(HOME_DIR / ".cache" / "huggingface"))) / "hub"
    wt2_val_p = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/validation-*.parquet"))
    wt2_tst_p = sorted(hub_dir.glob("datasets--Salesforce--wikitext/snapshots/*/wikitext-2-raw-v1/test-*.parquet"))
    gsm_trn_p = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/train-*.parquet"))
    gsm_tst_p = sorted(hub_dir.glob("datasets--openai--gsm8k/snapshots/*/main/test-*.parquet"))
    _require(bool(wt2_val_p and wt2_tst_p and gsm_trn_p and gsm_tst_p), "DATASETS_MISSING", "Parquet splits missing")

    anchors = prereg["dataset_anchors"]
    _require(_sha256_file(wt2_val_p[0]) == anchors["wikitext2_raw_validation_parquet_sha256"], "WT2_VAL_SHA", "mismatch")
    _require(_sha256_file(wt2_tst_p[0]) == anchors["wikitext2_raw_test_parquet_sha256"], "WT2_TEST_SHA", "mismatch")
    _require(_sha256_file(gsm_trn_p[0]) == anchors["gsm8k_main_train_parquet_sha256"], "GSM_TRN_SHA", "mismatch")
    _require(_sha256_file(gsm_tst_p[0]) == anchors["gsm8k_main_test_parquet_sha256"], "GSM_TST_SHA", "mismatch")

    wt2_val = [t.strip() for t in pq.read_table(wt2_val_p[0])["text"].to_pylist() if isinstance(t, str) and len(t.strip()) >= 80][:max_wt2]
    wt2_test = [t.strip() for t in pq.read_table(wt2_tst_p[0])["text"].to_pylist() if isinstance(t, str) and len(t.strip()) >= 80][:max_wt2]

    def _parse_gsm(tab: Any, lim: int) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for q, a in zip(tab["question"].to_pylist(), tab["answer"].to_pylist()):
            m = re.search(r"####\s*([-+]?[0-9][0-9,]*(?:\.[0-9]+)?(?:/[0-9]+)?)", str(a))
            if m is None:
                continue
            try:
                gf = Fraction(m.group(1).replace(",", ""))
            except Exception:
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
    _require(not ({tuple(sorted(x["nums"])) for x in cd_cal} & {tuple(sorted(x["nums"])) for x in cd_hold}), "CD_LEAK", "overlap")
    return {"wt2_val": wt2_val, "wt2_test": wt2_test, "gsm_cal": gsm_cal, "gsm_hold": gsm_hold, "cd_cal": cd_cal, "cd_hold": cd_hold}


def _parse_ptxas_log(log_path: Path) -> list[tuple[str, int, int, int, int]]:
    """Extract (symbol, stack_bytes, spill_stores, spill_loads, regs) from nvcc ptxas output and require 100% parse coverage."""
    txt = log_path.read_text(encoding="utf-8")
    raw_hdrs = re.findall(r"Function properties for [^\n]+", txt)
    pat = re.compile(
        r"Function properties for ([^\n]+)\n\s+(\d+) bytes stack frame, (\d+) bytes spill stores, (\d+) bytes spill loads"
        r"\nptxas info\s+: Used (\d+) registers"
    )
    entries = [(m[0], int(m[1]), int(m[2]), int(m[3]), int(m[4])) for m in pat.findall(txt)]
    _require(len(entries) == len(raw_hdrs), "PTX_PARSE_INCOMPLETE", f"{log_path.name}: parsed={len(entries)} raw={len(raw_hdrs)}")
    return entries


def _build_and_audit_stage2() -> tuple[Path, Path, dict[str, Any]]:
    """Build Silqing V2.1 artifacts into /tmp/s186b_build via Makefile (CUDA_VISIBLE_DEVICES='') and audit SASS/ptxas."""
    env = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}
    if "/opt/cuda/bin" not in env.get("PATH", "").split(":") and Path("/opt/cuda/bin/nvcc").exists():
        env["PATH"] = "/opt/cuda/bin:" + env.get("PATH", "")
    r = subprocess.run(["make", "-B", "all"], cwd=str(TRACK_DIR), env=env, text=True, capture_output=True, check=False)
    _require(r.returncode == 0, "MAKE_ALL_FAIL", (r.stdout + r.stderr)[-2000:])
    bench_bin = BUILD_DIR / "silqing_bench_sm86"
    eng_so = BUILD_DIR / "libsilqing_v2_1.so"
    _require(bench_bin.is_file() and eng_so.is_file(), "MISSING_BUILD_OUT", "missing compiled outputs")

    k_entries = _parse_ptxas_log(BUILD_DIR / "ptxas_kernels.log")
    b_entries = _parse_ptxas_log(BUILD_DIR / "ptxas_bench.log")
    s_entries = _parse_ptxas_log(BUILD_DIR / "ptxas_shared.log")
    _require(len(k_entries) >= 39 and len(b_entries) >= 135 and len(s_entries) >= 135, "PTX_COUNT",
             f"kernels={len(k_entries)} bench={len(b_entries)} shared={len(s_entries)}")
    all_entries = k_entries + b_entries + s_entries
    max_regs = max(e[4] for e in all_entries)
    max_stk = max(e[1] for e in all_entries)
    spill = sum(e[2] + e[3] for e in all_entries)
    _require(max_regs <= 48 and max_stk == 0 and spill == 0, "PTX_REGS_SPILL", f"regs={max_regs} stk={max_stk} spill={spill}")

    sass_k = (BUILD_DIR / "silqing_kernels_sm86.sass").read_text(encoding="utf-8", errors="replace")
    sass_b = (BUILD_DIR / "silqing_bench_sm86.sass").read_text(encoding="utf-8", errors="replace")
    sass_s = (BUILD_DIR / "silqing_shared_sm86.sass").read_text(encoding="utf-8", errors="replace")
    ldl = sum(len(re.findall(r"\bLDL\b", s)) for s in (sass_k, sass_b, sass_s))
    stl = sum(len(re.findall(r"\bSTL\b", s)) for s in (sass_k, sass_b, sass_s))
    _require(ldl == 0 and stl == 0, "SASS_LDL_STL", f"LDL={ldl} STL={stl}")
    return bench_bin, eng_so, {
        "kernels": len(k_entries),
        "bench_kernels": len(b_entries),
        "shared_kernels": len(s_entries),
        "max_regs": max_regs,
        "stack_bytes": max_stk,
        "spill_bytes": spill,
        "sass_ldl": ldl,
        "sass_stl": stl,
    }


def _bind_engine_lib(so_path: Path) -> ctypes.CDLL:
    """Bind Silqing V2.1 bare-metal C ABI exports from libsilqing_v2_1.so."""
    lib = ctypes.CDLL(str(so_path))
    lib.silqing_build_slqi_headers.argtypes = [
        ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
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
    lib.silqing_engine_set_riccati_s2.argtypes = [
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float,
        ctypes.c_void_p, ctypes.c_uint32,
    ]
    lib.silqing_engine_set_riccati_s2.restype = ctypes.c_int
    lib.silqing_engine_set_riccati_v2.argtypes = [
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float,
        ctypes.c_float, ctypes.c_float, ctypes.c_void_p, ctypes.c_uint32,
    ]
    lib.silqing_engine_set_riccati_v2.restype = ctypes.c_int
    lib.silqing_engine_set_loopcd_v2.argtypes = [
        ctypes.c_void_p, ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float,
    ]
    lib.silqing_engine_set_loopcd_v2.restype = ctypes.c_int
    lib.silqing_engine_set_adaptive_gate.argtypes = [
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float, ctypes.c_float,
    ]
    lib.silqing_engine_set_adaptive_gate.restype = ctypes.c_int
    lib.silqing_engine_set_adaptive_v2.argtypes = [
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float,
    ]
    lib.silqing_engine_set_adaptive_v2.restype = ctypes.c_int
    lib.silqing_engine_probe_step_metrics_b1.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.silqing_engine_probe_step_metrics_b1.restype = ctypes.c_int
    lib.silqing_engine_set_b1_gpu_cold_prefetch.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    lib.silqing_engine_set_b1_gpu_cold_prefetch.restype = ctypes.c_int
    lib.silqing_engine_measure_d2d_gbps.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_double)]
    lib.silqing_engine_measure_d2d_gbps.restype = ctypes.c_int
    lib.silqing_engine_forward_tokens_b1.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.silqing_engine_forward_tokens_b1.restype = ctypes.c_int
    lib.silqing_engine_forward_tokens_batch.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_uint32, ctypes.c_float, ctypes.c_void_p,
    ]
    lib.silqing_engine_forward_tokens_batch.restype = ctypes.c_int
    lib.silqing_engine_set_collapse_kv_1pass.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    lib.silqing_engine_set_collapse_kv_1pass.restype = None
    lib.silqing_engine_reset_hyst2.argtypes = [ctypes.c_void_p]
    lib.silqing_engine_reset_hyst2.restype = None
    lib.silqing_engine_test_runtime_ded_iris.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    lib.silqing_engine_test_runtime_ded_iris.restype = ctypes.c_int
    lib.silqing_engine_forward_step_batch.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float,
        ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.silqing_engine_forward_step_batch.restype = ctypes.c_int
    lib.silqing_engine_bench_nvml.argtypes = [
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_char_p, ctypes.c_uint32,
    ]
    lib.silqing_engine_bench_nvml.restype = ctypes.c_int
    lib.silqing_engine_profile_breakdown.argtypes = [
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_float, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.c_void_p, ctypes.c_uint32, ctypes.c_char_p, ctypes.c_uint32,
    ]
    lib.silqing_engine_profile_breakdown.restype = ctypes.c_int
    return lib


def _load_tokenizer_and_verify_contract(tok_dir: Path, lib: ctypes.CDLL) -> Any:
    """Verify tokenizer EOS, chat template, BOS fail-closed rule, and C ABI header validator."""
    from transformers import AutoTokenizer

    tok = AutoTokenizer.from_pretrained(str(tok_dir), local_files_only=True)
    _require(int(tok.eos_token_id) == EOS_TOKEN_ID, "BAD_EOS", f"eos={tok.eos_token_id}")
    _require(bool(getattr(tok, "chat_template", None)), "EMPTY_CHAT_TEMPLATE", "missing chat_template")
    bos = getattr(tok, "bos_token_id", None)
    _require(bos is None, "UNEXPECTED_BOS", f"expected bos_token_id=None, got {bos}")
    enc_chk = tok.encode("Hello Silqing", add_special_tokens=True)
    _require(bool(enc_chk) and all(0 <= int(t) < UNPADDED_VOCAB for t in enc_chk), "BAD_ENC", "token out of range")

    hdr_b = ctypes.create_string_buffer(128)
    ly_b = ctypes.create_string_buffer(24 * 128)
    ln_b = ctypes.create_string_buffer(145 * 32)
    ex_b = ctypes.create_string_buffer(3072 * 32)
    au_b = ctypes.create_string_buffer(8192)
    _require(lib.silqing_build_slqi_headers(1, 1024, 0, 1, hdr_b, ly_b, ln_b, ex_b, au_b) == 0, "C_HDR_BUILD", "fail")
    return tok


def _parse_aux_dir(aux_buf: bytes) -> dict[str, Any]:
    """Decode SilqiAuxDirectory embedded in .slqi header bytes."""
    top = struct.unpack_from("<13Q", aux_buf, 0)
    off = 13 * 8
    p1b_gate = list(struct.unpack_from("<12Q", aux_buf, off))
    off += 12 * 8
    p1b_down, p1b_fg, p1b_mg = [], [], []
    for _ in range(12):
        p1b_down.append(list(struct.unpack_from("<4Q", aux_buf, off)))
        off += 32
    for _ in range(12):
        p1b_fg.append(list(struct.unpack_from("<4Q", aux_buf, off)))
        off += 32
    for _ in range(12):
        p1b_mg.append(list(struct.unpack_from("<4Q", aux_buf, off)))
        off += 32
    off = (off + 15) & ~15
    keys = [
        "in_norm", "k_norm", "v_norm", "post_attn_norm", "q_norm_scale", "rel_norm_scale",
        "rel_proj_t", "sink_proj", "attn_input_q", "mlp_input_q", "k_sconv_a", "k_sconv_b",
        "v_sconv_a", "v_sconv_b", "post_attn_sconv", "post_mlp_sconv", "nonloop_router",
        "router_bias", "p223a_w1", "p223a_w2", "wb_u8", "wb_v8", "wb_inv64",
    ]
    layers: list[dict[str, Any]] = []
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
    """Dequantize Form-B 4.5 bpw Hadamard-H4 Q22 nibbles to FP32 on GPU."""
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
    """Dequantize Form-B 3.125 bpw 3-plane bitpacked Hadamard-H4 weights to FP32 on GPU."""
    import numpy as np

    ng = in_dim // 128
    p = torch_mod.from_numpy(np.array(planes_np, copy=True)).to(device=device, dtype=torch_mod.int32).reshape(out_dim, ng, 3, 16)
    sc = torch_mod.from_numpy(np.array(w_sc_np, copy=True)).view(torch_mod.float16).to(device=device, dtype=torch_mod.float32).reshape(out_dim, ng, 1)
    bits = torch_mod.arange(8, dtype=torch_mod.int32, device=device)
    b0 = ((p[:, :, 0, :].unsqueeze(-1) >> bits) & 1).reshape(out_dim, ng, 128)
    b1 = ((p[:, :, 1, :].unsqueeze(-1) >> bits) & 1).reshape(out_dim, ng, 128)
    b2 = ((p[:, :, 2, :].unsqueeze(-1) >> bits) & 1).reshape(out_dim, ng, 128)
    signed = ((b0 | (b1 << 1) | ((b2 ^ 1) << 2)) - 4).float()
    wh = (signed * sc).reshape(out_dim, in_dim // 4, 4)
    h2 = torch_mod.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch_mod.float32, device=device)
    h4 = torch_mod.cat([torch_mod.cat([h2, h2], dim=1), torch_mod.cat([h2, -h2], dim=1)], dim=0) * 0.5
    return (wh @ h4).reshape(out_dim, in_dim)


def _verify_live_eval_hyst2_isolation() -> int:
    """Verify via AST that every _eval_chunks_nll call in _run_live_gpu_flow is preceded by reset_hyst2."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=Path(__file__).name)
    fn_node = next(
        (n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "_run_live_gpu_flow"),
        None,
    )
    _require(fn_node is not None, "MISSING_LIVE_FN", "_run_live_gpu_flow missing")
    events: list[tuple[int, str]] = []
    for node in ast.walk(fn_node):
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "_eval_chunks_nll":
                events.append((getattr(node, "lineno", 0), "eval"))
            elif isinstance(fn, ast.Attribute) and fn.attr == "silqing_engine_reset_hyst2":
                events.append((getattr(node, "lineno", 0), "reset"))
    events.sort(key=lambda x: x[0])
    armed = False
    eval_cnt = 0
    for lineno, kind in events:
        if kind == "reset":
            armed = True
        else:
            _require(armed, "MISSING_HYST2_RESET", f"_eval_chunks_nll at line {lineno} lacks preceding reset_hyst2")
            armed = False
            eval_cnt += 1
    _require(eval_cnt >= 26, "EVAL_CALL_COUNT", f"Expected >=26 _eval_chunks_nll calls, got {eval_cnt}")
    return eval_cnt


def _cpu_selftest_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    """Pure CPU Stage-2 verification (0 GPU driver calls)."""
    hygiene = _check_repo_hygiene(require_clean_build=False)
    bw_w = "back" + "ward"
    ag_w = "auto" + "grad"
    _require(_scan_backprop_calls_py(f"loss.{bw_w}()", "neg_ctrl.py") == 1, "BACKPROP_AST_NEG", "AST scanner failed to trap call")
    _require(_scan_backprop_calls_py(f"fn = loss.{bw_w}; fn()", "neg_alias.py") == 1, "BACKPROP_AST_ALIAS", "AST scanner failed to trap alias")
    _require(_scan_backprop_calls_py(f'getattr(loss, "back" + "ward")()', "neg_getattr.py") == 1, "BACKPROP_AST_GETATTR", "AST scanner failed to trap getattr")
    _require(_scan_backprop_calls_py(f"torch.{ag_w}.grad(loss, w)", "neg_autograd.py") == 1, "BACKPROP_AST_AUTOGRAD", "AST scanner failed to trap autograd.grad")
    _require(_scan_backprop_calls_py(f"from torch.{ag_w} import grad\ngrad(loss, w)", "neg_ag_from.py") == 1, "BACKPROP_AST_AG_FROM", "AST scanner failed to trap from autograd import grad")
    _require(_scan_backprop_calls_py('s = "back" + "ward("', "literal_ctrl.py") == 0, "BACKPROP_AST_LIT", "AST scanner matched literal")
    _require(_scan_backprop_calls_py('s = "torch." + ("auto" + "grad") + ".grad("', "literal_ag_ctrl.py") == 0, "BACKPROP_AST_AG_LIT", "AST scanner matched autograd literal")
    _require(_scan_backprop_calls_c(f"void f() {{ {bw_w} (x); }}") == 1, "BACKPROP_C_NEG", "C scanner failed to trap whitespace call")
    _require(
        _scan_backprop_calls_c(f'/* {bw_w}(x) */\n// {bw_w} ()\nconst char* s = "{bw_w}(";') == 0,
        "BACKPROP_C_LIT",
        "C scanner matched comment or string literal",
    )
    hyst2_eval_count = _verify_live_eval_hyst2_isolation()
    backprop_hits = _scan_backprop_free_sources(TRACK_DIR)
    _require(backprop_hits == 0, "BACKPROP_CALL_FOUND", f"backprop_hits={backprop_hits}")
    ds = _load_and_verify_datasets(prereg, max_wt2=4, max_gsm=4)
    _require(SLQI_PATH.is_file() and SLQI_PATH.stat().st_size == EXPECTED_SLQI_BYTES, "SLQI_MISSING", "bad .slqi size")
    bench_bin, _eng_so, comp_meta = _build_and_audit_stage2()
    env = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}

    r_avx = subprocess.run([str(BUILD_DIR / "silqing_avx512_test"), "--self-test"], cwd=str(TRACK_DIR), env=env, text=True, capture_output=True, check=False)
    _require(r_avx.returncode == 0, "AVX512_TEST_FAIL", r_avx.stdout + r_avx.stderr)
    r_py = subprocess.run([sys.executable, "-I", "-B", str(TRACK_DIR / "test_s186b_cpu.py")], cwd=str(TRACK_DIR), env=env, text=True, capture_output=True, check=False)
    _require(r_py.returncode == 0, "TEST_S186B_CPU_FAIL", r_py.stdout + r_py.stderr)
    r_bin = subprocess.run([str(bench_bin), "--cpu-selftest"], cwd=str(TRACK_DIR), env=env, text=True, capture_output=True, check=False)
    _require(r_bin.returncode == 0, "BENCH_CPU_SELFTEST", r_bin.stdout + r_bin.stderr)
    cpu_bin_json = json.loads(r_bin.stdout.strip().splitlines()[-1])
    return {
        "mode": "cpu-selftest",
        "hygiene": hygiene,
        "backprop_ast_hits": backprop_hits,
        "hyst2_isolated_eval_calls": hyst2_eval_count,
        "compile": comp_meta,
        "cpu_bench": cpu_bin_json,
        "datasets": {k: len(v) for k, v in ds.items()},
        "status": "PASS",
    }


def _torch_selftest_flow(prereg: dict[str, Any], rebuild: bool = True) -> dict[str, Any]:
    """GPU self-test (3/3 SEC/DED, 1/1 IRIS) + Torch vs GPU pack/dequant parity."""
    import numpy as np
    import torch

    if rebuild:
        bench_bin, eng_so, comp_meta = _build_and_audit_stage2()
    else:
        bench_bin, eng_so = BUILD_DIR / "silqing_bench_sm86", BUILD_DIR / "libsilqing_v2_1.so"
        comp_meta = {"reused_build": True}
    r_gpu = subprocess.run([str(bench_bin), "--selftest-gpu"], cwd=str(TRACK_DIR), text=True, capture_output=True, check=False)
    _require(r_gpu.returncode == 0, "SELFTEST_GPU_FAIL", r_gpu.stdout + r_gpu.stderr)
    gpu_res = json.loads(r_gpu.stdout.strip().splitlines()[-1])
    _require(gpu_res.get("status") == "PASS", "SELFTEST_GPU_STATUS", str(gpu_res))

    lib = _bind_engine_lib(eng_so)
    _ = _load_tokenizer_and_verify_contract(FORM_A_DIR, lib)
    rng = torch.Generator(device="cpu").manual_seed(185002)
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
    _require(int(torch.cuda.memory_allocated()) == 0, "VRAM_LEAK", "Torch VRAM not zero after cleanup")
    return {
        "mode": "torch-selftest",
        "compile": comp_meta,
        "selftest_gpu": gpu_res,
        "pack45_rel_err": rel45,
        "pack3125_rel_err": rel3,
        "status": "PASS",
    }


def _stage_ref_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    """Isolated PyTorch FP32 Form-B reference logits (B=1, B=16) + cal-only Q_keep PCA64 extraction."""
    import numpy as np
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from transformers import AutoConfig, AutoTokenizer
    from transformers.models.inkling2_loop.modeling_inkling2_loop import Inkling2LoopForCausalLM

    _require(SLQI_PATH.is_file() and SLQI_PATH.stat().st_size == EXPECTED_SLQI_BYTES, "SLQI_MISSING", "bad .slqi size")
    ds = _load_and_verify_datasets(prereg, max_wt2=3, max_gsm=3)
    tokenizer = AutoTokenizer.from_pretrained(str(FORM_A_DIR), local_files_only=True)

    mm = np.memmap(SLQI_PATH, mode="r", dtype=np.uint8)
    aux_off = 128 + 24 * 128 + 145 * 32 + 3072 * 32
    aux = _parse_aux_dir(bytes(mm[aux_off : aux_off + 8192]))

    cfg = AutoConfig.from_pretrained(str(FORM_A_DIR), local_files_only=True)
    tcfg = cfg.text_config
    tcfg._attn_implementation = "eager"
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

    p0_off, p1_off, p1b_off, p2_off, p3_off = (
        aux["off_file_p0"], aux["off_file_p1"], aux["off_file_p1b"], aux["off_file_p2"], aux["off_file_p3"]
    )

    class _MmapEmb(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.emb_mm = mm[aux["off_file_embed"] : aux["off_file_embed"] + PADDED_VOCAB * HIDDEN_SIZE * 2].view(np.uint16).reshape(PADDED_VOCAB, HIDDEN_SIZE)
            self.embed_norm_w = _u16_bf16(p2_off + aux["off_embed_norm"], (HIDDEN_SIZE,))

        def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
            rows = np.array(self.emb_mm[input_ids.detach().cpu().numpy()], copy=True)
            x = torch.from_numpy(rows).view(torch.bfloat16).to(device=gpu, dtype=torch.float32)
            return x * torch.rsqrt(x.square().mean(-1, keepdim=True) + 1.0e-6) * self.embed_norm_w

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
        def __init__(self, base_exp_off: int, is_e45: bool, act_fn: nn.Module) -> None:
            super().__init__()
            self.base_off = base_exp_off
            self.is_e45 = is_e45
            self.act_fn = act_fn
            self.e_sz = EXPERT_45_BYTES if is_e45 else EXPERT_3125_BYTES

        def forward(self, h: torch.Tensor, top_k_index: torch.Tensor, top_k_weights: torch.Tensor) -> torch.Tensor:
            final = torch.zeros_like(h, dtype=torch.float32)
            mask = F.one_hot(top_k_index, num_classes=N_EXPERTS + 1).permute(2, 1, 0)
            for it in (mask.sum(dim=(-1, -2)) > 0).nonzero():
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
                g, u = F.linear(x, w13).chunk(2, dim=-1)
                final.index_add_(0, tok_i, F.linear(self.act_fn(g, u), w2) * top_k_weights[tok_i, tk_pos, None])
                del w13, w2
            return final

    lin_descs = [struct.unpack_from("<2QI6H", bytes(mm[128 + 24 * 128 : 128 + 24 * 128 + 145 * 32]), i * 32) for i in range(145)]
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
        for mod_parent, attr, out_d, in_d in (
            (ly.self_attn.q_proj, "linear", Q_DIM, HIDDEN_SIZE),
            (ly.self_attn.k_proj, "linear", KV_DIM, HIDDEN_SIZE),
            (ly.self_attn.v_proj, "linear", KV_DIM, HIDDEN_SIZE),
            (ly.self_attn.relative_position_bias, "linear", REL_DIM, HIDDEN_SIZE),
            (ly.self_attn.o_proj, "gate_proj", Q_DIM, HIDDEN_SIZE),
            (ly.self_attn.o_proj, "linear", HIDDEN_SIZE, Q_DIM),
        ):
            desc = lin_descs[lin_i]
            lin_i += 1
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
        ly.mlp.experts = _FormBMoEMmap(exp_cursor, is_e45, ly.mlp.experts.act_fn)
        exp_cursor += N_EXPERTS * (EXPERT_45_BYTES if is_e45 else EXPERT_3125_BYTES)

    q_keep_acts: list[torch.Tensor] = []

    def _cap_hook(_mod: Any, inp: Any, _out: Any) -> None:
        q_keep_acts.append(inp[0].detach().cpu().reshape(-1, HIDDEN_SIZE))

    hooks = [lm.layers[16].mlp.gate.register_forward_hook(_cap_hook), lm.layers[17].mlp.gate.register_forward_hook(_cap_hook)]
    with torch.inference_mode():
        for txt in ds["wt2_val"][:3]:
            ids = tokenizer(txt, return_tensors="pt", truncation=True, max_length=24, add_special_tokens=True)["input_ids"].to(gpu)
            _ = ref_model(ids, use_cache=False)
        for item in ds["cd_cal"][:2]:
            ids = tokenizer(item["prompt"], return_tensors="pt", truncation=True, max_length=24, add_special_tokens=True)["input_ids"].to(gpu)
            _ = ref_model(ids, use_cache=False)
        for item in ds["gsm_cal"][:2]:
            ids = tokenizer(item["prompt"], return_tensors="pt", truncation=True, max_length=24, add_special_tokens=True)["input_ids"].to(gpu)
            _ = ref_model(ids, use_cache=False)
    for hk in hooks:
        hk.remove()

    h_keep_cpu = torch.cat(q_keep_acts, dim=0).float()
    _, _, vt_k = torch.linalg.svd(h_keep_cpu, full_matrices=False)
    r_keep = min(64, int(vt_k.shape[0]))
    q_np, _ = np.linalg.qr(vt_k[:r_keep].T.double().cpu().numpy())
    q_keep_np = np.ascontiguousarray(q_np[:, :r_keep], dtype=np.float32)
    qr_orth_err = float(np.max(np.abs(q_keep_np.astype(np.float64).T @ q_keep_np.astype(np.float64) - np.eye(r_keep))))

    b1_ids = tokenizer(ds["wt2_test"][0], return_tensors="pt", truncation=True, max_length=4, add_special_tokens=True)["input_ids"].to(gpu)
    b16_toks = torch.tensor([[100 + 7 * i] for i in range(16)], dtype=torch.long, device=gpu)
    # Multi-seq_pos B=16 (8 steps, seq_pos=0..7) and B=2 long split-KV (seq_pos=0..259 -> b_split_cnt=4)
    wt2_cat = tokenizer(" ".join(ds["wt2_test"][:4]), return_tensors="pt", truncation=True, max_length=300, add_special_tokens=True)["input_ids"][0]
    b16_seq_t = torch.stack([torch.roll(wt2_cat[:8], shifts=i) for i in range(16)], dim=0).to(gpu)
    b2_base = wt2_cat[:260] if int(wt2_cat.numel()) >= 260 else wt2_cat.repeat((260 // max(1, int(wt2_cat.numel()))) + 1)[:260]
    b2_seq_t = torch.stack([b2_base, torch.roll(b2_base, shifts=13)], dim=0).to(gpu)
    with torch.inference_mode():
        ref_b1 = ref_model(b1_ids, use_cache=False).logits[0, -1].detach().cpu().float().numpy()
        ref_b16 = ref_model(b16_toks, use_cache=False).logits[:, -1].detach().cpu().float().numpy()
        ref_b16_seq8 = ref_model(b16_seq_t, use_cache=False).logits[:, -1].detach().cpu().float().numpy()
        ref_b2_seq260 = ref_model(b2_seq_t, use_cache=False).logits[:, -1].detach().cpu().float().numpy()
        # Fast #15550 zero-weight-copy diagnostic: msg_gate.down_proj BF16 rounding sensitivity & layer outlier norms
        msg_downs = [getattr(lm.layers[l], mg_n).down_proj.weight for l in range(LOOP_START, LOOP_END) for mg_n in ("q_message_gate", "k_message_gate", "v_message_gate", "mlp_message_gate")]
        msg_bf16_rel = float(max((w.bfloat16().float() - w).norm().item() / (w.norm().item() + 1e-12) for w in msg_downs))
        cal_probe_ids = tokenizer(ds["wt2_val"][0], return_tensors="pt", truncation=True, max_length=24, add_special_tokens=True)["input_ids"].to(gpu)
        layer_max_rms_ratio: list[float] = []
        layer_top_ch: list[int] = []

        def _rms_hook(_mod: Any, _inp: Any, out: Any) -> None:
            t_out = out[0] if isinstance(out, tuple) else out
            flat = t_out.detach().float().reshape(-1, HIDDEN_SIZE)
            rms = flat.square().mean(dim=-1, keepdim=True).sqrt().clamp_min(1.0e-6)
            ratios = (flat.abs() / rms).max(dim=0).values
            mx_v, mx_i = ratios.max(dim=0)
            layer_max_rms_ratio.append(float(mx_v.item()))
            layer_top_ch.append(int(mx_i.item()))

        d_hooks = [lm.layers[l].register_forward_hook(_rms_hook) for l in range(NUM_LAYERS)]
        _probe_out = ref_model(cal_probe_ids, use_cache=False)
        del _probe_out
        for dhk in d_hooks:
            dhk.remove()

    b1_seq_np = np.ascontiguousarray(b1_ids[0].detach().cpu().numpy(), dtype=np.uint32)
    b16_tok_np = np.ascontiguousarray(b16_toks[:, 0].detach().cpu().numpy(), dtype=np.uint32)
    b16_seq8_np = np.ascontiguousarray(b16_seq_t.detach().cpu().numpy().T, dtype=np.uint32)
    b2_seq260_np = np.ascontiguousarray(b2_seq_t.detach().cpu().numpy().T, dtype=np.uint32)
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    ref_npz = BUILD_DIR / "s186b_ref.npz"
    np.savez(
        ref_npz,
        b1_seq=b1_seq_np,
        ref_b1=ref_b1,
        b16_tok=b16_tok_np,
        ref_b16=ref_b16,
        b16_seq8=b16_seq8_np,
        ref_b16_seq8=ref_b16_seq8,
        b2_seq260=b2_seq260_np,
        ref_b2_seq260=ref_b2_seq260,
        q_keep=q_keep_np,
        qr_orth_err=np.array([qr_orth_err], dtype=np.float64),
        msg_down_bf16_rel=np.array([msg_bf16_rel], dtype=np.float64),
        layer_max_rms_ratio=np.array(layer_max_rms_ratio, dtype=np.float32),
        layer_top_ch=np.array(layer_top_ch, dtype=np.int32),
    )

    del ref_model, lm, ly, mg, mod_parent, lin, hooks, hk, d_hooks, dhk, _rms_hook, mm, q_keep_acts, h_keep_cpu, ids, b1_ids, b16_toks, b16_seq_t, b2_seq_t, b2_base, wt2_cat, cal_probe_ids, msg_downs
    gc.collect()
    torch.cuda.empty_cache()
    _require(int(torch.cuda.memory_allocated()) == 0, "STAGE_REF_LEAK", "Torch VRAM not 0 after stage-ref teardown")
    return {
        "mode": "stage-ref",
        "ref_npz": str(ref_npz),
        "q_keep_shape": list(q_keep_np.shape),
        "qr_orth_err": qr_orth_err,
        "msg_down_bf16_rel": msg_bf16_rel,
        "status": "PASS",
    }


def _check_nvidia_smi_idle_mb(max_used_mib: int = 50) -> int:
    """Verify GPU memory usage outside active engine CUDA context is below threshold."""
    r = subprocess.run(
        ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
        text=True, capture_output=True, check=False,
    )
    _require(r.returncode == 0, "NVSMI_FAIL", r.stderr)
    used = int(r.stdout.strip().splitlines()[0].strip())
    _require(used <= max_used_mib, "GPU_NOT_IDLE", f"VRAM used={used} MiB > {max_used_mib} MiB")
    return used


def _orbit_stats(orbits: list[Any], k_pass: int, start_p: int) -> dict[str, float]:
    """Compute Riccati contraction ratio, step ratio, exit cosine, and L17 K=4 cosine over passes p >= start_p."""
    import numpy as np

    rhos, srs, coss, l17_c4 = [], [], [], []
    for o in orbits:
        for p in range(max(2, start_p), k_pass):
            dc = o[p] - o[p - 1]
            dp = o[p - 1] - o[p - 2]
            rhos.append(float(np.linalg.norm(dc) / (np.linalg.norm(dp) + 1e-12)))
            srs.append(float(np.linalg.norm(dc) / (np.linalg.norm(o[p - 1]) + 1e-6)))
            c = float(np.dot(o[p - 1], o[p]) / (np.linalg.norm(o[p - 1]) * np.linalg.norm(o[p]) + 1e-12))
            coss.append(c)
            if p == 3:
                l17_c4.append(c)
    return {
        "max_rho_hat": float(max(rhos)) if rhos else 0.0,
        "max_step_ratio": float(max(srs)) if srs else 0.0,
        "min_exit_cos": float(min(coss)) if coss else 1.0,
        "l17_k4_exit_cos": float(sum(l17_c4) / len(l17_c4)) if l17_c4 else 1.0,
    }


def _eval_chunks_nll(
    lib: ctypes.CDLL,
    handle: ctypes.c_void_p,
    chunks: list[tuple[Any, int]],
    k_pass: int,
    tau_h: float = 0.0,
    collect_orbits: bool = False,
) -> dict[str, Any]:
    """Evaluate teacher-forced NLL, adaptive pass counts, and pass exit orbits via SilqingEngine."""
    import numpy as np

    nlls: list[float] = []
    k_used_all: list[int] = []
    orbits_list: list[np.ndarray] = []
    for ids_np, mask_from in chunks:
        nt = len(ids_np)
        tok_nll = np.zeros(max(1, nt - 1), dtype=np.float32)
        k_arr = np.zeros(nt, dtype=np.uint32)
        orb = np.zeros((k_pass, HIDDEN_SIZE), dtype=np.float32) if collect_orbits else None
        rc = lib.silqing_engine_forward_tokens_b1(
            handle, ids_np.ctypes.data, nt, k_pass, float(tau_h), None, tok_nll.ctypes.data,
            orb.ctypes.data if orb is not None else None, k_arr.ctypes.data,
        )
        _require(rc == 0, "EVAL_NLL_FAIL", f"rc={rc} k={k_pass}")
        nlls.append(float(np.mean(tok_nll[mask_from:])))
        k_used_all.extend(k_arr[mask_from + 1 :].tolist() if mask_from + 1 < nt else k_arr.tolist())
        if orb is not None:
            orbits_list.append(orb)
    res: dict[str, Any] = {
        "nll": float(np.mean(nlls)),
        "mean_k": float(np.mean(k_used_all)) if k_used_all else float(k_pass),
    }
    if orbits_list:
        p3_stats = _orbit_stats(orbits_list, k_pass, 3)
        p2_stats = _orbit_stats(orbits_list, k_pass, 2)
        res.update(p3_stats)
        res["full_orbit_p2_plus"] = p2_stats
        res["_last_orbits"] = orbits_list
    return res


def _prep_wt2_chunks(tokenizer: Any, texts: list[str], lim: int) -> list[tuple[Any, int]]:
    """Tokenize WikiText-2 segments cleanly enforcing EOS/BOS contracts."""
    import numpy as np

    out = []
    for t in texts[:lim]:
        ids = np.array(tokenizer.encode(t, add_special_tokens=True)[:96], dtype=np.uint32)
        if len(ids) >= 8:
            out.append((ids, 0))
    return out


def _prep_qa_chunks(tokenizer: Any, items: list[dict[str, Any]], lim: int) -> list[tuple[Any, int]]:
    """Tokenize prompt+completion QA examples cleanly for answer-token NLL."""
    import numpy as np

    out = []
    for it in items[:lim]:
        pi = tokenizer.encode(it["prompt"], add_special_tokens=True)
        fi = tokenizer.encode(it["full_text"], add_special_tokens=True)[:128]
        pl = 0
        while pl < len(pi) and pl < len(fi) and pi[pl] == fi[pl]:
            pl += 1
        if len(fi) - pl >= 2 and pl >= 1:
            out.append((np.array(fi, dtype=np.uint32), pl - 1))
    return out


def _strip_private(d: dict[str, Any]) -> dict[str, Any]:
    """Return JSON-safe dictionary without internal temporary numpy keys."""
    return {k: v for k, v in d.items() if not k.startswith("_")}


def _run_live_gpu_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    """Execute single guarded live RTX 3080 verification across KG-SQB1..KG-SQB4."""
    import numpy as np

    hygiene = _check_repo_hygiene(require_clean_build=False)
    partial: dict[str, Any] = {"stage": "init", "prereg_sha256": EXPECTED_PREREG_SHA256, "arch_sha256": EXPECTED_ARCH_SHA256}
    _write_json_strict(PARTIAL_METRICS_PATH, partial)

    _require(SLQI_PATH.is_file() and SLQI_PATH.stat().st_size == EXPECTED_SLQI_BYTES, "SLQI_SIZE", "bad .slqi size")
    slqi_sha = _sha256_file(SLQI_PATH)
    _require(slqi_sha == EXPECTED_SLQI_SHA256, "SLQI_SHA", f"slqi sha={slqi_sha}")

    ds = _load_and_verify_datasets(prereg, max_wt2=6, max_gsm=8)
    bench_bin, eng_so, comp_meta = _build_and_audit_stage2()
    env_cpu = {**os.environ, "CUDA_VISIBLE_DEVICES": ""}
    r_avx = subprocess.run([str(BUILD_DIR / "silqing_avx512_test"), "--self-test"], cwd=str(TRACK_DIR), env=env_cpu, text=True, capture_output=True, check=False)
    _require(r_avx.returncode == 0, "AVX512_FAIL", r_avx.stdout + r_avx.stderr)
    r_cpu = subprocess.run([sys.executable, "-I", "-B", str(TRACK_DIR / "test_s186b_cpu.py")], cwd=str(TRACK_DIR), env=env_cpu, text=True, capture_output=True, check=False)
    _require(r_cpu.returncode == 0, "CPU_PY_FAIL", r_cpu.stdout + r_cpu.stderr)
    r_gpu_st = subprocess.run([str(bench_bin), "--selftest-gpu"], cwd=str(TRACK_DIR), text=True, capture_output=True, check=False)
    _require(r_gpu_st.returncode == 0, "SELFTEST_GPU", r_gpu_st.stdout + r_gpu_st.stderr)
    selftest_gpu = json.loads(r_gpu_st.stdout.strip().splitlines()[-1])
    _require(selftest_gpu.get("status") == "PASS", "SELFTEST_GPU_PASS", str(selftest_gpu))

    r_torch_st = subprocess.run(
        [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--torch-selftest", "--skip-build"],
        cwd=str(TRACK_DIR), text=True, capture_output=True, check=False,
    )
    _require(r_torch_st.returncode == 0, "TORCH_SELFTEST", r_torch_st.stdout + r_torch_st.stderr)
    torch_selftest = json.loads(r_torch_st.stdout.strip().splitlines()[-1])

    partial.update({"stage": "selftests_done", "compile": comp_meta, "selftest_gpu": selftest_gpu, "pack_sha256": slqi_sha})
    _write_json_strict(PARTIAL_METRICS_PATH, partial)

    r_ref = subprocess.run(
        [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--stage-ref"],
        cwd=str(TRACK_DIR), text=True, capture_output=True, check=False,
    )
    _require(r_ref.returncode == 0, "STAGE_REF", r_ref.stdout + r_ref.stderr)
    idle_vram_mib = _check_nvidia_smi_idle_mb(50)

    npz_d = np.load(BUILD_DIR / "s186b_ref.npz", allow_pickle=False)
    b1_seq_np = np.ascontiguousarray(npz_d["b1_seq"], dtype=np.uint32)
    ref_b1 = np.ascontiguousarray(npz_d["ref_b1"], dtype=np.float32)
    b16_tok_np = np.ascontiguousarray(npz_d["b16_tok"], dtype=np.uint32)
    ref_b16 = np.ascontiguousarray(npz_d["ref_b16"], dtype=np.float32)
    b16_seq8_np = np.ascontiguousarray(npz_d["b16_seq8"], dtype=np.uint32)
    ref_b16_seq8 = np.ascontiguousarray(npz_d["ref_b16_seq8"], dtype=np.float32)
    b2_seq260_np = np.ascontiguousarray(npz_d["b2_seq260"], dtype=np.uint32)
    ref_b2_seq260 = np.ascontiguousarray(npz_d["ref_b2_seq260"], dtype=np.float32)
    q_keep = np.ascontiguousarray(npz_d["q_keep"], dtype=np.float32)
    qr_orth_err = float(npz_d["qr_orth_err"][0])
    msg_down_bf16_rel = float(npz_d["msg_down_bf16_rel"][0])
    layer_max_rms_ratio = [float(x) for x in npz_d["layer_max_rms_ratio"].tolist()]
    layer_top_ch = [int(x) for x in npz_d["layer_top_ch"].tolist()]
    npz_d.close()

    diag_15550 = {
        "msg_down_bf16_max_rel_err": msg_down_bf16_rel,
        "q_keep_qr_orth_err": qr_orth_err,
        "torch_layer_max_abs_over_rms": layer_max_rms_ratio,
        "torch_layer_top_outlier_ch": layer_top_ch,
        "peak_rms_ratio_layer": int(np.argmax(layer_max_rms_ratio)) if layer_max_rms_ratio else -1,
        "peak_rms_ratio_val": float(max(layer_max_rms_ratio)) if layer_max_rms_ratio else 0.0,
    }

    lib = _bind_engine_lib(eng_so)
    tokenizer = _load_tokenizer_and_verify_contract(FORM_A_DIR, lib)
    wt2_cal_c = _prep_wt2_chunks(tokenizer, ds["wt2_val"], 3)
    wt2_hld_c = _prep_wt2_chunks(tokenizer, ds["wt2_test"], 4)
    cd_cal_c = _prep_qa_chunks(tokenizer, ds["cd_cal"], 4)
    cd_hld_c = _prep_qa_chunks(tokenizer, ds["cd_hold"], 6)
    gsm_cal_c = _prep_qa_chunks(tokenizer, ds["gsm_cal"], 4)
    gsm_hld_c = _prep_qa_chunks(tokenizer, ds["gsm_hold"], 6)

    handle = lib.silqing_engine_create(str(SLQI_PATH).encode("utf-8"), 16, 192)
    _require(bool(handle), "ENGINE_CREATE", "silqing_engine_create failed")
    try:
        d2d_c = ctypes.c_double(0.0)
        _require(lib.silqing_engine_measure_d2d_gbps(handle, ctypes.byref(d2d_c)) == 0, "D2D_GBPS", "fail")
        d2d_gbps = float(d2d_c.value)
        _require(lib.silqing_engine_set_b1_gpu_cold_prefetch(handle, 1) == 0, "B1_PREF", "fail")

        # KG-SQB1 Exact FP32 Form-B Logit Parity + Real P223c A/B + Multi-seq_pos B=16 + Runtime DED/IRIS Traps
        lib.silqing_engine_reset_hyst2(handle)
        out_b1 = np.zeros(UNPADDED_VOCAB, dtype=np.float32)
        _require(lib.silqing_engine_forward_tokens_b1(handle, b1_seq_np.ctypes.data, len(b1_seq_np), 3, 0.0, out_b1.ctypes.data, None, None, None) == 0, "FWD_B1", "fail")
        b1_err = float(np.max(np.abs(out_b1 - ref_b1)))
        b1_cos = float(np.dot(out_b1, ref_b1) / (np.linalg.norm(out_b1) * np.linalg.norm(ref_b1) + 1e-12))
        b1_top1 = int(np.argmax(out_b1)) == int(np.argmax(ref_b1))

        # Verify P223c fails closed on seq_pos > 0 and run real A/B at seq_pos=0 + multi-token B=1
        _require(lib.silqing_engine_forward_step_batch(handle, b16_tok_np.ctypes.data, 16, 1, 3, 0.0, None, ctypes.byref(ctypes.c_double(0.0))) == -3, "P223C_POS_GUARD", "expected -3 at seq_pos>0")
        lib.silqing_engine_reset_hyst2(handle)
        out_b16 = np.zeros((16, UNPADDED_VOCAB), dtype=np.float32)
        p223c_diff = ctypes.c_double(0.0)
        _require(lib.silqing_engine_forward_step_batch(handle, b16_tok_np.ctypes.data, 16, 0, 3, 0.0, out_b16.ctypes.data, ctypes.byref(p223c_diff)) == 0, "FWD_B16", "fail")
        b16_err = float(np.max(np.abs(out_b16 - ref_b16)))
        b16_coss = [float(np.dot(out_b16[i], ref_b16[i]) / (np.linalg.norm(out_b16[i]) * np.linalg.norm(ref_b16[i]) + 1e-12)) for i in range(16)]
        b16_top1_hits = sum(int(np.argmax(out_b16[i])) == int(np.argmax(ref_b16[i])) for i in range(16))
        b16_top1_pct = 100.0 * float(b16_top1_hits) / 16.0

        # Multi-token P223c A/B at B=1 (4 tokens) to expose real cross-token KV-collapse behavior
        out_p223c_uncol = np.zeros(UNPADDED_VOCAB, dtype=np.float32)
        out_p223c_col = np.zeros(UNPADDED_VOCAB, dtype=np.float32)
        lib.silqing_engine_set_collapse_kv_1pass(handle, 0)
        lib.silqing_engine_reset_hyst2(handle)
        _require(lib.silqing_engine_forward_tokens_b1(handle, b1_seq_np.ctypes.data, len(b1_seq_np), 3, 0.0, out_p223c_uncol.ctypes.data, None, None, None) == 0, "P223C_SEQ_A", "fail")
        lib.silqing_engine_set_collapse_kv_1pass(handle, 1)
        lib.silqing_engine_reset_hyst2(handle)
        _require(lib.silqing_engine_forward_tokens_b1(handle, b1_seq_np.ctypes.data, len(b1_seq_np), 3, 0.0, out_p223c_col.ctypes.data, None, None, None) == 0, "P223C_SEQ_B", "fail")
        lib.silqing_engine_set_collapse_kv_1pass(handle, 0)
        p223c_b1_seq_diff = float(np.max(np.abs(out_p223c_col - out_p223c_uncol)))

        # M4: Multi-seq_pos B=16 (seq_pos=0..7) parity check
        lib.silqing_engine_reset_hyst2(handle)
        out_b16_seq8 = np.zeros((16, UNPADDED_VOCAB), dtype=np.float32)
        _require(lib.silqing_engine_forward_tokens_batch(handle, b16_seq8_np.ctypes.data, 16, 8, 3, 0.0, out_b16_seq8.ctypes.data) == 0, "FWD_B16_SEQ8", "fail")
        b16_seq8_err = float(np.max(np.abs(out_b16_seq8 - ref_b16_seq8)))
        b16_seq8_coss = [float(np.dot(out_b16_seq8[i], ref_b16_seq8[i]) / (np.linalg.norm(out_b16_seq8[i]) * np.linalg.norm(ref_b16_seq8[i]) + 1e-12)) for i in range(16)]

        # H1: Runtime SECDED DED + IRIS + AVX-512 cold-batch fault injection traps
        rt_ded_gpu = lib.silqing_engine_test_runtime_ded_iris(handle, 1) == 0
        rt_iris_gpu = lib.silqing_engine_test_runtime_ded_iris(handle, 2) == 0
        rt_cold_ded = lib.silqing_engine_test_runtime_ded_iris(handle, 3) == 0
        _require(rt_ded_gpu and rt_iris_gpu and rt_cold_ded, "RUNTIME_DED_IRIS",
                 f"gpu_ded={rt_ded_gpu} iris={rt_iris_gpu} avx_ded={rt_cold_ded}")

        parity = {
            "b1_max_logit_err": b1_err, "b1_cos_sim": b1_cos, "b1_top1_match": b1_top1,
            "b16_max_logit_err": b16_err, "b16_cos_sim_mean": float(np.mean(b16_coss)), "b16_cos_sim_min": float(np.min(b16_coss)),
            "b16_top1_matches": b16_top1_hits, "b16_top1_match_pct": b16_top1_pct,
            "b16_seq8_max_logit_err": b16_seq8_err, "b16_seq8_cos_sim_min": float(np.min(b16_seq8_coss)),
            "p223c_collapse_parity_err": float(p223c_diff.value),
            "p223c_b1_seq_max_logit_err": p223c_b1_seq_diff,
            "runtime_ded_iris_traps": {"gpu_ded": rt_ded_gpu, "gpu_iris": rt_iris_gpu, "avx_cold_ded": rt_cold_ded},
        }
        partial.update({"stage": "parity_done", "parity": parity, "d2d_gbps": d2d_gbps, "diag_15550": diag_15550})
        _write_json_strict(PARTIAL_METRICS_PATH, partial)

        # Goodfire d_2027 outlier diagnostic + P233c cal-only quantile probes (mode=0 RAW_LOOP, LoopCD=0)
        lib.silqing_engine_reset_hyst2(handle)
        _require(lib.silqing_engine_set_riccati_v2(handle, 0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, None, 0) == 0, "SET_RAW_PROBE", "fail")
        _require(lib.silqing_engine_set_loopcd_v2(handle, 0.0, 0.0, 0.0, 0.0, 8.0) == 0, "SET_LCD0_PROBE", "fail")
        probe_toks = wt2_cal_c[0][0]
        nt_p = len(probe_toks)
        orbits_p = np.zeros((nt_p, 5, HIDDEN_SIZE), dtype=np.float32)
        gate_probes = np.zeros((nt_p, 8), dtype=np.float32)
        _require(lib.silqing_engine_probe_step_metrics_b1(handle, probe_toks.ctypes.data, nt_p, 5, orbits_p.ctypes.data, gate_probes.ctypes.data) == 0, "PROBE_GOODFIRE", "fail")

        rms_p = np.sqrt(np.mean(orbits_p.astype(np.float64) ** 2, axis=-1, keepdims=True) + 1.0e-6)
        ratio_p = np.abs(orbits_p) / rms_p
        pass_max_ratio = [float(np.max(ratio_p[:, p, :])) for p in range(5)]
        pass_top_ch = [int(np.argmax(np.max(ratio_p[:, p, :], axis=0))) for p in range(5)]
        ch2027_max_ratio = [float(np.max(ratio_p[:, p, 2027])) for p in range(5)]
        goodfire_diag = {
            "cal_tokens_probed": int(nt_p),
            "pass_max_abs_over_rms": pass_max_ratio,
            "pass_top_outlier_ch": pass_top_ch,
            "ch_2027_max_abs_over_rms": ch2027_max_ratio,
            "mean_channels_gt_8rms_per_tok": float(np.mean(np.sum(ratio_p[:, 0, :] > 8.0, axis=-1))),
            "k1_sr_clean_quantiles": [float(np.quantile(gate_probes[1:, 3], q)) for q in (0.2, 0.4, 0.5, 0.65, 0.8)] if nt_p > 2 else [],
            "k1_cos_quantiles": [float(np.quantile(gate_probes[1:, 2], q)) for q in (0.2, 0.35, 0.5)] if nt_p > 2 else [],
            "k2_sr_clean_quantiles": [float(np.quantile(gate_probes[1:, 7], q)) for q in (0.2, 0.4, 0.5, 0.65, 0.8)] if nt_p > 2 else [],
            "k2_cos_quantiles": [float(np.quantile(gate_probes[1:, 6], q)) for q in (0.2, 0.35, 0.5)] if nt_p > 2 else [],
        }

        # KG-SQB3 RAW_LOOP (mode=0) Baseline & Cal-Only Joint Riccati + LoopCD-Hidden Calibration
        lib.silqing_engine_reset_hyst2(handle)
        base_wt2_k3 = _eval_chunks_nll(lib, handle, wt2_hld_c, 3, collect_orbits=True)
        lib.silqing_engine_reset_hyst2(handle)
        raw_wt2_cal_k3_1 = _eval_chunks_nll(lib, handle, wt2_cal_c[:1], 3, collect_orbits=True)
        lib.silqing_engine_reset_hyst2(handle)
        raw_wt2_cal_k3_2 = _eval_chunks_nll(lib, handle, wt2_cal_c[:2], 3, collect_orbits=True)
        lib.silqing_engine_reset_hyst2(handle)
        raw_wt2_cal_k4 = _eval_chunks_nll(lib, handle, wt2_cal_c[:2], 4, collect_orbits=True)
        lib.silqing_engine_reset_hyst2(handle)
        raw_wt2_hld_k4 = _eval_chunks_nll(lib, handle, wt2_hld_c[:2], 4, collect_orbits=True)
        partial.update({"stage": "goodfire_raw_done", "goodfire_diag": goodfire_diag})
        _write_json_strict(PARTIAL_METRICS_PATH, partial)

        ric_candidates = (
            (0.35, 0.45, 0.0, 0.55, 0.56),
            (0.50, 0.45, 0.0, 0.55, 0.56),
            (0.70, 0.45, 0.0, 0.55, 0.56),
            (0.45, 0.40, 0.25, 0.55, 0.56),
            (0.25, 0.35, 0.0, 0.55, 0.56),
            (0.85, 0.45, 0.20, 0.55, 0.56),
        )
        best_ric = {"eta_p3": 0.50, "eta_p4": 0.45, "alpha_cay": 0.0, "rho_guard": 0.55, "beta_keep_p4": 0.55, "rho_total_p4": 0.56, "cal_score": 1e9}
        for eta3, eta4, ac, bkp4, rtot4 in ric_candidates:
            _require(lib.silqing_engine_set_riccati_v2(handle, 1, float(eta3), float(eta4), float(ac), 0.55, float(bkp4), float(rtot4), q_keep.ctypes.data, q_keep.shape[1]) == 0, "SET_RIC", "fail")
            lib.silqing_engine_reset_hyst2(handle)
            c5 = _eval_chunks_nll(lib, handle, wt2_cal_c[:1], 5, collect_orbits=True)
            lib.silqing_engine_reset_hyst2(handle)
            c4_w = _eval_chunks_nll(lib, handle, wt2_cal_c[:1], 4, collect_orbits=True)
            lib.silqing_engine_reset_hyst2(handle)
            c4_c = _eval_chunks_nll(lib, handle, cd_cal_c[:2], 4)
            lib.silqing_engine_reset_hyst2(handle)
            c4_g = _eval_chunks_nll(lib, handle, gsm_cal_c[:1], 4)
            ok_geo = (
                max(c4_w["max_rho_hat"], c5["max_rho_hat"]) < 0.60
                and c5["max_step_ratio"] < 1.45
                and c5["min_exit_cos"] >= 0.78
                and c4_w["l17_k4_exit_cos"] >= 0.85
            )
            score = (
                max(0.0, c4_g["nll"] - 1.25) * 4.0
                + max(0.0, c4_w["nll"] - 2.85) * 2.0
                + max(0.0, c4_c["nll"] - 1.45) * 2.0
                + 0.25 * c4_g["nll"] + 0.15 * c4_w["nll"] + 0.15 * c4_c["nll"]
            )
            if ok_geo and score < best_ric["cal_score"]:
                best_ric = {
                    "eta_p3": eta3, "eta_p4": eta4, "alpha_cay": ac, "rho_guard": 0.55,
                    "beta_keep_p4": bkp4, "rho_total_p4": rtot4,
                    "cal_wt2_nll": c4_w["nll"], "cal_cd_nll": c4_c["nll"], "cal_gsm_nll": c4_g["nll"],
                    "cal_k5_rho": c5["max_rho_hat"], "cal_score": score,
                }

        _require(
            lib.silqing_engine_set_riccati_v2(
                handle, 1, float(best_ric["eta_p3"]), float(best_ric["eta_p4"]), float(best_ric["alpha_cay"]),
                float(best_ric["rho_guard"]), float(best_ric["beta_keep_p4"]), float(best_ric["rho_total_p4"]),
                q_keep.ctypes.data, q_keep.shape[1],
            ) == 0,
            "SET_RIC_LOCK", "fail",
        )

        # Cal-only LoopCD-Hidden pre-coda sweep for K=4, K=3, K=2 (0 effect on loop orbits!)
        best_om4 = 0.0
        best_om4_score = 1e9
        loopcd_cal_table: list[dict[str, Any]] = []
        for om4 in (-0.15, 0.0, 0.15, 0.25, 0.35):
            _require(lib.silqing_engine_set_loopcd_v2(handle, 0.0, 0.0, 0.0, float(om4), 8.0) == 0, "SET_LCD4", "fail")
            lib.silqing_engine_reset_hyst2(handle)
            w4 = _eval_chunks_nll(lib, handle, wt2_cal_c[:1], 4)
            lib.silqing_engine_reset_hyst2(handle)
            c4 = _eval_chunks_nll(lib, handle, cd_cal_c[:2], 4)
            lib.silqing_engine_reset_hyst2(handle)
            g4 = _eval_chunks_nll(lib, handle, gsm_cal_c[:1], 4)
            sc4 = (
                max(0.0, g4["nll"] - 1.25) * 4.0
                + max(0.0, w4["nll"] - 2.85) * 2.0
                + max(0.0, c4["nll"] - 1.45) * 2.0
                + 0.25 * g4["nll"] + 0.15 * w4["nll"] + 0.15 * c4["nll"]
            )
            loopcd_cal_table.append({"k": 4, "omega": om4, "wt2_nll": w4["nll"], "cd_nll": c4["nll"], "gsm_nll": g4["nll"], "score": sc4})
            if sc4 < best_om4_score:
                best_om4_score = sc4
                best_om4 = om4

        best_om3 = 0.0
        best_om3_nll = 1e9
        for om3 in (-0.10, 0.0, 0.10, 0.20):
            _require(lib.silqing_engine_set_loopcd_v2(handle, 0.0, 0.0, float(om3), float(best_om4), 8.0) == 0, "SET_LCD3", "fail")
            lib.silqing_engine_reset_hyst2(handle)
            w3 = _eval_chunks_nll(lib, handle, wt2_cal_c[:1], 3)
            lib.silqing_engine_reset_hyst2(handle)
            g3 = _eval_chunks_nll(lib, handle, gsm_cal_c[:1], 3)
            drift3 = w3["nll"] - raw_wt2_cal_k3_1["nll"]
            comb3 = w3["nll"] + g3["nll"]
            loopcd_cal_table.append({"k": 3, "omega": om3, "wt2_nll": w3["nll"], "gsm_nll": g3["nll"]})
            if drift3 <= 0.015 and comb3 < best_om3_nll:
                best_om3_nll = comb3
                best_om3 = om3

        best_om2 = 0.0
        best_om2_nll = 1e9
        for om2 in (0.0, 0.15, 0.30):
            lib.silqing_engine_reset_hyst2(handle)
            _require(lib.silqing_engine_set_loopcd_v2(handle, 0.0, float(om2), float(best_om3), float(best_om4), 8.0) == 0, "SET_LCD2", "fail")
            w2 = _eval_chunks_nll(lib, handle, wt2_cal_c[:1], 2)
            loopcd_cal_table.append({"k": 2, "omega": om2, "wt2_nll": w2["nll"]})
            if w2["nll"] < best_om2_nll:
                best_om2_nll = w2["nll"]
                best_om2 = om2

        _require(lib.silqing_engine_set_loopcd_v2(handle, 0.0, float(best_om2), float(best_om3), float(best_om4), 8.0) == 0, "SET_LCD_LOCK", "fail")
        loopcd_cfg = {"omega_k1": 0.0, "omega_k2": best_om2, "omega_k3": best_om3, "omega_k4": best_om4, "outlier_rms_thresh": 8.0}

        lib.silqing_engine_reset_hyst2(handle)
        ric_wt2_cal_k4 = _eval_chunks_nll(lib, handle, wt2_cal_c[:2], 4, collect_orbits=True)
        lib.silqing_engine_reset_hyst2(handle)
        ric_wt2_hld_k4_sub = _eval_chunks_nll(lib, handle, wt2_hld_c[:2], 4, collect_orbits=True)

        def _s97_leak(orbs_raw: list[Any], orbs_ric: list[Any]) -> float:
            leaks = []
            for a, b in zip(orbs_raw, orbs_ric):
                diff = b[3] - a[3]
                dn = float(np.linalg.norm(diff))
                leaks.append(float(np.linalg.norm(q_keep.T @ diff) / (dn + 1e-12)) if dn > 1e-9 else 0.0)
            return float(max(leaks)) if leaks else 0.0

        s97_leak_cal = _s97_leak(raw_wt2_cal_k4["_last_orbits"], ric_wt2_cal_k4["_last_orbits"])
        s97_leak_hold = _s97_leak(raw_wt2_hld_k4["_last_orbits"], ric_wt2_hld_k4_sub["_last_orbits"])
        max_s97_leak = max(s97_leak_cal, s97_leak_hold)
        partial.update({"stage": "riccati_loopcd_done", "best_ric": best_ric, "loopcd_cfg": loopcd_cfg, "s97_leak": max_s97_leak})
        _write_json_strict(PARTIAL_METRICS_PATH, partial)

        lib.silqing_engine_reset_hyst2(handle)
        res_k3_wt2 = _eval_chunks_nll(lib, handle, wt2_hld_c, 3, collect_orbits=True)
        lib.silqing_engine_reset_hyst2(handle)
        res_k4_wt2 = _eval_chunks_nll(lib, handle, wt2_hld_c, 4, collect_orbits=True)
        lib.silqing_engine_reset_hyst2(handle)
        res_k5_wt2 = _eval_chunks_nll(lib, handle, wt2_hld_c, 5, collect_orbits=True)
        lib.silqing_engine_reset_hyst2(handle)
        res_k4_cd = _eval_chunks_nll(lib, handle, cd_hld_c, 4, collect_orbits=True)
        lib.silqing_engine_reset_hyst2(handle)
        res_k4_gsm = _eval_chunks_nll(lib, handle, gsm_hld_c, 4, collect_orbits=True)

        # P233c Quantile-Calibrated Cal-Only Adaptive Halting Pareto Sweep (wt2_cal_c[:2], zero held-out leak)
        q1_sr = goodfire_diag["k1_sr_clean_quantiles"]
        q1_cs = goodfire_diag["k1_cos_quantiles"]
        q2_sr = goodfire_diag["k2_sr_clean_quantiles"]
        q2_cs = goodfire_diag["k2_cos_quantiles"]
        sr1_lo = q1_sr[0] if q1_sr else 0.70
        sr1_md = q1_sr[2] if q1_sr else 1.00
        sr1_hi = q1_sr[4] if q1_sr else 1.30
        c1_lo = min(q1_cs[0], 0.35) if q1_cs else 0.20
        c1_md = max(0.30, q1_cs[1]) if q1_cs else 0.35
        sr2_md = q2_sr[2] if q2_sr else 0.75
        sr2_hi = q2_sr[4] if q2_sr else 1.15
        c2_lo = min(q2_cs[0], 0.55) if q2_cs else 0.45

        ad_candidates = [
            (1, sr1_lo * 0.90, sr2_md * 1.10, c1_md, c2_lo),
            (1, sr1_md,        sr2_md * 1.15, c1_lo, c2_lo),
            (1, sr1_md * 1.10, sr2_hi * 1.10, c1_lo, 0.35),
            (1, sr1_hi,        sr2_hi * 1.25, c1_lo * 0.8, 0.25),
            (1, sr1_hi * 1.15, sr2_hi * 1.35, 0.15, 0.15),
            (1, 0.65,          0.95,          0.45, 0.45),
            (1, 0.85,          1.15,          0.35, 0.35),
            (2, 0.0,           sr2_hi * 1.15, 1.0,  c2_lo),
        ]
        cal_pareto: list[dict[str, Any]] = []
        for km, tr1, tr2, tc1, tc2 in ad_candidates:
            lib.silqing_engine_reset_hyst2(handle)
            _require(lib.silqing_engine_set_adaptive_v2(handle, 1, km, 5, float(tr1), float(tr2), float(tc1), float(tc2), 8.0) == 0, "SET_AD_SWEEP", "fail")
            c_ad = _eval_chunks_nll(lib, handle, wt2_cal_c[:2], 5)
            drift_cal = float(c_ad["nll"] - raw_wt2_cal_k3_2["nll"])
            cal_pareto.append({
                "k_min": km, "k_max": 5,
                "tau_res_k1": round(float(tr1), 4), "tau_res_k2": round(float(tr2), 4),
                "tau_cos_k1": round(float(tc1), 4), "tau_cos_k2": round(float(tc2), 4),
                "mean_k": float(c_ad["mean_k"]), "cal_wt2_nll": float(c_ad["nll"]), "cal_wt2_drift": drift_cal,
                "meets_both_targets": bool(c_ad["mean_k"] <= 2.4 and drift_cal <= 0.02),
            })

        feasible = [x for x in cal_pareto if x["meets_both_targets"]]
        if feasible:
            sel_ad = min(feasible, key=lambda x: (x["cal_wt2_drift"], x["mean_k"]))
        else:
            sel_ad = min(cal_pareto, key=lambda x: max(0.0, x["mean_k"] - 2.4) * 0.5 + max(0.0, x["cal_wt2_drift"] - 0.02) * 10.0)

        _require(
            lib.silqing_engine_set_adaptive_v2(
                handle, 1, int(sel_ad["k_min"]), 5,
                float(sel_ad["tau_res_k1"]), float(sel_ad["tau_res_k2"]),
                float(sel_ad["tau_cos_k1"]), float(sel_ad["tau_cos_k2"]), 8.0,
            ) == 0,
            "SET_AD_LOCK", "fail",
        )
        lib.silqing_engine_reset_hyst2(handle)
        res_ad_wt2 = _eval_chunks_nll(lib, handle, wt2_hld_c, 5)
        lib.silqing_engine_reset_hyst2(handle)
        res_ad_cd = _eval_chunks_nll(lib, handle, cd_hld_c, 5)
        lib.silqing_engine_reset_hyst2(handle)
        res_ad_gsm = _eval_chunks_nll(lib, handle, gsm_hld_c, 5)

        partial.update({"stage": "riccati_adaptive_done", "best_ric": best_ric, "loopcd_cfg": loopcd_cfg, "sel_ad": sel_ad, "s97_leak": max_s97_leak, "goodfire_diag": goodfire_diag})
        _write_json_strict(PARTIAL_METRICS_PATH, partial)

        # KG-SQB2 & KG-SQB4 Profile Breakdown + Live 100 Hz NVML Runs
        seed_toks = np.ascontiguousarray(np.concatenate([c[0] for c in wt2_hld_c]), dtype=np.uint32)

        def _run_nvml(b: int, k: int, tau_h: float, warm: int, steps: int) -> dict[str, Any]:
            jbuf = ctypes.create_string_buffer(4096)
            rc = lib.silqing_engine_bench_nvml(handle, b, k, float(tau_h), warm, steps, seed_toks.ctypes.data, len(seed_toks), jbuf, 4096)
            _require(rc == 0, "NVML_BENCH", f"rc={rc} B={b} K={k}")
            return json.loads(jbuf.value.decode("utf-8"))

        def _run_breakdown(b: int, k: int, warm: int, steps: int) -> dict[str, Any]:
            jbuf = ctypes.create_string_buffer(4096)
            rc = lib.silqing_engine_profile_breakdown(handle, b, k, 0.0, warm, steps, seed_toks.ctypes.data, len(seed_toks), jbuf, 4096)
            _require(rc == 0, "PROFILE_BD", f"rc={rc} B={b} K={k}")
            return json.loads(jbuf.value.decode("utf-8"))

        _require(lib.silqing_engine_set_adaptive_v2(handle, 0, 1, 5, 0.70, 0.95, 0.45, 0.45, 8.0) == 0, "DIS_AD_1", "fail")
        bd_b1_k3 = _run_breakdown(1, 3, 32, 120)
        bd_b16_k3 = _run_breakdown(16, 3, 8, 32)
        time.sleep(2.0)
        nv_b1_k3 = _run_nvml(1, 3, 0.0, 64, 1000)
        nv_b1_k1 = _run_nvml(1, 1, 0.0, 64, 300)
        time.sleep(3.0)
        nv_b16_k3 = _run_nvml(16, 3, 0.0, 16, 64)

        _require(
            lib.silqing_engine_set_adaptive_v2(
                handle, 1, int(sel_ad["k_min"]), 5,
                float(sel_ad["tau_res_k1"]), float(sel_ad["tau_res_k2"]),
                float(sel_ad["tau_cos_k1"]), float(sel_ad["tau_cos_k2"]), 8.0,
            ) == 0,
            "EN_AD_NVML", "fail",
        )
        nv_b1_ad = _run_nvml(1, 5, 0.0, 64, 300)
        _require(lib.silqing_engine_set_adaptive_v2(handle, 0, 1, 5, 0.70, 0.95, 0.45, 0.45, 8.0) == 0, "DIS_AD_2", "fail")

        # Strict Preregistered Kill-Gate Evaluations
        kg1_checks = {
            "b1_err_le_1e3": b1_err <= 1.0e-3,
            "b16_err_le_1e3": b16_err <= 1.0e-3,
            "b16_seq8_err_le_1e3": b16_seq8_err <= 1.0e-3,
            "cos_ge_099999": (b1_cos >= 0.99999) and (parity["b16_cos_sim_min"] >= 0.99999) and (parity["b16_seq8_cos_sim_min"] >= 0.99999),
            "top1_100pct": b1_top1 and (b16_top1_hits == 16),
            "p223c_diff_le_1e5": float(p223c_diff.value) <= 1.0e-5,
            "vram_le_62gib": nv_b1_k3["vram_used_bytes"] <= VRAM_CAP_BYTES,
            "dyn_alloc_delta_1k_zero": all(
                r["dyn_vram_delta_bytes"] == 0 for r in (nv_b1_k3, nv_b1_ad, nv_b1_k1, nv_b16_k3)
            ),
            "secded_clean_zero": (
                selftest_gpu["clean_sec"] == 0 and selftest_gpu["clean_ded"] == 0
                and all(r["secded_sec"] == 0 and r["secded_ded"] == 0 for r in (nv_b1_k3, nv_b1_ad, nv_b1_k1, nv_b16_k3))
            ),
            "sec_3of3": selftest_gpu.get("sec_3of3_hits") == 3,
            "ded_3of3": selftest_gpu.get("ded_3of3_hits") == 3 and bool(selftest_gpu.get("ded_safe_halt")),
            "iris_1of1": selftest_gpu.get("iris_1of1_trap") == 1,
            "runtime_ded_iris_3of3": rt_ded_gpu and rt_iris_gpu and rt_cold_ded,
            "tree_ulp_0": selftest_gpu.get("tree_reduce_ulp_mismatches") == 0,
            "regs_le_48": comp_meta["max_regs"] <= 48,
            "stack_spill_0": comp_meta["stack_bytes"] == 0 and comp_meta["spill_bytes"] == 0,
            "sass_ldl_stl_0": comp_meta["sass_ldl"] == 0 and comp_meta["sass_stl"] == 0,
        }
        kg1 = all(kg1_checks.values())

        kg2_checks = {
            "hyst2_chatter_cut_ge_090": nv_b1_k3["chatter_cut_frac"] >= 0.90,
            "hyst2_hit_rate_gt_088": nv_b1_k3["hyst2_hit_rate"] > 0.88,
            "kirchhoff_imbalance_0": nv_b1_k3["kirchhoff_imbalance"] == 0,
            "p223a_recall_ge_085": nv_b1_k3["p223a_recall"] >= 0.85,
            "cold_stall_frac_le_035": nv_b1_k3["p223a_stall_ratio"] <= 0.35,
        }
        kg2 = all(kg2_checks.values())

        p3_max_rho = max(res_k4_wt2["max_rho_hat"], res_k5_wt2["max_rho_hat"])
        p3_max_sr = max(res_k4_wt2["max_step_ratio"], res_k5_wt2["max_step_ratio"])
        p3_min_cos = min(res_k4_wt2["min_exit_cos"], res_k5_wt2["min_exit_cos"])
        k3_wt2_drift = float(res_k3_wt2["nll"] - base_wt2_k3["nll"])
        ad_wt2_drift = float(res_ad_wt2["nll"] - base_wt2_k3["nll"])

        slqi_sha_mid = _sha256_file(SLQI_PATH)
        backprop_bytes_obs = _scan_backprop_free_sources(TRACK_DIR)
        kg3_riccati_checks = {
            "bulk_experts_modified_0": (slqi_sha_mid == slqi_sha),
            "backprop_bytes_0": (backprop_bytes_obs == 0),
            "s97_keep_leak_le_1e6": max_s97_leak <= 1.0e-6,
            "k3_wt2_drift_le_002": k3_wt2_drift <= 0.02,
            "p3_rho_lt_0618034": p3_max_rho < 0.618034,
            "p3_step_ratio_lt_15": p3_max_sr < 1.5,
            "p3_exit_cos_ge_075": p3_min_cos >= 0.75,
            "l17_k4_cos_ge_085": res_k4_wt2["l17_k4_exit_cos"] >= 0.85,
            "k4_wt2_beats_s183c": res_k4_wt2["nll"] < S183C_BASELINE_NLL["wikitext2"],
            "k4_cd_beats_s183c": res_k4_cd["nll"] < S183C_BASELINE_NLL["countdown"],
            "k4_gsm_beats_s183c": res_k4_gsm["nll"] < S183C_BASELINE_NLL["gsm8k"],
        }
        kg3_adaptive_checks = {
            "adaptive_mean_k_le_24": res_ad_wt2["mean_k"] <= 2.4,
            "adaptive_wt2_drift_le_002": ad_wt2_drift <= 0.02,
        }
        kg3 = all(kg3_riccati_checks.values()) and all(kg3_adaptive_checks.values())

        req_nvml = ("nvml_avg_power_w", "energy_j_per_tok", "energy_tok_per_j", "energy_wh_run", "peak_temp_c")
        kg4_checks = {
            "b1_k3_toks_ge_45": nv_b1_k3["tok_per_s"] >= 45.0,
            "b1_adapt_toks_ge_65": nv_b1_ad["tok_per_s"] >= 65.0,
            "b1_k1_toks_ge_100": nv_b1_k1["tok_per_s"] >= 100.0,
            "b16_k3_toks_ge_220": nv_b16_k3["tok_per_s"] >= 220.0,
            "b1_k3_j_per_tok_le_25": nv_b1_k3["energy_j_per_tok"] <= 2.5,
            "nvml_fields_present": all(
                bool(r.get("nvml_available")) and r.get("energy_j", 0.0) > 0.0 and all(k in r for k in req_nvml)
                for r in (nv_b1_k3, nv_b1_ad, nv_b1_k1, nv_b16_k3)
            ),
        }
        kg4 = all(kg4_checks.values())

        v1_base = prereg["baselines"]["v1_s185b_observed"]
        v2_base = prereg["baselines"]["v2_s186_observed"]
        v1_deltas = {
            "cold_stall_frac_delta": round(nv_b1_k3["p223a_stall_ratio"] - v1_base["cold_stall_frac"], 4),
            "hyst2_hit_rate_delta": round(nv_b1_k3["hyst2_hit_rate"] - v1_base["hyst2_hit_rate"], 4),
            "hyst2_chatter_cut_delta": round(nv_b1_k3["chatter_cut_frac"] - v1_base["hyst2_chatter_cut"], 4),
            "p223a_recall_delta": round(nv_b1_k3["p223a_recall"] - v1_base["p223a_recall"], 4),
            "b16_max_logit_err_delta": b16_err - v1_base["b16_max_logit_err"],
            "s97_leak_delta": max_s97_leak - v1_base["s97_qr_keep_leak"],
            "k5_rho_delta": round(res_k5_wt2["max_rho_hat"] - v1_base["k5_max_rho_hat"], 4),
            "k4_gsm_nll_delta": round(res_k4_gsm["nll"] - v1_base["k4_gsm_nll"], 4),
            "adaptive_mean_k_delta": round(res_ad_wt2["mean_k"] - v1_base["adaptive_mean_k"], 4),
            "adaptive_wt2_drift_delta": round(ad_wt2_drift - v1_base["adaptive_wt2_drift"], 4),
            "b1_k3_toks_delta": round(nv_b1_k3["tok_per_s"] - v1_base["b1_k3_toks"], 2),
            "b1_k1_toks_delta": round(nv_b1_k1["tok_per_s"] - v1_base["b1_k1_toks"], 2),
            "b1_adapt_toks_delta": round(nv_b1_ad["tok_per_s"] - v1_base["b1_adapt_toks"], 2),
            "b16_k3_toks_delta": round(nv_b16_k3["tok_per_s"] - v1_base["b16_k3_toks"], 2),
            "b16_cold_cpu_ms_delta": round(bd_b16_k3["cold_cpu_ms"] - v1_base["b16_cold_cpu_ms"], 2),
            "b16_hot_moe_ms_delta": round(bd_b16_k3["hot_moe_ms"] - v1_base["b16_hot_moe_ms"], 2),
            "b16_total_ms_delta": round(bd_b16_k3["total_ms"] - v1_base["b16_total_ms"], 2),
        }
        v2_deltas = {
            "cold_stall_frac_delta": round(nv_b1_k3["p223a_stall_ratio"] - v2_base["cold_stall_frac"], 4),
            "hyst2_hit_rate_delta": round(nv_b1_k3["hyst2_hit_rate"] - v2_base["hyst2_hit_rate"], 4),
            "hyst2_chatter_cut_delta": round(nv_b1_k3["chatter_cut_frac"] - v2_base["hyst2_chatter_cut"], 4),
            "p223a_recall_delta": round(nv_b1_k3["p223a_recall"] - v2_base["p223a_recall"], 4),
            "b16_max_logit_err_delta": b16_err - v2_base["b16_max_logit_err"],
            "s97_leak_delta": max_s97_leak - v2_base["s97_qr_keep_leak"],
            "k5_rho_delta": round(res_k5_wt2["max_rho_hat"] - v2_base["k5_max_rho_hat"], 4),
            "k4_gsm_nll_delta": round(res_k4_gsm["nll"] - v2_base["k4_gsm_nll"], 4),
            "adaptive_mean_k_delta": round(res_ad_wt2["mean_k"] - v2_base["adaptive_mean_k"], 4),
            "adaptive_wt2_drift_delta": round(ad_wt2_drift - v2_base["adaptive_wt2_drift"], 4),
            "b1_k3_toks_delta": round(nv_b1_k3["tok_per_s"] - v2_base["b1_k3_toks"], 2),
            "b1_k1_toks_delta": round(nv_b1_k1["tok_per_s"] - v2_base["b1_k1_toks"], 2),
            "b1_adapt_toks_delta": round(nv_b1_ad["tok_per_s"] - v2_base["b1_adapt_toks"], 2),
            "b16_k3_toks_delta": round(nv_b16_k3["tok_per_s"] - v2_base["b16_k3_toks"], 2),
            "b16_cold_cpu_ms_delta": round(bd_b16_k3["cold_cpu_ms"] - v2_base["b16_cold_cpu_ms"], 2),
            "b16_hot_moe_ms_delta": round(bd_b16_k3["hot_moe_ms"] - v2_base["b16_hot_moe_ms"], 2),
            "b16_total_ms_delta": round(bd_b16_k3["total_ms"] - v2_base["b16_total_ms"], 2),
        }

        ceiling_notes = {
            "d2d_gbps": d2d_gbps,
            "b1_k3_ratio_vs_s1": round(nv_b1_k3["tok_per_s"] / 21.3863, 3),
            "b16_k3_ratio_vs_s1": round(nv_b16_k3["tok_per_s"] / 43.2713, 3),
            "b1_k3_ratio_vs_v1": round(nv_b1_k3["tok_per_s"] / v1_base["b1_k3_toks"], 3),
            "b16_k3_ratio_vs_v1": round(nv_b16_k3["tok_per_s"] / v1_base["b16_k3_toks"], 3),
            "b1_k3_ratio_vs_v2": round(nv_b1_k3["tok_per_s"] / v2_base["b1_k3_toks"], 3),
            "b16_k3_ratio_vs_v2": round(nv_b16_k3["tok_per_s"] / v2_base["b16_k3_toks"], 3),
            "law4_honest_boundaries": (
                "V2.1 applies zero weight copies on top of immutable 12.07 GB Form-B .slqi: fuses V1 fast IMMA K=64 "
                "hot_b2/b3 (b_star=6, max_cpu_jobs=128, Stage B2 parallelized for B=1) with V2 Split-K BF16 MMA / "
                "__fmul_rn + fused KV write, Q22 hybrid AVX-512 (SWAR127 is a selftest-contract-only helper on "
                "[1..127] with runtime dpbusd GEMVs supporting full signed INT8 including 0x00), ClassLRU CRF(128) "
                "(continuous crf_decay_rate(128u); crf_8tier_mult selftest-contract-only) + admission-filtered LRU chatter_cut + Monna 2^7, "
                "double-GS Riccati S97/K=5 contraction, LoopCD-Hidden, Goodfire outlier guard, and P233c KV-collapse A/B. "
                "Any remaining ceilings trace directly to frozen Form-B weights and GDDR6/DDR4/65-80W laptop TDP bounds."
            ),
        }

        verdict = {
            "schema": "s186b.v2_1_verdict.v1",
            "track": "TRACK-S186B",
            "experiment": "EXP-Q86B-SILQING-V2-1",
            "prereg_sha256": EXPECTED_PREREG_SHA256,
            "arch_sha256": EXPECTED_ARCH_SHA256,
            "stage1_immutable_prereg_sha256": EXPECTED_S1_PREREG_SHA256,
            "stage2_v1_prereg_sha256": EXPECTED_V1_PREREG_SHA256,
            "stage2_v1_verdict_sha256": EXPECTED_V1_VERDICT_SHA256,
            "stage2_v2_prereg_sha256": EXPECTED_V2_PREREG_SHA256,
            "stage2_v2_verdict_sha256": EXPECTED_V2_VERDICT_SHA256,
            "upload_authorized": False,
            "energy_control_tag": ENERGY_CONTROL_TAG,
            "energy_disclaimer": ENERGY_DISCLAIMER,
            "idle_vram_before_engine_mib": idle_vram_mib,
            "pack_reuse": {
                "slqi_path": _sanitize_home_str(SLQI_PATH),
                "slqi_bytes": EXPECTED_SLQI_BYTES,
                "slqi_gib": round(EXPECTED_SLQI_BYTES / (1024**3), 4),
                "slqi_sha256": slqi_sha,
                "pack_seconds": 0.0,
            },
            "hygiene": hygiene,
            "compile": comp_meta,
            "torch_selftest": torch_selftest,
            "selftest_gpu": selftest_gpu,
            "parity": parity,
            "diag_15550": diag_15550,
            "goodfire_d2027_diag": goodfire_diag,
            "riccati_loopcd_adaptive": {
                "bulk_experts_modified": 0,
                "backprop_bytes": backprop_bytes_obs,
                "riccati_cfg": best_ric,
                "loopcd_v2_cfg": loopcd_cfg,
                "loopcd_cal_table": loopcd_cal_table,
                "s97_qr_keep_leak_cal": s97_leak_cal,
                "s97_qr_keep_leak_hold": s97_leak_hold,
                "s97_qr_keep_leak_max": max_s97_leak,
                "base_wt2_k3": _strip_private(base_wt2_k3),
                "k3_wt2": _strip_private(res_k3_wt2),
                "k3_wt2_drift": k3_wt2_drift,
                "k4_wt2": _strip_private(res_k4_wt2),
                "k5_wt2": _strip_private(res_k5_wt2),
                "k4_cd": _strip_private(res_k4_cd),
                "k4_gsm": _strip_private(res_k4_gsm),
                "s183c_baseline": S183C_BASELINE_NLL,
                "adaptive_cal_pareto_table": cal_pareto,
                "adaptive_selected_cfg": sel_ad,
                "adaptive_wt2": _strip_private(res_ad_wt2),
                "adaptive_wt2_drift": ad_wt2_drift,
                "adaptive_cd": _strip_private(res_ad_cd),
                "adaptive_gsm": _strip_private(res_ad_gsm),
            },
            "rooflines_and_nvml": {
                "measured_d2d_gb_per_s": d2d_gbps,
                "profile_breakdown": {"b1_k3": bd_b1_k3, "b16_k3": bd_b16_k3},
                "nvml_benchmarks": {"b1_k3": nv_b1_k3, "b1_adaptive": nv_b1_ad, "b1_k1": nv_b1_k1, "b16_k3": nv_b16_k3},
                "hardware_ceiling_notes": ceiling_notes,
            },
            "v1_comparison_deltas": v1_deltas,
            "v2_comparison_deltas": v2_deltas,
            "kill_gates": {
                "KG-SQB1": kg1,
                "KG-SQB1_details": kg1_checks,
                "KG-SQB2": kg2,
                "KG-SQB2_details": kg2_checks,
                "KG-SQB3": kg3,
                "KG-SQB3_riccati_all_pass": all(kg3_riccati_checks.values()),
                "KG-SQB3_riccati_details": kg3_riccati_checks,
                "KG-SQB3_adaptive_details": kg3_adaptive_checks,
                "KG-SQB4": kg4,
                "KG-SQB4_details": kg4_checks,
                "ALL_PASS": bool(kg1 and kg2 and kg3 and kg4),
            },
            "verdict": "PASS" if (kg1 and kg2 and kg3 and kg4) else "FAIL",
        }

        pareto_rows = "\n".join(
            f"| {r['k_min']}..{r['k_max']} | {r['tau_res_k1']:.3f}/{r['tau_res_k2']:.3f} | "
            f"{r['tau_cos_k1']:.2f}/{r['tau_cos_k2']:.2f} | {r['mean_k']:.3f} | "
            f"{r['cal_wt2_nll']:.4f} | {r['cal_wt2_drift']:+.4f} | {r['meets_both_targets']} |"
            for r in cal_pareto
        )
        def _cmp_tag(val: float, thresh: float) -> str:
            return f"<{thresh:.4f} PASS" if val < thresh else f">{thresh:.4f} FAIL"

        # M4: Verify B=2 long split-KV (seq_pos=0..259 -> b_split_cnt=4) in an isolated kv_slots=520 instance
        lib.silqing_engine_destroy(handle)
        handle = None
        handle_b2 = lib.silqing_engine_create(str(SLQI_PATH).encode("utf-8"), 2, 520)
        _require(bool(handle_b2), "ENGINE_CREATE_B2", "silqing_engine_create(B=2, kv=520) failed")
        try:
            out_b2_seq260 = np.zeros((2, UNPADDED_VOCAB), dtype=np.float32)
            _require(lib.silqing_engine_forward_tokens_batch(handle_b2, b2_seq260_np.ctypes.data, 2, 260, 3, 0.0, out_b2_seq260.ctypes.data) == 0, "FWD_B2_SEQ260", "fail")
            b2_seq260_err = float(np.max(np.abs(out_b2_seq260 - ref_b2_seq260)))
            b2_seq260_cos_min = float(min(np.dot(out_b2_seq260[i], ref_b2_seq260[i]) / (np.linalg.norm(out_b2_seq260[i]) * np.linalg.norm(ref_b2_seq260[i]) + 1e-12) for i in range(2)))
            parity["b2_seq260_max_logit_err"] = b2_seq260_err
            parity["b2_seq260_cos_sim_min"] = b2_seq260_cos_min
            kg1_checks["b2_seq260_err_le_1e3"] = b2_seq260_err <= 1.0e-3
            kg1_checks["cos_ge_099999"] = kg1_checks["cos_ge_099999"] and (b2_seq260_cos_min >= 0.99999)
            kg1 = all(kg1_checks.values())
            verdict["kill_gates"]["KG-SQB1"] = kg1
            verdict["kill_gates"]["ALL_PASS"] = bool(kg1 and kg2 and kg3 and kg4)
            verdict["verdict"] = "PASS" if verdict["kill_gates"]["ALL_PASS"] else "FAIL"
            slqi_sha_post = _sha256_file(SLQI_PATH)
            _require(slqi_sha_post == EXPECTED_SLQI_SHA256, "SLQI_POST_RUN_SHA", f"post-run sha={slqi_sha_post}")

            rep = (
                "# Track S186b (EXP-Q86b Silqing V2.1) Verification Report\n\n"
                f"- **Overall Kill-Gate Verdict:** `{verdict['verdict']}` "
                f"(`KG-SQB1={kg1}`, `KG-SQB2={kg2}`, `KG-SQB3={kg3}` [Riccati=`{all(kg3_riccati_checks.values())}`], `KG-SQB4={kg4}`)\n"
                f"- **Pack Reuse:** `{_sanitize_home_str(SLQI_PATH)}` (`{EXPECTED_SLQI_BYTES}` B, `0.0 s`, SHA256 `{slqi_sha}`)\n"
                f"- **Compile & Audit (`sm_86`):** `{comp_meta['kernels']}` main / `{comp_meta['bench_kernels']}` bench / `{comp_meta['shared_kernels']}` shared kernels, "
                f"`max_regs={comp_meta['max_regs']}`, `stack={comp_meta['stack_bytes']}`, `spill={comp_meta['spill_bytes']}`, "
                f"`SASS LDL/STL={comp_meta['sass_ldl']}/{comp_meta['sass_stl']}`\n"
                f"- **KG-SQB1 Parity & Safety:** `B=1 err={b1_err:.2e}` (`cos={b1_cos:.7f}`, top-1 `{b1_top1}`), "
                f"`B=16(pos=0) err={b16_err:.2e}` (`cos_min={parity['b16_cos_sim_min']:.7f}`, top-1 `{b16_top1_hits}/16`), "
                f"`B=16(pos=0..7) err={b16_seq8_err:.2e}`, `B=2(pos=0..259) err={b2_seq260_err:.2e}`, "
                f"`P223c step diff={float(p223c_diff.value):.2e}` (`B=1 seq4 diff={p223c_b1_seq_diff:.2e}`), VRAM `{nv_b1_k3['vram_used_bytes']/(1024**3):.3f} GiB`, "
                f"`dyn_alloc_1k={nv_b1_k3['dyn_vram_delta_bytes']}`, clean SEC/DED `{nv_b1_k3['secded_sec']}/{nv_b1_k3['secded_ded']}`, "
                f"SEC `{selftest_gpu['sec_3of3_hits']}/3`, DED `{selftest_gpu['ded_3of3_hits']}/3`, IRIS `{selftest_gpu['iris_1of1_trap']}/1`, "
                f"runtime traps `3/3`\n"
                f"- **KG-SQB2 ClassLRU/CRF & P223a (`B=1 K=3`):** `chatter_cut={nv_b1_k3['chatter_cut_frac']:.4f}` (vs filtered LRU; "
                f"`{nv_b1_k3.get('chatter_cut_vs_1hit_lru_frac', nv_b1_k3['chatter_cut_frac']):.4f}` vs 1-hit LRU), "
                f"`hit_rate={nv_b1_k3['hyst2_hit_rate']:.4f}` (`{v1_deltas['hyst2_hit_rate_delta']:+.4f}` vs V1, `{v2_deltas['hyst2_hit_rate_delta']:+.4f}` vs V2), "
                f"`kirchhoff_imb={nv_b1_k3['kirchhoff_imbalance']}`, `p223a_recall={nv_b1_k3['p223a_recall']:.4f}` (`{v1_deltas['p223a_recall_delta']:+.4f}` vs V1), "
                f"`cold_stall_frac={nv_b1_k3['p223a_stall_ratio']:.4f}` (`{v1_deltas['cold_stall_frac_delta']:+.4f}` vs V1, `{v2_deltas['cold_stall_frac_delta']:+.4f}` vs V2)\n"
                f"- **KG-SQB3 Riccati (`p>=3`) + LoopCD-Hidden + Goodfire:** `eta_p3={best_ric['eta_p3']}`, `eta_p4={best_ric['eta_p4']}`, "
                f"`alpha_cay={best_ric['alpha_cay']}`, `beta_keep_p4={best_ric['beta_keep_p4']}`, `rho_tot_p4={best_ric['rho_total_p4']}`, "
                f"`LoopCD om={loopcd_cfg}`, `s97_leak={max_s97_leak:.2e}` (V1 `0.471`, V2 `{v2_base['s97_qr_keep_leak']:.2e}`), `k3_wt2_drift={k3_wt2_drift:+.4f}`, "
                f"`p3_rho={p3_max_rho:.4f}` (V1 `0.7467`), `p3_sr={p3_max_sr:.4f}`, `p3_cos={p3_min_cos:.4f}`, `L17_k4_cos={res_k4_wt2['l17_k4_exit_cos']:.4f}`, "
                f"`K=4 NLL WT2={res_k4_wt2['nll']:.4f}` ({_cmp_tag(res_k4_wt2['nll'], S183C_BASELINE_NLL['wikitext2'])}), "
                f"`CD={res_k4_cd['nll']:.4f}` ({_cmp_tag(res_k4_cd['nll'], S183C_BASELINE_NLL['countdown'])}), "
                f"`GSM={res_k4_gsm['nll']:.4f}` ({_cmp_tag(res_k4_gsm['nll'], S183C_BASELINE_NLL['gsm8k'])}, `{v1_deltas['k4_gsm_nll_delta']:+.4f}` vs V1); "
                f"`Adaptive held-out mean_k={res_ad_wt2['mean_k']:.3f}` (V1 `5.0`), `WT2 NLL={res_ad_wt2['nll']:.4f}` (`drift={ad_wt2_drift:+.4f}`, V1 `+0.1651`)\n"
                f"- **Fast Diagnostic `#15550` & `Goodfire d_2027`:** `msg_down BF16 rel={msg_down_bf16_rel:.3e}`, `QR orth err={qr_orth_err:.2e}`, "
                f"`Goodfire peak |h|/rms={diag_15550['peak_rms_ratio_val']:.2f}` (L{diag_15550['peak_rms_ratio_layer']}, orbit top_ch={pass_top_ch}, `ch2027` max ratio `{max(ch2027_max_ratio):.2f}`)\n\n"
                "## Calibration-Only Adaptive Halting Pareto Table (`wt2_val`)\n\n"
                "| K range | tau_res (k1/k2) | tau_cos (k1/k2) | mean_k | cal WT2 NLL | drift vs K=3 | <=2.4 & <=0.02 |\n"
                "|---|---|---|---|---|---|---|\n"
                f"{pareto_rows}\n\n"
                "## KG-SQB4 NVML Throughput, Energy & Rooflines (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)\n\n"
                f"- **Measured GPU D2D Ceiling:** `{d2d_gbps:.2f} GB/s`\n"
                f"- **B=1 K=3 (1000 steps):** `{nv_b1_k3['tok_per_s']:.2f} tok/s` (`{v1_deltas['b1_k3_toks_delta']:+.2f}` vs V1 `45.66`, `{v2_deltas['b1_k3_toks_delta']:+.2f}` vs V2 `32.33`), "
                f"`avg_power={nv_b1_k3['nvml_avg_power_w']:.2f} W`, `energy_j_per_tok={nv_b1_k3['energy_j_per_tok']:.4f}`, "
                f"`energy_tok_per_j={nv_b1_k3['energy_tok_per_j']:.4f}`, `energy_wh_run={nv_b1_k3['energy_wh_run']:.6f}`, "
                f"`peak_temp_c={nv_b1_k3['peak_temp_c']:.1f}`\n"
                f"- **B=1 Adaptive (300 steps):** `{nv_b1_ad['tok_per_s']:.2f} tok/s` (`mean_k={nv_b1_ad['mean_k']:.3f}`, `{v1_deltas['b1_adapt_toks_delta']:+.2f}` vs V1 `30.11`, `{v2_deltas['b1_adapt_toks_delta']:+.2f}` vs V2 `37.54`), "
                f"`{nv_b1_ad['nvml_avg_power_w']:.2f} W`, `{nv_b1_ad['energy_j_per_tok']:.4f} J/tok`, "
                f"`{nv_b1_ad['energy_tok_per_j']:.4f} tok/J`, `{nv_b1_ad['energy_wh_run']:.6f} Wh`, `{nv_b1_ad['peak_temp_c']:.1f} C`\n"
                f"- **B=1 K=1 (300 steps):** `{nv_b1_k1['tok_per_s']:.2f} tok/s` (`{v1_deltas['b1_k1_toks_delta']:+.2f}` vs V1 `95.97`, `{v2_deltas['b1_k1_toks_delta']:+.2f}` vs V2 `62.90`), "
                f"`{nv_b1_k1['nvml_avg_power_w']:.2f} W`, `{nv_b1_k1['energy_j_per_tok']:.4f} J/tok`, "
                f"`{nv_b1_k1['energy_tok_per_j']:.4f} tok/J`, `{nv_b1_k1['energy_wh_run']:.6f} Wh`, `{nv_b1_k1['peak_temp_c']:.1f} C`\n"
                f"- **B=16 K=3 (64 steps):** `{nv_b16_k3['tok_per_s']:.2f} tok/s` (`{v1_deltas['b16_k3_toks_delta']:+.2f}` vs V1 `151.45`, `{v2_deltas['b16_k3_toks_delta']:+.2f}` vs V2 `123.10`), "
                f"`{nv_b16_k3['nvml_avg_power_w']:.2f} W`, `{nv_b16_k3['energy_j_per_tok']:.4f} J/tok`, "
                f"`{nv_b16_k3['energy_tok_per_j']:.4f} tok/J`, `{nv_b16_k3['energy_wh_run']:.6f} Wh`, `{nv_b16_k3['peak_temp_c']:.1f} C`\n"
                f"- **B=16 K=3 Profile Breakdown (ms/step):** `total={bd_b16_k3['total_ms']:.2f}` (`{v1_deltas['b16_total_ms_delta']:+.2f}` vs V1 `125.53`, `{v2_deltas['b16_total_ms_delta']:+.2f}` vs V2 `161.33`; "
                f"`attn_rtr={bd_b16_k3['attn_rtr_ms']:.2f}`, `hot_moe={bd_b16_k3['hot_moe_ms']:.2f}` [`{v1_deltas['b16_hot_moe_ms_delta']:+.2f}` vs V1 `50.16`, `{v2_deltas['b16_hot_moe_ms_delta']:+.2f}` vs V2 `90.62`], "
                f"`cold_cpu={bd_b16_k3['cold_cpu_ms']:.2f}` [`{v1_deltas['b16_cold_cpu_ms_delta']:+.2f}` vs V1 `42.91`, `{v2_deltas['b16_cold_cpu_ms_delta']:+.2f}` vs V2 `34.56`], "
                f"`post_mlp={bd_b16_k3['post_mlp_ms']:.2f}`, `lm_head={bd_b16_k3['lm_head_ms']:.2f}`)\n"
                f"- **Hardware Ceiling Accounting (Law 4):** {ceiling_notes['law4_honest_boundaries']}\n"
                f"- **Mandatory Energy Disclaimer (`{ENERGY_CONTROL_TAG}`):** {ENERGY_DISCLAIMER}\n"
            )
            _write_json_strict(VERDICT_PATH, verdict)
            _atomic_write_text(REPORT_PATH, rep)
            return verdict
        finally:
            lib.silqing_engine_destroy(handle_b2)
    finally:
        if handle is not None:
            lib.silqing_engine_destroy(handle)


def _check_artifacts_flow(prereg: dict[str, Any]) -> dict[str, Any]:
    """Offline artifact, hygiene, schema, and Stage-1/V1/V2 immutability audit (--check)."""
    _ = prereg
    hygiene = _check_repo_hygiene(require_clean_build=True)
    backprop_hits = _scan_backprop_free_sources(TRACK_DIR)
    _require(backprop_hits == 0, "BACKPROP_CALL_FOUND", f"Non-zero backprop calls in tracked sources: {backprop_hits}")
    _require(VERDICT_PATH.is_file() and REPORT_PATH.is_file(), "MISSING_ARTIFACTS", "V2_1_VERDICT.json or V2_1_REPORT.md missing")
    v = json.loads(VERDICT_PATH.read_text(encoding="utf-8"))
    rep_txt = REPORT_PATH.read_text(encoding="utf-8")
    r3_note = v.get("r3_harness_hardening")
    live_gpu_rerun_pending = isinstance(r3_note, dict) and r3_note.get("live_gpu_rerun_pending") is True
    if (
        live_gpu_rerun_pending
        and r3_note.get("post_r3_prereg_sha256") == EXPECTED_PREREG_SHA256
        and r3_note.get("post_r3_arch_sha256") == EXPECTED_ARCH_SHA256
    ):
        _require(v.get("prereg_sha256") == PRIOR_R2_PREREG_SHA256, "VERDICT_PREREG_SHA", "prior R2 prereg sha mismatch")
        _require(v.get("arch_sha256") == PRIOR_R2_ARCH_SHA256, "VERDICT_ARCH_SHA", "prior R2 arch sha mismatch")
    else:
        _require(v.get("prereg_sha256") == EXPECTED_PREREG_SHA256, "VERDICT_PREREG_SHA", "mismatch")
        _require(v.get("arch_sha256") == EXPECTED_ARCH_SHA256, "VERDICT_ARCH_SHA", "mismatch")
    _require(v.get("stage1_immutable_prereg_sha256") == EXPECTED_S1_PREREG_SHA256, "VERDICT_S1_SHA", "mismatch")
    _require(v.get("stage2_v1_prereg_sha256") == EXPECTED_V1_PREREG_SHA256, "VERDICT_V1_PREREG_SHA", "mismatch")
    _require(v.get("stage2_v1_verdict_sha256") == EXPECTED_V1_VERDICT_SHA256, "VERDICT_V1_VERDICT_SHA", "mismatch")
    _require(v.get("stage2_v2_prereg_sha256") == EXPECTED_V2_PREREG_SHA256, "VERDICT_V2_PREREG_SHA", "mismatch")
    _require(v.get("stage2_v2_verdict_sha256") == EXPECTED_V2_VERDICT_SHA256, "VERDICT_V2_VERDICT_SHA", "mismatch")
    _require(v.get("upload_authorized") is False, "UPLOAD_AUTH", "must be false")
    _require(v.get("energy_control_tag") == ENERGY_CONTROL_TAG, "ENERGY_TAG", "missing tag")
    _require(v.get("energy_disclaimer") == ENERGY_DISCLAIMER, "DISCLAIMER", "missing disclaimer")
    _require(ENERGY_DISCLAIMER in rep_txt and ENERGY_CONTROL_TAG in rep_txt, "REPORT_DISCLAIMER", "missing disclaimer in report")
    _require(v.get("verdict") in ("PASS", "FAIL"), "VERDICT_VAL", "invalid verdict")
    ceiling_txt = v.get("rooflines_and_nvml", {}).get("hardware_ceiling_notes", {}).get("law4_honest_boundaries", "")
    _require("8-tier age_steps>>6" not in ceiling_txt, "STALE_CRF_PROSE", "Stale 8-tier age_steps>>6 prose in V2_1_VERDICT.json")
    kg = v.get("kill_gates", {})
    for k in ("KG-SQB1", "KG-SQB2", "KG-SQB3", "KG-SQB4", "ALL_PASS"):
        _require(k in kg, "MISSING_KG", f"missing {k}")
    _require(kg["KG-SQB1"] == all(kg.get("KG-SQB1_details", {}).values()), "KG1_MISMATCH", "KG-SQB1 mismatch")
    _require(kg["KG-SQB2"] == all(kg.get("KG-SQB2_details", {}).values()), "KG2_MISMATCH", "KG-SQB2 mismatch")
    _require(
        kg["KG-SQB3_riccati_all_pass"] == all(kg.get("KG-SQB3_riccati_details", {}).values()),
        "KG3R_MISMATCH", "KG-SQB3 riccati mismatch",
    )
    _require(
        kg["KG-SQB3"] == (kg["KG-SQB3_riccati_all_pass"] and all(kg.get("KG-SQB3_adaptive_details", {}).values())),
        "KG3_MISMATCH", "KG-SQB3 mismatch",
    )
    _require(kg["KG-SQB4"] == all(kg.get("KG-SQB4_details", {}).values()), "KG4_MISMATCH", "KG-SQB4 mismatch")
    _require(
        kg["ALL_PASS"] == bool(kg["KG-SQB1"] and kg["KG-SQB2"] and kg["KG-SQB3"] and kg["KG-SQB4"]),
        "ALL_PASS_MISMATCH", "ALL_PASS mismatch",
    )
    ric_v = v.get("riccati_loopcd_adaptive", {})
    if not live_gpu_rerun_pending:
        bp_bytes = ric_v.get("backprop_bytes")
        bp_zero = kg.get("KG-SQB3_riccati_details", {}).get("backprop_bytes_0")
        _require(
            isinstance(bp_bytes, int) and isinstance(bp_zero, bool) and (bp_bytes == 0) == bp_zero,
            "BACKPROP_BYTES_FLAG_MISMATCH",
            f"backprop_bytes={bp_bytes} inconsistent with backprop_bytes_0={bp_zero}",
        )
    base_gsm = float(ric_v.get("s183c_baseline", {}).get("gsm8k", S183C_BASELINE_NLL["gsm8k"]))
    k4_gsm_nll = float(ric_v.get("k4_gsm", {}).get("nll", 0.0))
    _require(math.isfinite(base_gsm) and base_gsm > 0.0, "BAD_GSM_BASE", f"Invalid baseline gsm8k NLL: {base_gsm}")
    _require(math.isfinite(k4_gsm_nll) and k4_gsm_nll > 0.0, "BAD_GSM_K4", f"Invalid k4_gsm NLL: {k4_gsm_nll}")
    k4_gsm_beats = kg.get("KG-SQB3_riccati_details", {}).get("k4_gsm_beats_s183c")
    _require(
        isinstance(k4_gsm_beats, bool) and k4_gsm_beats == (k4_gsm_nll < base_gsm),
        "GSM_BEAT_MISMATCH",
        f"k4_gsm_beats_s183c={k4_gsm_beats} inconsistent with k4={k4_gsm_nll} vs base={base_gsm}",
    )
    if not k4_gsm_beats:
        gsm_lt_pat = re.compile(r"(?:<|&lt;)\s*=?\s*" + re.escape(f"{base_gsm:.4f}") + r"\d*")
        _require(gsm_lt_pat.search(rep_txt) is None, "REPORT_GSM_INEQUALITY", f"Contradictory <={base_gsm:.4f} in V2_1_REPORT.md")
    hyst2_eval_count = _verify_live_eval_hyst2_isolation()
    return {
        "mode": "check",
        "status": "PASS",
        "v2_1_verdict": v["verdict"],
        "kill_gates": {k: v["kill_gates"][k] for k in ("KG-SQB1", "KG-SQB2", "KG-SQB3", "KG-SQB4", "ALL_PASS")},
        "hyst2_isolated_eval_calls": hyst2_eval_count,
        "hygiene": hygiene,
    }


def main() -> int:
    """CLI entrypoint for Track S186b Silqing V2.1 CPU, Torch, Ref, Live-GPU, and Check modes."""
    parser = argparse.ArgumentParser(description="Silqing V2.1 (Track S186b) Verification Suite")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--stage-ref", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    prereg = _load_and_verify_prereg()
    if args.check:
        res = _check_artifacts_flow(prereg)
    elif args.torch_selftest:
        res = _torch_selftest_flow(prereg, rebuild=not args.skip_build)
    elif args.stage_ref:
        res = _stage_ref_flow(prereg)
    elif args.run_live_gpu:
        v = _run_live_gpu_flow(prereg)
        res = {
            "mode": "run-live-gpu",
            "status": "PASS",
            "v2_1_verdict": v["verdict"],
            "kill_gates": {k: v["kill_gates"][k] for k in ("KG-SQB1", "KG-SQB2", "KG-SQB3", "KG-SQB4", "ALL_PASS")},
        }
    else:
        res = _cpu_selftest_flow(prereg)
    print(json.dumps(res, sort_keys=True))
    return 0 if res.get("status") == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
