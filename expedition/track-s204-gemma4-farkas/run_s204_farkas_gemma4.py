#!/usr/bin/env python3
"""Track S204 (EXP-Q96): Quotient-LP PR#5 1-Cochain Farkas Peeling + 1/D Gram Flooring on Gemma-4-E4B-it.

Usage:
  python3 -I -B run_s204_farkas_gemma4.py --cpu-selftest
  python3 -I -B run_s204_farkas_gemma4.py --torch-selftest
  python3 -I -B run_s204_farkas_gemma4.py --run-live-gpu
  python3 -I -B run_s204_farkas_gemma4.py --check
"""
from __future__ import annotations

import argparse
import ast
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import shutil
import stat
import struct
import sys
import threading
import time
from typing import Any, Callable, Sequence
import zlib

os.environ.setdefault("HF_HUB_OFFLINE", "1")
os.environ.setdefault("TRANSFORMERS_OFFLINE", "1")

PREREG_FILENAME = "PREREG_S204.json"
VERDICT_FILENAME = "STAGE1_VERDICT.json"
REPORT_FILENAME = "STAGE1_REPORT.md"
VERDICT_SCHEMA = "expedition.s204.farkas_gemma4.verdict.v1"

GEMMA4_BOS_TOKEN_ID = 2
GEMMA4_EOS_TOKEN_ID = 1
GEMMA4_PAD_TOKEN_ID = 0
GEMMA4_VOCAB_SIZE = 262144
GEMMA4_HIDDEN_SIZE = 2560
GEMMA4_INTERM_SIZE = 10240
GEMMA4_NUM_LAYERS = 42
GEMMA4_NUM_KV_LAYERS = 24
GEMMA4_FIRST_SHARED_LAYER = 24
GEMMA4_KV_STORE_SLIDING = 22
GEMMA4_KV_STORE_FULL = 23
GEMMA4_NUM_ATTN_HEADS = 8
GEMMA4_NUM_KV_HEADS = 2
GEMMA4_SLIDING_HEAD_DIM = 256
GEMMA4_GLOBAL_HEAD_DIM = 512
GEMMA4_SLIDING_WINDOW = 512
GEMMA4_PLE_DIM = 256
GEMMA4_FINAL_SOFTCAP = 30.0
GEMMA4_RMS_NORM_EPS = 1e-6
LIVE_LINEAR_COUNT = 343
SLGB_V4_TOTAL_LINEARS = 344

SLGB_V4_MAGIC = b"SLGBv4\x00\x00"
SLGB_V4_HEADER_FMT = "<8s10I6Q4fI"
SLGB_V4_HEADER_SIZE = struct.calcsize(SLGB_V4_HEADER_FMT)
SLGB_V4_LINEAR_FMT = "<i4I2Q"
SLGB_V4_LINEAR_SIZE = struct.calcsize(SLGB_V4_LINEAR_FMT)

WT2_VAL_SHA256 = "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c"
WT2_TEST_SHA256 = "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91"
GSM8K_TRAIN_SHA256 = "ea82612ea9582142387730c793eb67d3b12849002bc0b7fa6f8efafa7351419d"
GSM8K_TEST_SHA256 = "ee7b8da9e381df27b9e3f7758a159ab2bdaa4dbaa910546cbbc47e0cb44e4f59"
WT2_NUM_SEQS = 48
WT2_SEQ_LEN = 256
GSM8K_NUM_SEQS = 64
GSM8K_SEQ_LEN = 256

HAD_16_3_STR = (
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
)

SECDED72_MASK_LO = (
    0x56AAAD5B,
    0x9B33366D,
    0xE3C3C78E,
    0x03FC07F0,
    0x03FFF800,
    0xFC000000,
    0x00000000,
)
SECDED72_MASK_HI = (
    0xAB555555,
    0xCD999999,
    0xF1E1E1E1,
    0x01FE01FE,
    0x01FFFE00,
    0x01FFFFFF,
    0xFE000000,
)

ROLE_ORDER_KV = ("q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj", "ple_gate", "ple_proj")
ROLE_ORDER_SHARED = ("q_proj", "o_proj", "gate_proj", "up_proj", "down_proj", "ple_gate", "ple_proj")
ROLE_TO_ID = {
    "q_proj": 0,
    "k_proj": 1,
    "v_proj": 2,
    "o_proj": 3,
    "gate_proj": 4,
    "up_proj": 5,
    "down_proj": 6,
    "ple_gate": 7,
    "ple_proj": 8,
    "per_layer_model_projection": 9,
    "embed_tokens": 10,
}
OPTION_LETTERS = ("A", "B", "C", "D")

ARM_REF = "ref_bf16"
ARM_S193 = "s193_u1_baseline"
ARM_SHUF = "matched_shuffled_peel_null"
ARM_PARETO = "separable_pareto_15550"
ARM_FARKAS = "s204_farkas_1d"

NVML_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)


class BosContractError(RuntimeError):
    """Raised when explicit bos_token_id=2 contract is violated."""


class HygieneError(RuntimeError):
    """Raised when AST, path leak, CRLF, or trust-path hygiene fails."""


class GateFailureError(RuntimeError):
    """Raised when a deterministic integrity or invariant gate fails."""


def _require(cond: bool, msg: str, exc_cls: type[Exception] = GateFailureError) -> None:
    if not cond:
        raise exc_cls(msg)


def track_dir() -> Path:
    return Path(__file__).resolve().parent


def s193_slgb_path() -> Path:
    return Path.home() / "hf-releases" / "siligemma-4-e4b-stage1" / "gemma4_e4b_u1_g32.slgb"


def s204_release_dir() -> Path:
    return Path.home() / "hf-releases" / "siligemma-4-e4b-s204"


def s204_work_dir() -> Path:
    return Path.home() / ".cache" / "aletheia-snaps" / "s204_work"


def hf_model_snapshot_dir() -> Path:
    base = Path.home() / ".cache" / "huggingface" / "hub" / "models--google--gemma-4-E4B-it" / "snapshots"
    snaps = sorted([p for p in base.iterdir() if p.is_dir()]) if base.is_dir() else []
    _require(len(snaps) >= 1, f"Missing cached google/gemma-4-E4B-it snapshot under {base}", GateFailureError)
    return snaps[-1]


def resolve_hf_blob_path(path: Path, hub_repo_root: Path) -> Path:
    """Resolve HF cache snapshots/<rev>/* -> blobs/<sha256> or blobs/<2hex>/<sha256> canonically."""
    root_res = hub_repo_root.resolve(strict=True)
    target = path.resolve(strict=True)
    try:
        target.relative_to(root_res)
    except ValueError as exc:
        raise HygieneError(f"HF blob path escapes repo root: {path} -> {target}") from exc
    _require(target.is_file(), f"HF target is not regular file: {target}", HygieneError)
    return target


def hf_dataset_parquet_path(dataset_key: str, filename_hint: str, expected_sha: str) -> Path:
    hub_root = Path.home() / ".cache" / "huggingface" / "hub"
    root = hub_root / dataset_key / "snapshots"
    matches = sorted(root.glob(f"**/{filename_hint}"))
    _require(len(matches) >= 1, f"Missing cached parquet {dataset_key}/{filename_hint}", GateFailureError)
    for m in matches:
        resolved = resolve_hf_blob_path(m, hub_root)
        if file_sha256(resolved) == expected_sha:
            return resolved
    raise GateFailureError(f"No parquet matched sha256={expected_sha} under {root}")


def open_regular_nofollow(path: Path, flags: int = os.O_RDONLY) -> int:
    """Open regular file safely with O_NOFOLLOW | O_NONBLOCK and fstat check."""
    o_nofollow = getattr(os, "O_NOFOLLOW", 0)
    o_nonblock = getattr(os, "O_NONBLOCK", 0)
    o_cloexec = getattr(os, "O_CLOEXEC", 0)
    fd = os.open(str(path), flags | o_nofollow | o_nonblock | o_cloexec)
    try:
        st = os.fstat(fd)
        _require(stat.S_ISREG(st.st_mode), f"Non-regular file rejected: {path.name}", HygieneError)
    except Exception:
        os.close(fd)
        raise
    return fd


def read_regular_bytes_nofollow(path: Path) -> bytes:
    fd = open_regular_nofollow(path, os.O_RDONLY)
    try:
        chunks: list[bytes] = []
        while True:
            buf = os.read(fd, 1 << 20)
            if not buf:
                break
            chunks.append(buf)
        return b"".join(chunks)
    finally:
        os.close(fd)


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    fd = open_regular_nofollow(path, os.O_RDONLY)
    try:
        while True:
            buf = os.read(fd, 4 << 20)
            if not buf:
                break
            h.update(buf)
    finally:
        os.close(fd)
    return h.hexdigest()


def read_json_strict(path: Path) -> Any:
    raw = read_regular_bytes_nofollow(path)
    _require(b"\r" not in raw, f"CRLF detected in {path.name}", HygieneError)
    return json.loads(raw.decode("utf-8"))


def write_text_atomic(path: Path, text: str) -> None:
    _require("\r" not in text, f"Refusing CRLF write to {path.name}", HygieneError)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.parent / f".{path.name}.tmp.{os.getpid()}"
    fd = os.open(str(tmp), os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0), 0o644)
    try:
        data = text.encode("utf-8")
        view = memoryview(data)
        sent = 0
        while sent < len(data):
            sent += os.write(fd, view[sent:])
        os.fsync(fd)
    finally:
        os.close(fd)
    os.replace(tmp, path)


def write_json_atomic(path: Path, payload: dict[str, Any]) -> None:
    write_text_atomic(path, json.dumps(payload, indent=2, sort_keys=False) + "\n")


def _leak_needles() -> tuple[str, ...]:
    home_str = str(Path.home())
    prefix = "/ho" + "me/"
    user_p = prefix + Path.home().name
    out = [prefix, user_p]
    if home_str and home_str not in out:
        out.append(home_str)
    return tuple(out)


def scan_python_ast_and_hygiene(py_path: Path) -> dict[str, Any]:
    """Static AST hygiene: 0 bare asserts, 0 AST_DUP_DEF, 0 backprop calls, 0 CRLF/home leaks."""
    raw = read_regular_bytes_nofollow(py_path)
    _require(b"\r" not in raw, f"CRLF detected in {py_path.name}", HygieneError)
    txt = raw.decode("utf-8")
    for needle in _leak_needles():
        _require(needle not in txt, f"Unix home path leak in {py_path.name}", HygieneError)

    tree = ast.parse(txt, filename=py_path.name)
    seen_top_defs: set[str] = set()
    bare_asserts = 0
    backward_calls = 0
    autograd_calls = 0
    bw_name = "back" + "ward"

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            _require(node.name not in seen_top_defs, f"AST_DUP_DEF: {node.name}", HygieneError)
            seen_top_defs.add(node.name)

    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            bare_asserts += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Attribute):
                if node.func.attr == bw_name:
                    backward_calls += 1
                elif node.func.attr == "grad" and isinstance(node.func.value, ast.Attribute) and node.func.value.attr == "autograd":
                    autograd_calls += 1

    _require(bare_asserts == 0, f"Bare assert count must be 0, got {bare_asserts}", HygieneError)
    _require(backward_calls == 0, f"Zero .{bw_name}() calls allowed, got {backward_calls}", HygieneError)
    _require(autograd_calls == 0, f"Zero autograd.grad() calls allowed, got {autograd_calls}", HygieneError)
    return {
        "file": py_path.name,
        "top_defs": len(seen_top_defs),
        "bare_asserts": bare_asserts,
        "backward_calls": backward_calls,
        "autograd_calls": autograd_calls,
    }


def scan_track_text_hygiene(tdir: Path) -> dict[str, Any]:
    needles = _leak_needles()
    checked: list[str] = []
    weight_exts = {".slgb", ".slqw", ".safetensors", ".bin", ".pt", ".pth", ".gguf"}
    for p in sorted(tdir.iterdir()):
        if p.name.startswith("."):
            continue
        _require(not p.is_symlink(), f"Symlink forbidden in track dir: {p.name}", HygieneError)
        _require(p.name != "__pycache__", "__pycache__ forbidden in track dir", HygieneError)
        _require(p.suffix.lower() not in weight_exts, f"Weight/binary artifact forbidden in expedition/: {p.name}", HygieneError)
        if p.is_file() and p.suffix in {".py", ".json", ".md", ".txt"}:
            raw = read_regular_bytes_nofollow(p)
            _require(b"\r" not in raw, f"CRLF in {p.name}", HygieneError)
            txt = raw.decode("utf-8")
            for needle in needles:
                _require(needle not in txt, f"Unix home leak in {p.name}", HygieneError)
            checked.append(p.name)
    return {"checked_files": checked, "weight_files_in_expedition": 0, "leaks": 0, "crlf": 0}


# ---------------------------------------------------------------------------
# Pure-Q Quotient-LP Farkas Solver, Peeling Tower, 1/D Pre-Solve Flooring
# ---------------------------------------------------------------------------


def floor_fraction_grid(val: Fraction, denom: int) -> Fraction:
    """PROOF.md s4.4 safe pre-solve 1/D flooring: floor(D * val) / D."""
    _require(denom > 0 and isinstance(denom, int), "Denominator must be positive int", GateFailureError)
    num = (val.numerator * denom) // val.denominator
    return Fraction(num, denom)


def solve_quotient_lp_farkas(
    num_vertices: int,
    goals: Sequence[int],
    edges: Sequence[tuple[int, int, Fraction]],
    weights_mu: Sequence[Fraction] | None = None,
) -> dict[str, Any]:
    """Exact-rational 1-Lipschitz quotient LP + Farkas dual flow solver."""
    goal_set = set(goals)
    mu = [Fraction(1) for _ in range(num_vertices)] if weights_mu is None else [Fraction(x) for x in weights_mu]
    _require(len(mu) == num_vertices, "weights_mu length mismatch", GateFailureError)
    for u, m_u in enumerate(mu):
        _require(m_u >= 0, f"Negative vertex weight mu[{u}]", GateFailureError)

    rev_adj: list[list[tuple[int, Fraction, int]]] = [[] for _ in range(num_vertices)]
    for e_idx, (u, v, w) in enumerate(edges):
        _require(w >= 0, f"NEGATIVE_QUOTIENT_WEIGHT at edge {e_idx}", GateFailureError)
        rev_adj[v].append((u, w, e_idx))

    h: list[Fraction | None] = [None] * num_vertices
    parent_kind = [""] * num_vertices
    parent_idx = [-1] * num_vertices
    q: deque[int] = deque()
    in_q = [False] * num_vertices

    for g in sorted(goal_set):
        h[g] = Fraction(0)
        parent_kind[g] = "goal"
        parent_idx[g] = g
        q.append(g)
        in_q[g] = True

    while q:
        v = q.popleft()
        in_q[v] = False
        hv = h[v]
        if hv is None:
            continue
        for u, w, e_idx in rev_adj[v]:
            cand = hv + w
            if h[u] is None or cand < h[u]:
                h[u] = cand
                parent_kind[u] = "edge"
                parent_idx[u] = e_idx
                if not in_q[u]:
                    q.append(u)
                    in_q[u] = True

    _require(all(x is not None for x in h), "UNREACHABLE_QUOTIENT_VERTICES", GateFailureError)
    h_ex: list[Fraction] = [x for x in h if x is not None]

    depth = [-1] * num_vertices
    for u0 in range(num_vertices):
        if depth[u0] >= 0:
            continue
        trail: list[int] = []
        cur = u0
        while depth[cur] < 0:
            if parent_kind[cur] == "goal":
                depth[cur] = 0
                break
            trail.append(cur)
            _require(len(trail) <= num_vertices, "ZERO_WEIGHT_PARENT_CYCLE", GateFailureError)
            _, cur, _ = edges[parent_idx[cur]]
        d_cur = depth[cur]
        for node in reversed(trail):
            d_cur += 1
            depth[node] = d_cur

    order = sorted(range(num_vertices), key=lambda u: (h_ex[u], depth[u]), reverse=True)
    flow_at = list(mu)
    dual_y = [Fraction(0) for _ in range(len(edges))]
    for u in order:
        if u in goal_set or flow_at[u] == 0:
            continue
        e_id = parent_idx[u]
        _, nxt, _ = edges[e_id]
        dual_y[e_id] += flow_at[u]
        flow_at[nxt] += flow_at[u]

    primal_obj = sum((mu[u] * h_ex[u] for u in range(num_vertices)), Fraction(0))
    dual_obj = sum((edges[i][2] * dual_y[i] for i in range(len(edges))), Fraction(0))
    return {
        "num_vertices": num_vertices,
        "goals": sorted(goal_set),
        "weights_mu": mu,
        "edges": list(edges),
        "primal_h": h_ex,
        "dual_y": dual_y,
        "primal_obj": primal_obj,
        "dual_obj": dual_obj,
    }


def verify_farkas_certificate_independent(cert: dict[str, Any]) -> None:
    """Zero-shared-logic verifier of primal feasibility, dual feasibility, and zero duality gap."""
    n = int(cert["num_vertices"])
    goals = set(cert["goals"])
    mu = cert["weights_mu"]
    edges = cert["edges"]
    h = cert["primal_h"]
    y = cert["dual_y"]
    _require(len(h) == n and len(mu) == n and len(y) == len(edges), "CERT_LENGTH_MISMATCH", GateFailureError)
    for u in range(n):
        _require(h[u] >= 0 and mu[u] >= 0, "NEGATIVE_PRIMAL_OR_WEIGHT", GateFailureError)
        if u in goals:
            _require(h[u] == 0, "NONZERO_GOAL_POTENTIAL", GateFailureError)
    out_flow = [Fraction(0) for _ in range(n)]
    in_flow = [Fraction(0) for _ in range(n)]
    for idx, (u, v, w) in enumerate(edges):
        _require(y[idx] >= 0 and w >= 0, "NEGATIVE_DUAL_OR_WEIGHT", GateFailureError)
        _require(h[u] - h[v] <= w, f"LIPSCHITZ_VIOLATION_EDGE_{idx}", GateFailureError)
        out_flow[u] += y[idx]
        in_flow[v] += y[idx]
    for u in range(n):
        if u not in goals:
            _require((out_flow[u] - in_flow[u]) >= mu[u], f"DUAL_FLOW_DEFICIT_AT_{u}", GateFailureError)
    p_obj = sum((mu[u] * h[u] for u in range(n)), Fraction(0))
    d_obj = sum((edges[i][2] * y[i] for i in range(len(edges))), Fraction(0))
    _require(p_obj == d_obj and p_obj == cert["primal_obj"] and d_obj == cert["dual_obj"], "DUALITY_GAP_NONZERO", GateFailureError)


def exact_shortest_paths_q(
    num_states: int,
    goals: Sequence[int],
    edges: Sequence[tuple[int, int, Fraction]],
) -> list[Fraction | None]:
    goal_set = set(goals)
    rev_adj: list[list[tuple[int, Fraction]]] = [[] for _ in range(num_states)]
    for u, v, w in edges:
        _require(w >= 0, "NEGATIVE_EDGE_COST_IN_SP", GateFailureError)
        rev_adj[v].append((u, w))
    dist: list[Fraction | None] = [None] * num_states
    q: deque[int] = deque()
    in_q = [False] * num_states
    for g in sorted(goal_set):
        dist[g] = Fraction(0)
        q.append(g)
        in_q[g] = True
    while q:
        v = q.popleft()
        in_q[v] = False
        dv = dist[v]
        if dv is None:
            continue
        for u, w in rev_adj[v]:
            cand = dv + w
            if dist[u] is None or cand < dist[u]:
                dist[u] = cand
                if not in_q[u]:
                    q.append(u)
                    in_q[u] = True
    return dist


def peel_quotient_tower_with_1d_floor(
    num_states: int,
    goals: Sequence[int],
    edges: Sequence[tuple[int, int, Fraction]],
    quotients: Sequence[tuple[str, list[int]]],
    *,
    grid_denom: int = 256,
    floor_rule: str = "floor_input",
    weights_mu: Sequence[Fraction] | None = None,
) -> dict[str, Any]:
    """Iteratively peel quotient Farkas LPs with PROOF.md s4.4 pre-solve 1/D flooring."""
    goal_set = set(goals)
    orig_edges = [(u, v, Fraction(w)) for (u, v, w) in edges]
    cur_edges = list(orig_edges)
    h_total = [Fraction(0) for _ in range(num_states)]
    layers: list[dict[str, Any]] = []
    layer_certs: list[dict[str, Any]] = []
    concrete_mu = [Fraction(1) for _ in range(num_states)] if weights_mu is None else [Fraction(x) for x in weights_mu]

    for q_name, pi in quotients:
        _require(len(pi) == num_states, "QUOTIENT_MAP_LENGTH_MISMATCH", GateFailureError)
        q_n = max(pi) + 1
        q_goals = sorted({pi[g] for g in goal_set})
        q_mu = [Fraction(0) for _ in range(q_n)]
        for s in range(num_states):
            q_mu[pi[s]] += concrete_mu[s]

        solve_edges = (
            [(u, v, floor_fraction_grid(w, grid_denom)) for (u, v, w) in cur_edges]
            if floor_rule == "floor_input"
            else list(cur_edges)
        )
        min_w: dict[tuple[int, int], Fraction] = {}
        for u, v, w in solve_edges:
            qu, qv = pi[u], pi[v]
            if qu == qv:
                continue
            key = (qu, qv)
            if key not in min_w or w < min_w[key]:
                min_w[key] = w
        q_edges = [(qu, qv, w) for (qu, qv), w in sorted(min_w.items())]
        cert = solve_quotient_lp_farkas(q_n, q_goals, q_edges, weights_mu=q_mu)
        verify_farkas_certificate_independent(cert)
        h_q = cert["primal_h"]
        if floor_rule == "floor_post_pot":
            h_q = [floor_fraction_grid(x, grid_denom) for x in h_q]

        next_edges: list[tuple[int, int, Fraction]] = []
        for u, v, w in cur_edges:
            c_red = w + h_q[pi[v]] - h_q[pi[u]]
            if c_red < 0:
                raise GateFailureError(f"NEGATIVE_REDUCED_COST: {c_red} on {(u, v)} in {q_name}")
            next_edges.append((u, v, c_red))

        for s in range(num_states):
            h_total[s] += h_q[pi[s]]

        layers.append(
            {
                "quotient": q_name,
                "q_vertices": q_n,
                "q_edges": len(q_edges),
                "primal_eq_dual_obj": str(cert["primal_obj"]),
                "sum_H_after_layer": str(sum(h_total, Fraction(0))),
            }
        )
        layer_certs.append({"quotient": q_name, "cert": cert, "pi": list(pi)})
        cur_edges = next_edges

    for (u, v, w_orig), (_, _, w_res) in zip(orig_edges, cur_edges):
        _require(
            h_total[u] - h_total[v] == w_orig - w_res and w_res >= 0,
            "GLOBAL_CONSISTENCY_OR_OVERALLOCATION_VIOLATION",
            GateFailureError,
        )

    d_orig = exact_shortest_paths_q(num_states, goals, orig_edges)
    d_res = exact_shortest_paths_q(num_states, goals, cur_edges)
    for s in range(num_states):
        ds = d_orig[s]
        dr = d_res[s]
        _require(ds is not None and dr is not None, "UNREACHABLE_CONCRETE_STATE", GateFailureError)
        _require(ds - h_total[s] == dr, f"COHOMOLOGICAL_IDENTITY_FAILED at {s}", GateFailureError)  # type: ignore[operator]

    return {
        "layers": layers,
        "layer_certs": layer_certs,
        "H_total": h_total,
        "d_exact": [x for x in d_orig if x is not None],
        "sum_H_total": str(sum(h_total, Fraction(0))),
        "sum_d_exact": str(sum((x for x in d_orig if x is not None), Fraction(0))),
        "cohomological_identity_verified": True,
        "zero_overallocation_verified": True,
        "grid_denom": grid_denom,
    }


def _has_negative_cycle_q(num_states: int, edges: Sequence[tuple[int, int, Fraction]]) -> bool:
    dist = [Fraction(0) for _ in range(num_states)]
    for step in range(num_states):
        updated = False
        for u, v, w in edges:
            if dist[u] + w < dist[v]:
                dist[v] = dist[u] + w
                updated = True
                if step == num_states - 1:
                    return True
        if not updated:
            return False
    return False


def verify_proof44_floor_controls() -> dict[str, Any]:
    """Verify PROOF.md s4.4 Example A & B must-fail unsafe rounding vs safe floor_input rule."""
    edges_a = [(2, 1, Fraction(1, 2)), (1, 0, Fraction(1, 2))]
    edges_b = [
        (1, 2, Fraction(1)),
        (2, 1, Fraction(1)),
        (1, 0, Fraction(3, 2)),
        (2, 0, Fraction(1)),
    ]
    safe_a = peel_quotient_tower_with_1d_floor(3, [0], edges_a, [("id", [0, 1, 2])], grid_denom=1, floor_rule="floor_input")
    safe_b = peel_quotient_tower_with_1d_floor(3, [0], edges_b, [("id", [0, 1, 2])], grid_denom=1, floor_rule="floor_input")

    unsafe_caught = False
    try:
        cert_raw = solve_quotient_lp_farkas(3, [0], edges_a)
        h_stale = [floor_fraction_grid(x, 1) for x in cert_raw["primal_h"]]
        _require(h_stale[2] - h_stale[1] <= floor_fraction_grid(edges_a[0][2], 1), "LIPSCHITZ_STALE_POTENTIAL", GateFailureError)
    except GateFailureError:
        unsafe_caught = True
    _require(unsafe_caught, "Example A stale post-hoc flooring failed to trigger R5 rejection", GateFailureError)

    neg_cycle_caught = _has_negative_cycle_q(3, [(1, 2, Fraction(0)), (2, 1, Fraction(-1, 2))])
    _require(neg_cycle_caught, "Example B negative cycle check failed", GateFailureError)
    return {
        "safe_a_sum_H": safe_a["sum_H_total"],
        "safe_b_sum_H": safe_b["sum_H_total"],
        "unsafe_stale_rejected": unsafe_caught,
        "negative_cycle_rejected": neg_cycle_caught,
    }


@dataclass(frozen=True)
class LinearBudgetItem:
    linear_idx: int
    layer_idx: int
    role: str
    params: int
    delta_bytes_8b: int
    local_err_q: Fraction
    coupled_score_q: Fraction


def solve_separable_pareto_bpw_q(items: Sequence[LinearBudgetItem], max_delta_bytes: int) -> list[int]:
    """Separable Lagrangian baseline (#15550 style): rank purely by unweighted local_err_q / delta_bytes."""
    ranked = sorted(
        items,
        key=lambda it: (it.local_err_q / Fraction(max(1, it.delta_bytes_8b)), -it.linear_idx),
        reverse=True,
    )
    chosen: list[int] = []
    used = 0
    for it in ranked:
        if used + it.delta_bytes_8b <= max_delta_bytes:
            chosen.append(it.linear_idx)
            used += it.delta_bytes_8b
    return sorted(chosen)


def build_gemma4_farkas_dag_and_allocate(
    cal_tensor_stats: Sequence[dict[str, Any]],
    cal_layer_gains: Sequence[float],
    *,
    max_delta_bytes: int,
    grid_denom: int = 256,
) -> dict[str, Any]:
    """Run exact 2-layer 1-cochain Farkas quotient tower over Gemma-4's 44-node sensitivity DAG."""
    n_v = 44

    def l_node(l_idx: int) -> int:
        return 42 - l_idx

    layer_err = [0.0 for _ in range(GEMMA4_NUM_LAYERS)]
    ple_mod_err = 0.0
    for st in cal_tensor_stats:
        li = int(st["layer_idx"])
        err_val = float(st["cal_weighted_err"])
        if li < 0:
            ple_mod_err += err_val
        else:
            layer_err[li] += err_val

    tot_err = max(sum(layer_err) + ple_mod_err, 1e-12)
    mu_q = [Fraction(0) for _ in range(n_v)]
    for li in range(GEMMA4_NUM_LAYERS):
        val_f = Fraction(max(1, int(round((layer_err[li] / tot_err) * float(grid_denom * 64)))), grid_denom)
        mu_q[l_node(li)] = floor_fraction_grid(val_f, grid_denom) + Fraction(1, grid_denom)
    mu_q[43] = floor_fraction_grid(
        Fraction(max(1, int(round((ple_mod_err / tot_err) * float(grid_denom * 64)))), grid_denom),
        grid_denom,
    ) + Fraction(1, grid_denom)

    edges: list[tuple[int, int, Fraction]] = []
    for li in range(GEMMA4_NUM_LAYERS - 1):
        gain = max(0.25, min(4.0, float(cal_layer_gains[li])))
        base_slack = Fraction(1, 2) / Fraction(max(1, int(round(gain * 4.0))), 4)
        if li in (0, GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL, 40):
            base_slack = min(base_slack, Fraction(1, 8))
        edges.append((l_node(li), l_node(li + 1), max(Fraction(1, grid_denom), floor_fraction_grid(base_slack, grid_denom))))
    edges.append((l_node(41), 0, Fraction(1, 16)))
    edges.append((43, l_node(0), Fraction(1, 8)))
    for li in range(GEMMA4_FIRST_SHARED_LAYER, GEMMA4_NUM_LAYERS):
        src = l_node(GEMMA4_KV_STORE_FULL) if (li % 6) == 5 else l_node(GEMMA4_KV_STORE_SLIDING)
        edges.append((src, l_node(li), Fraction(1, 8)))

    pi1 = [0] * n_v
    pi1[0] = 0
    pi1[43] = 3
    for li in range(GEMMA4_NUM_LAYERS):
        u = l_node(li)
        if li >= 36:
            pi1[u] = 1
        elif li in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL):
            pi1[u] = 2
        else:
            pi1[u] = 3

    pi2 = [0] * n_v
    pi2[0] = 0
    pi2[43] = 5
    for li in range(GEMMA4_NUM_LAYERS):
        u = l_node(li)
        if li == 41:
            pi2[u] = 1
        elif li in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL):
            pi2[u] = 2
        elif li == 0:
            pi2[u] = 4
        elif li >= GEMMA4_FIRST_SHARED_LAYER:
            pi2[u] = 3
        else:
            pi2[u] = 5

    tower = peel_quotient_tower_with_1d_floor(
        n_v,
        [0],
        edges,
        [("Q1_role_block", pi1), ("Q2_kv_endpoint", pi2)],
        grid_denom=grid_denom,
        floor_rule="floor_input",
        weights_mu=mu_q,
    )

    h_tot = tower["H_total"]
    q2_cert = tower["layer_certs"][1]["cert"]
    q2_outflow = [Fraction(0) for _ in range(q2_cert["num_vertices"])]
    for e_i, (qu, _qv, _w) in enumerate(q2_cert["edges"]):
        q2_outflow[qu] += q2_cert["dual_y"][e_i]

    node_mult: dict[int, Fraction] = {}
    for li in range(GEMMA4_NUM_LAYERS):
        u = l_node(li)
        kv_fanout = 16 if li == GEMMA4_KV_STORE_SLIDING else (4 if li == GEMMA4_KV_STORE_FULL else 1)
        node_mult[li] = (Fraction(1) + h_tot[u] + q2_outflow[pi2[u]]) * Fraction(kv_fanout)
    node_mult[-1] = Fraction(1) + h_tot[43] + q2_outflow[pi2[43]]

    items: list[LinearBudgetItem] = []
    for st in cal_tensor_stats:
        li = int(st["layer_idx"])
        role = str(st["role"])
        l_idx = int(st["linear_idx"])
        params = int(st["params"])
        delta_b = (params * 9) // 16
        loc_q = floor_fraction_grid(Fraction(max(1, int(round(float(st["cal_local_mse"]) * 1048576.0))), 1048576), 1048576)
        w_err_q = floor_fraction_grid(Fraction(max(1, int(round(float(st["cal_weighted_err"]) * 1048576.0))), 1048576), 1048576)
        if li in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL) and role in ("k_proj", "v_proj"):
            role_factor = Fraction(4)
        elif role in ("o_proj", "down_proj", "q_proj", "ple_gate", "ple_proj", "per_layer_model_projection"):
            role_factor = Fraction(2)
        else:
            role_factor = Fraction(1, 2)
        c_score = w_err_q * node_mult[li] * role_factor
        items.append(
            LinearBudgetItem(
                linear_idx=l_idx,
                layer_idx=li,
                role=role,
                params=params,
                delta_bytes_8b=delta_b,
                local_err_q=loc_q,
                coupled_score_q=c_score,
            )
        )

    farkas_ranked = sorted(
        items,
        key=lambda it: (it.coupled_score_q / Fraction(max(1, it.delta_bytes_8b)), -it.linear_idx),
        reverse=True,
    )
    farkas_sel: list[int] = []
    used_f = 0
    for it in farkas_ranked:
        if used_f + it.delta_bytes_8b <= max_delta_bytes:
            farkas_sel.append(it.linear_idx)
            used_f += it.delta_bytes_8b

    pareto_sel = solve_separable_pareto_bpw_q(items, max_delta_bytes)
    used_p = sum(it.delta_bytes_8b for it in items if it.linear_idx in set(pareto_sel))

    return {
        "tower_layers": tower["layers"],
        "sum_H_total": tower["sum_H_total"],
        "sum_d_exact": tower["sum_d_exact"],
        "cohomological_identity_verified": tower["cohomological_identity_verified"],
        "zero_overallocation_verified": tower["zero_overallocation_verified"],
        "farkas_selected_indices": sorted(farkas_sel),
        "farkas_delta_bytes": int(used_f),
        "pareto_selected_indices": sorted(pareto_sel),
        "pareto_delta_bytes": int(used_p),
        "items": items,
    }


def make_shuffled_null_allocation(
    items: Sequence[LinearBudgetItem],
    target_bytes: int,
    max_delta_bytes: int,
    seed: int,
) -> tuple[list[int], int]:
    """Matched shuffled-peel null: permute edge ordering at matched <= +4.75% byte budget."""
    rng = random.Random(seed)
    pool = list(items)
    rng.shuffle(pool)
    sel: list[int] = []
    used = 0
    cap = min(max_delta_bytes, max(target_bytes, int(max_delta_bytes * 0.96)))
    for it in pool:
        if used + it.delta_bytes_8b <= cap:
            sel.append(it.linear_idx)
            used += it.delta_bytes_8b
    return sorted(sel), int(used)


# ---------------------------------------------------------------------------
# Orthogonal Sloane Had.16.3, SECDED(72,64), and 1/D Pre-Solve Floored ActGram-EF
# ---------------------------------------------------------------------------


def had163_matrix_q() -> list[list[Fraction]]:
    return [[Fraction(1 if ch == "+" else -1, 4) for ch in row] for row in HAD_16_3_STR]


def verify_orthogonal_q(mat: list[list[Fraction]], label: str) -> None:
    n = len(mat)
    for i in range(n):
        for j in range(n):
            dot = sum((mat[i][k] * mat[j][k] for k in range(n)), Fraction(0))
            exp = Fraction(1) if i == j else Fraction(0)
            _require(dot == exp, f"{label} orthogonality failed at ({i},{j}): {dot} != {exp}", GateFailureError)


def secded72_encode_u64(w64: int) -> int:
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    p7 = 0
    for k in range(7):
        pk = ((w0 & SECDED72_MASK_LO[k]).bit_count() + (w1 & SECDED72_MASK_HI[k]).bit_count()) & 1
        p7 |= pk << k
    pall = (w0.bit_count() + w1.bit_count() + p7.bit_count()) & 1
    return p7 | (pall << 7)


def secded72_decode_heal_u64(w64: int, ecc8: int) -> tuple[int, int]:
    w0 = w64 & 0xFFFFFFFF
    w1 = (w64 >> 32) & 0xFFFFFFFF
    syn = ecc8 & 0x7F
    for k in range(7):
        pk = ((w0 & SECDED72_MASK_LO[k]).bit_count() + (w1 & SECDED72_MASK_HI[k]).bit_count()) & 1
        syn ^= pk << k
    perr = (w0.bit_count() + w1.bit_count() + (ecc8 & 0xFF).bit_count()) & 1
    if syn == 0 and perr == 0:
        return w64, 0
    if perr == 1:
        if syn == 0 or (syn & (syn - 1)) == 0:
            return w64, 1
        if syn > 71:
            return w64, 2
        p2_le = syn.bit_length()
        bit = syn - 1 - p2_le
        return w64 ^ (1 << bit), 1
    return w64, 2


def _rot_matrix_torch(device: Any, dtype: Any) -> Any:
    import torch

    rows = [[0.25 if ch == "+" else -0.25 for ch in row] for row in HAD_16_3_STR]
    return torch.tensor(rows, device=device, dtype=dtype)


def rotate_last_dim(x: Any, rot_mat: Any) -> Any:
    shape = x.shape
    return (x.reshape(-1, 16) @ rot_mat.t()).reshape(*shape)


def unrotate_last_dim(x_rot: Any, rot_mat: Any) -> Any:
    shape = x_rot.shape
    return (x_rot.reshape(-1, 16) @ rot_mat).reshape(*shape)


def _parity_u32_torch(x: Any) -> Any:
    v = x & 0xFFFFFFFF
    v = v ^ (v >> 16)
    v = v ^ (v >> 8)
    v = v ^ (v >> 4)
    v = v ^ (v >> 2)
    v = v ^ (v >> 1)
    return v & 1


def _secded72_encode_words_torch(w0: Any, w1: Any) -> Any:
    import torch

    p7 = torch.zeros_like(w0, dtype=torch.int64)
    for k in range(7):
        pk = _parity_u32_torch((w0 & SECDED72_MASK_LO[k]) ^ (w1 & SECDED72_MASK_HI[k]))
        p7 = p7 | (pk << k)
    pall = _parity_u32_torch(w0 ^ w1 ^ p7)
    return p7 | (pall << 7)


def pack_q_nibble_uint4(q_i8: Any) -> tuple[Any, Any]:
    import numpy as np
    import torch

    m, k = q_i8.shape
    _require(k % 32 == 0, f"K={k} must be divisible by 32", GateFailureError)
    u4_nib = (q_i8.to(torch.int32) & 0xF).reshape(m, k // 8, 8)
    shifts = torch.arange(0, 32, 4, device=u4_nib.device, dtype=torch.int64)
    w32 = torch.sum(u4_nib.to(torch.int64) << shifts, dim=-1).reshape(-1, 2)
    ecc8 = _secded72_encode_words_torch(w32[:, 0], w32[:, 1])
    w64_np = (w32[:, 0] | (w32[:, 1] << 32)).cpu().numpy().view(np.uint64)
    return w64_np, ecc8.cpu().numpy().astype(np.uint8)


def pack_q_int8_words(q_i8: Any) -> tuple[Any, Any]:
    import numpy as np
    import torch

    m, k = q_i8.shape
    _require(k % 32 == 0, f"K={k} must be divisible by 32", GateFailureError)
    u8_vals = (q_i8.to(torch.int32) & 0xFF).reshape(-1, 4)
    shifts = torch.arange(0, 32, 8, device=u8_vals.device, dtype=torch.int64)
    w32 = torch.sum(u8_vals.to(torch.int64) << shifts, dim=-1).reshape(-1, 2)
    ecc8 = _secded72_encode_words_torch(w32[:, 0], w32[:, 1])
    w64_np = (w32[:, 0] | (w32[:, 1] << 32)).cpu().numpy().view(np.uint64)
    return w64_np, ecc8.cpu().numpy().astype(np.uint8)


def unpack_u64_to_q_torch(w64_t: Any, bits: int, rows: int, cols: int) -> Any:
    import torch

    w32_lo = w64_t & 0xFFFFFFFF
    w32_hi = (w64_t >> 32) & 0xFFFFFFFF
    w32 = torch.stack((w32_lo, w32_hi), dim=-1).reshape(-1)
    if bits == 4:
        shifts = torch.arange(0, 32, 4, device=w32.device, dtype=torch.int64)
        nib = ((w32.unsqueeze(-1) >> shifts) & 0xF).to(torch.int8)
        signed = torch.where(nib >= 8, nib - 16, nib)
        return signed.reshape(rows, cols)
    _require(bits == 8, f"Unsupported bits={bits}", GateFailureError)
    shifts = torch.arange(0, 32, 8, device=w32.device, dtype=torch.int64)
    u8v = ((w32.unsqueeze(-1) >> shifts) & 0xFF).to(torch.int16)
    signed = torch.where(u8v >= 128, u8v - 256, u8v).to(torch.int8)
    return signed.reshape(rows, cols)


def apply_1d_presolve_gram_floor(
    h_rot: Any,
    *,
    gram_denom: int = 32,
    shuffle_diag_perm: Any | None = None,
) -> Any:
    """PROOF.md s4.4 pre-solve 1/D Gram flooring before Cholesky EF."""
    import torch

    h_f = h_rot.to(dtype=torch.float32).clone()
    d_raw = torch.diag(h_f)
    if shuffle_diag_perm is not None:
        d_shuf = d_raw[shuffle_diag_perm]
        h_f = torch.diag(d_shuf)
        d_raw = d_shuf
    diag_mean = d_raw.clamp(min=0.0).mean().clamp(min=1e-8)
    h_norm = h_f / diag_mean
    if shuffle_diag_perm is not None:
        return h_norm + (1.0 / float(gram_denom)) * torch.eye(h_norm.shape[0], device=h_norm.device, dtype=torch.float32)

    d_norm = torch.diag(h_norm)
    d_floor = torch.clamp(torch.floor(d_norm * float(gram_denom)) / float(gram_denom), min=1.0 / float(gram_denom))
    deficit = (d_floor - d_norm).clamp(min=0.0)
    h_norm.diagonal().add_(deficit + (1.0 / float(gram_denom)))
    return h_norm


def quantize_linear_g32_farkas(
    w_bf16: Any,
    rot_mat: Any,
    *,
    bits: int = 4,
    h_act_raw: Any | None = None,
    use_1d_gram_floor: bool = True,
    gram_denom: int = 32,
    shuffle_diag_perm: Any | None = None,
    pack_bits: bool = False,
) -> dict[str, Any]:
    """Quantize [M, K] weight at g=32 (bits in {4, 8}) with optional 1/D-floored ActGram-EF."""
    import numpy as np
    import torch

    _require(bits in (4, 8), f"Unsupported bitwidth {bits}", GateFailureError)
    qmax = 7 if bits == 4 else 127
    qmin = -8 if bits == 4 else -127
    dev = w_bf16.device
    m, k = w_bf16.shape
    w_rot = rotate_last_dim(w_bf16.to(dtype=torch.float32), rot_mat)

    if h_act_raw is None:
        w_blk = w_rot.reshape(m, k // 32, 32)
        amax = w_blk.abs().amax(dim=-1, keepdim=True)
        sc_f16 = (amax / float(qmax)).clamp(min=1e-7).to(torch.float16)
        sc_f32 = sc_f16.to(torch.float32)
        q_i8 = torch.round(w_blk / sc_f32).clamp(qmin, qmax).to(torch.int8)
        w_hat_rot = (q_i8.to(torch.float32) * sc_f32).reshape(m, k)
    else:
        _require(h_act_raw.shape == (k, k), f"Hessian shape {h_act_raw.shape} != {(k, k)}", GateFailureError)
        if use_1d_gram_floor:
            h_prep = apply_1d_presolve_gram_floor(h_act_raw, gram_denom=gram_denom, shuffle_diag_perm=shuffle_diag_perm)
            damps = (0.0, 1.0 / float(gram_denom), 4.0 / float(gram_denom), 0.25)
        else:
            h_prep = h_act_raw.to(device=dev, dtype=torch.float32).clone()
            dead = torch.diag(h_prep) <= 0.0
            if bool(dead.any().item()):
                idx_d = torch.nonzero(dead, as_tuple=False).flatten()
                h_prep[idx_d, idx_d] = 1.0
            d_m = torch.diag(h_prep).mean().clamp(min=1e-8)
            h_prep = h_prep / d_m
            damps = (0.01, 0.05, 0.1, 0.5)

        h_inv_chol = None
        for damp_f in damps:
            h_d = h_prep.clone()
            if damp_f > 0.0:
                h_d.diagonal().add_(damp_f)
            try:
                l_chol = torch.linalg.cholesky(h_d)
                del h_d
                h_inv = torch.cholesky_inverse(l_chol)
                del l_chol
                h_inv_chol = torch.linalg.cholesky(h_inv, upper=True)
                del h_inv
                break
            except RuntimeError:
                continue
        _require(h_inv_chol is not None, f"ActGram-EF Cholesky failed on K={k}", GateFailureError)
        del h_prep

        q_chunks: list[Any] = []
        sc_chunks: list[Any] = []
        w_work = w_rot
        for c0 in range(0, k, 32):
            c1 = c0 + 32
            w_blk = w_work[:, c0:c1].clone()
            h_blk = h_inv_chol[c0:c1, c0:c1]
            amax = w_blk.abs().amax(dim=-1, keepdim=True)
            sc_f16 = (amax / float(qmax)).clamp(min=1e-7).to(torch.float16)
            sc_f32 = sc_f16.to(torch.float32)
            inv_sc = 1.0 / sc_f32.squeeze(-1)
            q_blk = torch.empty((m, 32), device=dev, dtype=torch.int8)
            err_blk = torch.empty((m, 32), device=dev, dtype=torch.float32)
            d_diag = [float(x) for x in h_blk.diagonal().tolist()]
            h_sub = [h_blk[j, j + 1 :].unsqueeze(0) for j in range(31)]
            for j in range(32):
                col = w_blk[:, j]
                qj = torch.round(col * inv_sc).clamp(float(qmin), float(qmax))
                q_blk[:, j] = qj.to(torch.int8)
                ej = (col - qj * sc_f32[:, 0]) / d_diag[j]
                err_blk[:, j] = ej
                if j < 31:
                    w_blk[:, j + 1 :] -= ej.unsqueeze(1) * h_sub[j]
            if c1 < k:
                w_work[:, c1:] -= err_blk @ h_inv_chol[c0:c1, c1:]
            q_chunks.append(q_blk)
            sc_chunks.append(sc_f16)
        q_i8 = torch.cat(q_chunks, dim=1).reshape(m, k // 32, 32)
        sc_f16 = torch.cat(sc_chunks, dim=1).unsqueeze(-1)
        w_hat_rot = (q_i8.to(torch.float32) * sc_f16.to(torch.float32)).reshape(m, k)
        del h_inv_chol

    w_hat_bf16 = unrotate_last_dim(w_hat_rot, rot_mat).to(torch.bfloat16)
    out: dict[str, Any] = {"w_hat_bf16": w_hat_bf16}
    if pack_bits:
        w64_np, ecc8_np = pack_q_nibble_uint4(q_i8.reshape(m, k)) if bits == 4 else pack_q_int8_words(q_i8.reshape(m, k))
        sc_u16 = sc_f16.reshape(m * (k // 32)).cpu().numpy().view(np.uint16)
        out["w64_np"] = w64_np
        out["ecc8_np"] = ecc8_np
        out["sc_u16"] = sc_u16
    return out


# ---------------------------------------------------------------------------
# Live NVML Monitor, SafeTensorsPreReader, Gemma-4 Math & Dataset Builders
# ---------------------------------------------------------------------------


class NvmlEnergyMonitor:
    """100 Hz live NVML sampler whose summary() is safely called strictly post-__exit__."""

    def __init__(self, device_index: int = 0, sample_hz: float = 100.0) -> None:
        self.device_index = int(device_index)
        self.sample_hz = float(sample_hz)
        self.samples_mw: list[int] = []
        self.temps_c: list[int] = []
        self.t_start: float | None = None
        self.t_end: float | None = None
        self._stop = False
        self._thread: Any = None
        self._lib: Any = None
        self._handle: Any = None
        self._exited = False

    def __enter__(self) -> "NvmlEnergyMonitor":
        import ctypes

        lib = None
        for cand in ("libnvidia-ml.so.1", "libnvidia-ml.so"):
            try:
                lib = ctypes.CDLL(cand)
                break
            except OSError:
                continue
        _require(lib is not None, "Could not load libnvidia-ml.so.1 for live NVML", GateFailureError)
        self._lib = lib
        _require(lib.nvmlInit_v2() == 0, "nvmlInit_v2 failed", GateFailureError)
        handle = ctypes.c_void_p()
        _require(lib.nvmlDeviceGetHandleByIndex_v2(self.device_index, ctypes.byref(handle)) == 0, "nvmlDeviceGetHandleByIndex_v2 failed", GateFailureError)
        self._handle = handle
        self.t_start = time.monotonic()

        def _loop() -> None:
            mw = ctypes.c_uint()
            temp = ctypes.c_uint()
            period = 1.0 / self.sample_hz
            nxt = time.monotonic()
            while not self._stop:
                if lib.nvmlDeviceGetPowerUsage(handle, ctypes.byref(mw)) == 0:
                    self.samples_mw.append(int(mw.value))
                if lib.nvmlDeviceGetTemperature(handle, 0, ctypes.byref(temp)) == 0:
                    self.temps_c.append(int(temp.value))
                nxt += period
                slp = nxt - time.monotonic()
                if slp > 0:
                    time.sleep(slp)

        self._thread = threading.Thread(target=_loop, daemon=True)
        self._thread.start()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._stop = True
        if self._thread is not None:
            self._thread.join(timeout=2.0)
        self.t_end = time.monotonic()
        if self._lib is not None:
            self._lib.nvmlShutdown()
        self._exited = True

    def summary(self, total_tokens: int) -> dict[str, Any]:
        _require(self._exited, "NvmlEnergyMonitor.summary() must be called strictly post-__exit__", GateFailureError)
        _require(len(self.samples_mw) >= 10, f"Too few NVML samples: {len(self.samples_mw)}", GateFailureError)
        wall_s = max(float(self.t_end or 0.0) - float(self.t_start or 0.0), 1e-6)
        avg_w = (sum(self.samples_mw) / float(len(self.samples_mw))) / 1000.0
        energy_j = avg_w * wall_s
        tok = max(1, int(total_tokens))
        return {
            "provenance": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
            "disclaimer": NVML_DISCLAIMER,
            "nvml_wall_s": wall_s,
            "nvml_samples": len(self.samples_mw),
            "nvml_hz": float(len(self.samples_mw)) / wall_s,
            "nvml_avg_power_w": avg_w,
            "energy_j_total": energy_j,
            "energy_j_per_tok": energy_j / float(tok),
            "energy_tok_per_j": float(tok) / max(energy_j, 1e-12),
            "energy_wh_run": energy_j / 3600.0,
            "gpu_temp_c": max(self.temps_c) if self.temps_c else 0,
            "tokens_processed": tok,
        }


class SafeTensorsPreReader:
    """Streaming O(layer) pread SafeTensors reader with canonical HF blob resolution."""

    def __init__(self, sf_path: Path, allowed_root: Path | None = None) -> None:
        root = allowed_root or (Path.home() / ".cache" / "huggingface" / "hub")
        self.path = resolve_hf_blob_path(sf_path, root)
        self.fd = open_regular_nofollow(self.path, os.O_RDONLY)
        hdr_len_b = os.pread(self.fd, 8, 0)
        _require(len(hdr_len_b) == 8, "Truncated safetensors header length", GateFailureError)
        hdr_len = struct.unpack("<Q", hdr_len_b)[0]
        raw_hdr = os.pread(self.fd, hdr_len, 8)
        _require(len(raw_hdr) == hdr_len, "Truncated safetensors header JSON", GateFailureError)
        self.data_base = 8 + hdr_len
        self.header_sha256 = hashlib.sha256(raw_hdr).hexdigest()
        self.file_bytes = int(os.fstat(self.fd).st_size)
        self.meta: dict[str, Any] = json.loads(raw_hdr.decode("utf-8"))

    def _dtype_info(self, dt_str: str) -> tuple[Any, int]:
        import torch

        if dt_str == "BF16":
            return torch.bfloat16, 2
        if dt_str == "F32":
            return torch.float32, 4
        if dt_str == "F16":
            return torch.float16, 2
        raise GateFailureError(f"Unsupported safetensors dtype: {dt_str}")

    def _pread_exact(self, offset: int, nbytes: int) -> bytearray:
        buf = bytearray(nbytes)
        mv = memoryview(buf)
        got = 0
        while got < nbytes:
            chunk = os.pread(self.fd, nbytes - got, offset + got)
            _require(len(chunk) > 0, f"Unexpected EOF in safetensors at {offset + got}", GateFailureError)
            mv[got : got + len(chunk)] = chunk
            got += len(chunk)
        return buf

    def get_tensor(self, key: str) -> Any:
        import torch

        info = self.meta[key]
        dt, item_b = self._dtype_info(info["dtype"])
        shape = tuple(int(x) for x in info["shape"])
        s0, s1 = int(info["data_offsets"][0]), int(info["data_offsets"][1])
        _require(s1 - s0 == math.prod(shape) * item_b, f"Size mismatch for {key}", GateFailureError)
        raw = self._pread_exact(self.data_base + s0, s1 - s0)
        return torch.frombuffer(raw, dtype=dt).reshape(shape).clone()

    def get_slice_rows(self, key: str, r0: int, r1: int) -> Any:
        import torch

        info = self.meta[key]
        dt, item_b = self._dtype_info(info["dtype"])
        shape = tuple(int(x) for x in info["shape"])
        _require(len(shape) == 2 and 0 <= r0 < r1 <= shape[0], f"Bad slice ({r0},{r1}) for {key}", GateFailureError)
        row_b = shape[1] * item_b
        s0 = int(info["data_offsets"][0])
        raw = self._pread_exact(self.data_base + s0 + r0 * row_b, (r1 - r0) * row_b)
        return torch.frombuffer(raw, dtype=dt).reshape(r1 - r0, shape[1]).clone()

    def close(self) -> None:
        if getattr(self, "fd", -1) >= 0:
            os.close(self.fd)
            self.fd = -1

    def __enter__(self) -> "SafeTensorsPreReader":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()


def load_row_subsets_safetensors(sf: SafeTensorsPreReader, key: str, ids: Sequence[int], chunk_rows: int = 32768) -> dict[int, Any]:
    rows_tot = int(sf.meta[key]["shape"][0])
    wanted = sorted(set(int(x) for x in ids))
    out: dict[int, Any] = {}
    idx = 0
    for r0 in range(0, rows_tot, chunk_rows):
        r1 = min(rows_tot, r0 + chunk_rows)
        sub: list[int] = []
        while idx < len(wanted) and wanted[idx] < r1:
            _require(wanted[idx] >= r0, f"Token id out of bounds: {wanted[idx]}", GateFailureError)
            sub.append(wanted[idx])
            idx += 1
        if not sub:
            continue
        blk = sf.get_slice_rows(key, r0, r1)
        for tid in sub:
            out[tid] = blk[tid - r0].clone()
        del blk
    return out


def rms_norm_exact(x: Any, weight: Any | None, eps: float = GEMMA4_RMS_NORM_EPS) -> Any:
    import torch

    xf = x.float()
    inv = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + eps)
    out = xf * inv
    if weight is not None:
        return (out * weight.float()).to(x.dtype)
    return out.to(x.dtype)


def apply_rope_gemma4(x: Any, cos: Any, sin: Any) -> Any:
    import torch

    half = x.shape[-1] // 2
    x1 = x[..., :half]
    x2 = x[..., half:]
    rot = torch.cat((-x2, x1), dim=-1)
    out = (x.float() * cos.unsqueeze(2).float()) + (rot.float() * sin.unsqueeze(2).float())
    return out.to(x.dtype)


def gelu_tanh_exact(x: Any) -> Any:
    import torch.nn.functional as f_nn

    return f_nn.gelu(x, approximate="tanh")


def eval_e4b_layer_torch(
    h_in: Any,
    ple_l: Any,
    weights: dict[str, Any],
    cos: Any,
    sin: Any,
    is_kv_shared: bool,
    shared_kv: tuple[Any, Any] | None,
    sliding_window: int | None,
    hess_ctx: dict[str, Any] | None = None,
) -> tuple[Any, tuple[Any, Any]]:
    import torch
    import torch.nn.functional as f_nn

    b_sz, t_len, d_model = h_in.shape
    head_dim = weights["q_norm"].shape[0]
    n_heads = GEMMA4_NUM_ATTN_HEADS
    n_kv = GEMMA4_NUM_KV_HEADS
    g_rep = n_heads // n_kv
    q_dim = n_heads * head_dim

    def _acc_hess(buf_key: str, act_t: Any, dim_k: int) -> None:
        if hess_ctx is None:
            return
        m_flat = hess_ctx["mask_flat"]
        n_cb = hess_ctx["n_cb"]
        sub = act_t[:n_cb].reshape(-1, dim_k)[m_flat].float()
        xr = rotate_last_dim(sub, hess_ctx["rot"])
        hess_ctx["bufs"][buf_key].addmm_(xr.t(), xr)

    res = h_in
    hn = rms_norm_exact(h_in, weights["in_nw"])
    _acc_hess("attn_in", hn, d_model)
    q = f_nn.linear(hn, weights["q_proj"]).view(b_sz, t_len, n_heads, head_dim)
    q = apply_rope_gemma4(rms_norm_exact(q, weights["q_norm"]), cos, sin).transpose(1, 2)

    if is_kv_shared:
        _require(shared_kv is not None, "Shared KV layer missing stored KV tuple", GateFailureError)
        k_st, v_st = shared_kv
    else:
        k = f_nn.linear(hn, weights["k_proj"]).view(b_sz, t_len, n_kv, head_dim)
        v = f_nn.linear(hn, weights["v_proj"]).view(b_sz, t_len, n_kv, head_dim)
        k_st = apply_rope_gemma4(rms_norm_exact(k, weights["k_norm"]), cos, sin).transpose(1, 2)
        v_st = rms_norm_exact(v, None).transpose(1, 2)

    k_exp = k_st.repeat_interleave(g_rep, dim=1)
    v_exp = v_st.repeat_interleave(g_rep, dim=1)
    scores = torch.matmul(q.float(), k_exp.float().transpose(-2, -1))
    pos = torch.arange(t_len, device=h_in.device)
    causal = pos.unsqueeze(1) < pos.unsqueeze(0)
    if sliding_window is not None:
        causal = causal | ((pos.unsqueeze(1) - pos.unsqueeze(0)) >= sliding_window)
    scores = scores.masked_fill(causal.unsqueeze(0).unsqueeze(0), -1e9)
    probs = torch.softmax(scores, dim=-1).to(v_exp.dtype)
    attn_out = torch.matmul(probs, v_exp).transpose(1, 2).reshape(b_sz, t_len, q_dim)
    _acc_hess("o_in", attn_out, q_dim)
    attn_proj = f_nn.linear(attn_out, weights["o_proj"])
    h_mid = res + rms_norm_exact(attn_proj, weights["pa_nw"])

    res2 = h_mid
    hm = rms_norm_exact(h_mid, weights["pf_nw"])
    _acc_hess("mlp_in", hm, d_model)
    mlp_act = gelu_tanh_exact(f_nn.linear(hm, weights["gate_proj"])) * f_nn.linear(hm, weights["up_proj"])
    _acc_hess("down_in", mlp_act, GEMMA4_INTERM_SIZE)
    mlp_out = f_nn.linear(mlp_act, weights["down_proj"])
    h_post_mlp = res2 + rms_norm_exact(mlp_out, weights["pff_nw"])

    res3 = h_post_mlp
    _acc_hess("ple_gate_in", h_post_mlp, d_model)
    ple_act = gelu_tanh_exact(f_nn.linear(h_post_mlp, weights["ple_gate"])) * ple_l
    _acc_hess("ple_proj_in", ple_act, GEMMA4_PLE_DIM)
    ple_proj = f_nn.linear(ple_act, weights["ple_proj"])
    h_out = (res3 + rms_norm_exact(ple_proj, weights["ppl_nw"])) * float(weights["layer_scalar"])
    return h_out, (k_st, v_st)


def build_e4b_rope_tensors(config_dir: Path) -> tuple[Any, Any, Any]:
    from transformers import AutoConfig
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextRotaryEmbedding

    cfg = AutoConfig.from_pretrained(str(config_dir), local_files_only=True)
    text_cfg = cfg.text_config
    rope = Gemma4TextRotaryEmbedding(text_cfg)
    inv_slide = rope.sliding_attention_inv_freq.detach().cpu().float()
    inv_full = rope.full_attention_inv_freq.detach().cpu().float()
    return text_cfg, inv_slide, inv_full


def load_single_layer_weights_sf(sf: SafeTensorsPreReader, layer_idx: int) -> dict[str, Any]:
    is_shared = layer_idx >= GEMMA4_FIRST_SHARED_LAYER
    p = f"model.language_model.layers.{layer_idx}"
    out: dict[str, Any] = {
        "in_nw": sf.get_tensor(f"{p}.input_layernorm.weight"),
        "q_norm": sf.get_tensor(f"{p}.self_attn.q_norm.weight"),
        "pa_nw": sf.get_tensor(f"{p}.post_attention_layernorm.weight"),
        "pf_nw": sf.get_tensor(f"{p}.pre_feedforward_layernorm.weight"),
        "pff_nw": sf.get_tensor(f"{p}.post_feedforward_layernorm.weight"),
        "ppl_nw": sf.get_tensor(f"{p}.post_per_layer_input_norm.weight"),
        "layer_scalar": float(sf.get_tensor(f"{p}.layer_scalar").item()),
        "q_proj": sf.get_tensor(f"{p}.self_attn.q_proj.weight"),
        "o_proj": sf.get_tensor(f"{p}.self_attn.o_proj.weight"),
        "gate_proj": sf.get_tensor(f"{p}.mlp.gate_proj.weight"),
        "up_proj": sf.get_tensor(f"{p}.mlp.up_proj.weight"),
        "down_proj": sf.get_tensor(f"{p}.mlp.down_proj.weight"),
        "ple_gate": sf.get_tensor(f"{p}.per_layer_input_gate.weight"),
        "ple_proj": sf.get_tensor(f"{p}.per_layer_projection.weight"),
    }
    if not is_shared:
        out["k_norm"] = sf.get_tensor(f"{p}.self_attn.k_norm.weight")
        out["k_proj"] = sf.get_tensor(f"{p}.self_attn.k_proj.weight")
        out["v_proj"] = sf.get_tensor(f"{p}.self_attn.v_proj.weight")
    return out


def verify_bos_sequences(seqs: Sequence[Sequence[int]], label: str) -> None:
    _require(len(seqs) > 0, f"Empty sequences in {label}", BosContractError)
    for idx, seq in enumerate(seqs):
        _require(len(seq) >= 2 and int(seq[0]) == GEMMA4_BOS_TOKEN_ID, f"{label}[{idx}] missing BOS={GEMMA4_BOS_TOKEN_ID}", BosContractError)


def encode_with_explicit_bos(tok: Any, text: str) -> list[int]:
    ids = tok.encode(text, add_special_tokens=False)
    if not ids or int(ids[0]) != GEMMA4_BOS_TOKEN_ID:
        ids = [GEMMA4_BOS_TOKEN_ID, *[int(x) for x in ids]]
    else:
        ids = [int(x) for x in ids]
    _require(ids[0] == GEMMA4_BOS_TOKEN_ID, "BOS prepend failed", BosContractError)
    return ids


def build_disjoint_wt2_splits(tok: Any) -> dict[str, Any]:
    import pyarrow.parquet as pq

    val_p = hf_dataset_parquet_path("datasets--Salesforce--wikitext", "validation-*.parquet", WT2_VAL_SHA256)
    test_p = hf_dataset_parquet_path("datasets--Salesforce--wikitext", "test-*.parquet", WT2_TEST_SHA256)
    out: dict[str, list[list[int]]] = {}
    for split_k, parquet_path in (("cal_seqs", val_p), ("eval_seqs", test_p)):
        tbl = pq.read_table(parquet_path)
        texts = [str(x) for x in tbl.column("text").to_pylist() if str(x).strip()]
        toks = tok.encode("\n\n".join(texts), add_special_tokens=False)
        body_len = WT2_SEQ_LEN - 1
        need = WT2_NUM_SEQS * body_len
        _require(len(toks) >= need, f"{parquet_path.name} tokens {len(toks)} < {need}", GateFailureError)
        seqs = [[GEMMA4_BOS_TOKEN_ID] + [int(x) for x in toks[i * body_len : (i + 1) * body_len]] for i in range(WT2_NUM_SEQS)]
        verify_bos_sequences(seqs, f"wt2_{split_k}")
        out[split_k] = seqs
    return {
        "cal_seqs": out["cal_seqs"],
        "eval_seqs": out["eval_seqs"],
        "cal_lens": [WT2_SEQ_LEN] * WT2_NUM_SEQS,
        "eval_lens": [WT2_SEQ_LEN] * WT2_NUM_SEQS,
    }


def build_disjoint_gsm8k_splits(tok: Any) -> dict[str, Any]:
    import pyarrow.parquet as pq

    tr_p = hf_dataset_parquet_path("datasets--openai--gsm8k", "train-*.parquet", GSM8K_TRAIN_SHA256)
    te_p = hf_dataset_parquet_path("datasets--openai--gsm8k", "test-*.parquet", GSM8K_TEST_SHA256)
    out: dict[str, tuple[list[list[int]], list[int]]] = {}
    for split_k, parquet_path in (("cal", tr_p), ("eval", te_p)):
        tbl = pq.read_table(parquet_path)
        qs = tbl.column("question").to_pylist()
        ans = tbl.column("answer").to_pylist()
        seqs: list[list[int]] = []
        lens: list[int] = []
        for idx in range(GSM8K_NUM_SEQS):
            txt = f"Question: {qs[idx]}\nAnswer: {ans[idx]}"
            ids = encode_with_explicit_bos(tok, txt)[:GSM8K_SEQ_LEN]
            vlen = len(ids)
            if vlen < GSM8K_SEQ_LEN:
                ids = ids + [GEMMA4_PAD_TOKEN_ID] * (GSM8K_SEQ_LEN - vlen)
            seqs.append(ids)
            lens.append(vlen)
        verify_bos_sequences(seqs, f"gsm8k_{split_k}")
        out[split_k] = (seqs, lens)
    return {
        "cal_seqs": out["cal"][0],
        "cal_lens": out["cal"][1],
        "eval_seqs": out["eval"][0],
        "eval_lens": out["eval"][1],
    }


def build_held_out_eval_prompts(wt2_eval: Sequence[Sequence[int]], gsm_eval: Sequence[Sequence[int]]) -> list[dict[str, Any]]:
    lengths = (5, 8, 16, 32)
    prompts: list[dict[str, Any]] = []
    for li, t_len in enumerate(lengths):
        for j in range(3):
            idx = li * 3 + j
            prompts.append({"id": f"wt2_e{idx}_t{t_len}", "source": "wt2_eval", "ids": [int(x) for x in wt2_eval[idx][:t_len]]})
            prompts.append({"id": f"gsm_e{idx}_t{t_len}", "source": "gsm8k_eval", "ids": [int(x) for x in gsm_eval[idx][:t_len]]})
    verify_bos_sequences([p["ids"] for p in prompts], "held_out_eval_prompts")
    return prompts


# ---------------------------------------------------------------------------
# Track S200 L_ans vs L_MCF Benchmark
# ---------------------------------------------------------------------------


def _fmt_frac(val: Fraction) -> str:
    if val.denominator == 1:
        return str(val.numerator)
    if (100 % val.denominator) == 0:
        return f"{float(val):.2f}".rstrip("0").rstrip(".")
    return f"{val.numerator}/{val.denominator}"


def _dedup_options(gold: str, distractors: Sequence[str], rng: random.Random, *, prefix: str) -> list[str]:
    seen = {gold}
    clean_dist: list[str] = []
    for d in distractors:
        cand = str(d)
        k = 1
        while cand in seen:
            cand = f"{d} ({prefix}-{k})"
            k += 1
        seen.add(cand)
        clean_dist.append(cand)
    all_opts = [gold, *clean_dist[:3]]
    rng.shuffle(all_opts)
    _require(len(all_opts) == 4 and len(set(all_opts)) == 4 and gold in all_opts, "Option dedup failed", GateFailureError)
    return all_opts


def _build_arithmetic_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind, rep = idx % 6, idx // 6
        if kind == 0:
            p0, d1, d2, tax = ((100, 10, 20, 5), (120, 15, 20, 8), (200, 25, 10, 10), (240, 20, 25, 5))[rep % 4]
            gv = Fraction(p0 * (100 - d1) * (100 - d2) * (100 + tax), 1000000)
            dist = [
                f"${_fmt_frac(Fraction(p0 * (100 - d1 - d2) * (100 + tax), 10000))}",
                f"${_fmt_frac(Fraction(p0 * (100 - d1) * (100 - d2), 10000))}",
                f"${_fmt_frac(Fraction(p0 * (100 - d1 - d2 + tax), 100))}",
            ]
            q = f"A jacket listed at ${p0} gets a {d1}% store discount, then an extra {d2}% coupon on the reduced price, and finally a {tax}% sales tax on that discounted price. What is the final price in dollars?"
            gold_s = f"${_fmt_frac(gv)}"
        elif kind == 1:
            v1, v2, lead = ((40, 60, 2), (45, 75, 2), (50, 70, 3), (60, 80, 1))[rep % 4]
            tc = Fraction(v1 * lead, v2 - v1)
            dc = v2 * tc
            dist = [f"{_fmt_frac(Fraction(v1 * lead, v2 + v1) * v2)} kilometers", f"{_fmt_frac(v1 * tc)} kilometers", f"{_fmt_frac(dc + v1)} kilometers"]
            q = f"Train A leaves a station at {v1} km/h. After {lead} hours, Train B leaves the same station on a parallel track at {v2} km/h in the same direction. How many kilometers from the station does Train B catch up to Train A?"
            gold_s = f"{_fmt_frac(dc)} kilometers"
        elif kind == 2:
            ah, bh, solo = ((6, 12, 2), (8, 24, 2), (10, 15, 4), (12, 20, 3))[rep % 4]
            rem = Fraction(1) - Fraction(solo, ah)
            rate = Fraction(1, ah) + Fraction(1, bh)
            tt = Fraction(solo) + rem / rate
            dist = [f"{_fmt_frac(Fraction(1) / rate)} hours", f"{_fmt_frac(Fraction(solo) + rem * bh)} hours", f"{_fmt_frac(tt + 1)} hours"]
            q = f"Machine A can finish a batch in {ah} hours alone, and Machine B can finish it in {bh} hours alone. Machine A runs alone for {solo} hours, and then both machines run together until the batch is done. How many total hours does the entire job take?"
            gold_s = f"{_fmt_frac(tt)} hours"
        elif kind == 3:
            m1, c1, m2, c2 = ((20, 10, 30, 40), (30, 15, 10, 55), (40, 20, 20, 50), (50, 10, 30, 50))[rep % 4]
            pct = Fraction(m1 * c1 + m2 * c2, m1 + m2)
            dist = [f"{_fmt_frac(Fraction(c1 + c2, 2))} percent", f"{_fmt_frac(Fraction(m1 * c2 + m2 * c1, m1 + m2))} percent", f"{_fmt_frac(pct + 5)} percent"]
            q = f"A chemist mixes {m1} liters of a {c1}% salt solution with {m2} liters of a {c2}% salt solution. What is the salt concentration percentage of the resulting mixture?"
            gold_s = f"{_fmt_frac(pct)} percent"
        elif kind == 4:
            nt, cars = ((24, 9), (30, 11), (36, 15), (48, 19))[rep % 4]
            bikes = nt - cars
            wheels = 4 * cars + 2 * bikes
            dist = [f"{bikes} cars", f"{cars + 2} cars", f"{max(1, cars - 2)} cars"]
            q = f"A parking lot holds {nt} vehicles, consisting only of 4-wheel cars and 2-wheel motorcycles. Together they have {wheels} wheels. How many cars are in the parking lot?"
            gold_s = f"{cars} cars"
        else:
            x0, d1d, ex, d3d = ((120, 4, 12, 2), (160, 4, 20, 2), (200, 5, 16, 3), (240, 4, 24, 3))[rep % 4]
            s1, s3 = Fraction(1, d1d), Fraction(1, d3d)
            r2 = Fraction(x0) * (1 - s1) - ex
            gv = r2 * (1 - s3)
            dist = [f"{_fmt_frac(Fraction(x0) * (1 - s1 - s3) - ex)} loaves", f"{_fmt_frac(r2 * s3)} loaves", f"{_fmt_frac(gv + ex)} loaves"]
            q = f"A bakery starts with {x0} loaves. It sells {_fmt_frac(s1)} of them in the morning, donates {ex} loaves at noon, and then sells {_fmt_frac(s3)} of the remaining loaves in the afternoon. How many loaves remain?"
            gold_s = f"{_fmt_frac(gv)} loaves"
        items.append({"family": "arithmetic_gsm", "question": q, "gold": gold_s, "options": _dedup_options(gold_s, dist, rng, prefix="val")})
    return items


def _build_symbolic_logic_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind, rep = idx % 6, idx // 6
        if kind == 0:
            pn, qn = (
                ("the relay is closed", "the lamp illuminates"),
                ("the matrix is invertible", "its determinant is nonzero"),
                ("the integer n is divisible by 6", "n is even"),
                ("the checksum passes", "the packet header is valid"),
            )[rep % 4]
            q = f"Suppose it is guaranteed that if {pn}, then {qn}. Which statement is logically equivalent to this implication for all cases?"
            gold_s = f"If not ({qn}), then not ({pn})"
            dist = [f"If {qn}, then {pn}", f"If not ({pn}), then not ({qn})", f"Both {pn} and not ({qn}) hold"]
        elif kind == 1:
            an, bn = (
                ("node X is active", "node Y is synced"),
                ("flag A is set", "flag B is cleared"),
                ("the lock is open", "the alarm is muted"),
                ("cache line 0 hits", "cache line 1 is clean"),
            )[rep % 4]
            q = f"What is the exact logical negation of the compound claim: '{an}, and {bn}'?"
            gold_s = f"Either not ({an}) or not ({bn})"
            dist = [f"Both not ({an}) and not ({bn})", f"If not ({an}), then {bn}", f"Neither not ({an}) nor not ({bn})"]
        elif kind == 2:
            n0, n1, n2 = (("Alice", "Bob", "Carol"), ("Dina", "Eli", "Fay"), ("Omar", "Nia", "Zev"), ("Maya", "Ken", "Leo"))[rep % 4]
            q = f"On an island of knights (always truthful) and knaves (always lying), {n0}, {n1}, and {n2} make statements. {n0} says: 'Both {n1} and {n2} are knaves.' {n1} says: 'At least one of {n0} or {n2} is a knight.' {n2} says: '{n0} is a knave.' Which assignment is uniquely consistent?"
            gold_s = f"{n0} is a knave, {n1} is a knight, and {n2} is a knight"
            dist = [f"{n0} is a knight, {n1} is a knight, and {n2} is a knight", f"{n0} is a knave, {n1} is a knave, and {n2} is a knave", f"{n0} is a knight, {n1} is a knave, and {n2} is a knight"]
        elif kind == 3:
            tot, a_s, b_s, bo, ta, tb = ((40, 22, 19, 7, "Python", "Rust"), (50, 28, 24, 9, "calculus", "algebra"), (60, 34, 29, 11, "audio", "vision"), (72, 41, 33, 14, "optics", "acoustics"))[rep % 4]
            nei = tot - (a_s + b_s - bo)
            q = f"In a cohort of {tot} students, {a_s} study {ta}, {b_s} study {tb}, and {bo} study both {ta} and {tb}. How many students study neither?"
            gold_s = f"{nei} students"
            dist = [f"{max(0, tot - a_s - b_s + 2 * bo)} students", f"{max(1, abs(tot - a_s - b_s))} students", f"{a_s + b_s - bo} students"]
        elif kind == 4:
            s1, s2, s3 = (("packet is routed", "cache updates", "counter increments"), ("sensor triggers", "valve opens", "pressure drops"), ("proof compiles", "axiom check passes", "badge turns green"), ("clock locks", "bus synchronizes", "frame commits"))[rep % 4]
            q = f"Given three verified facts: (1) If {s1}, then {s2}; (2) If {s2}, then {s3}; and (3) It is false that {s3}. What must hold?"
            gold_s = f"Neither {s1} nor {s2} holds"
            dist = [f"Both {s1} and {s2} hold", f"{s1} does not hold, while {s2} holds", f"{s1} holds, while {s2} does not hold"]
        else:
            nv = (3, 4, 5, 6)[rep % 4]
            co = 1 << (nv - 1)
            q = f"How many {nv}-bit binary strings contain an odd number of 1 bits?"
            gold_s = f"{co} binary strings"
            dist = [f"{(1 << nv) - 1} binary strings", f"{nv * 2} binary strings", f"{max(1, co - 2)} binary strings"]
        items.append({"family": "symbolic_logic", "question": q, "gold": gold_s, "options": _dedup_options(gold_s, dist, rng, prefix="opt")})
    return items


def _build_physics_math_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind, rep = idx % 6, idx // 6
        if kind == 0:
            th, tc = ((400, 200), (500, 250), (600, 300), (800, 200))[rep % 4]
            eta = (Fraction(1) - Fraction(tc, th)) * 100
            q = f"An ideal Carnot heat engine operates between a hot reservoir at {th} K and a cold reservoir at {tc} K. What is its maximum thermodynamic efficiency?"
            gold_s = f"{_fmt_frac(eta)} percent"
            dist = [f"{_fmt_frac(Fraction(tc, th) * 100)} percent", f"{_fmt_frac((Fraction(th, tc) - 1) * 100)} percent", f"{_fmt_frac(eta / 2)} percent"]
        elif kind == 1:
            ks, p0 = ((2, 5), (2, 12), (3, 4), (3, 10))[rep % 4]
            q = f"An ideal blackbody radiator emits {p0} W of thermal power at absolute temperature T. If its temperature is raised to {ks}*T at constant surface area, what power does it emit?"
            gold_s = f"{p0 * (ks ** 4)} watts"
            dist = [f"{p0 * (ks ** 2)} watts", f"{p0 * ks} watts", f"{p0 * (ks ** 3)} watts"]
        elif kind == 2:
            ar, t0 = ((4, 1), (4, 3), (9, 1), (9, 2))[rep % 4]
            sa = 2 if ar == 4 else 3
            q = f"Planet X orbits a star with orbital period {t0} year(s) at semi-major axis R. Planet Y orbits the same star at semi-major axis {ar}*R. What is Planet Y's orbital period?"
            gold_s = f"{t0 * (sa ** 3)} years"
            dist = [f"{t0 * ar} years", f"{t0 * (ar ** 2)} years", f"{t0 * sa} years"]
        elif kind == 3:
            u, v = (((1, 2, -1), (2, 1, 3)), ((2, -1, 3), (1, 3, -2)), ((-1, 2, 2), (3, 1, -1)), ((3, 1, -2), (-1, 2, 1)))[rep % 4]
            dot = sum(ui * vi for ui, vi in zip(u, v))
            q = f"Let I be the 3x3 identity matrix, u = ({u[0]}, {u[1]}, {u[2]})^T, and v = ({v[0]}, {v[1]}, {v[2]})^T. What is det(I + u v^T)?"
            gold_s = f"determinant {1 + dot}"
            dist = [f"determinant {dot}", f"determinant {1 - dot}", f"determinant {3 + dot}"]
        elif kind == 4:
            pn, pd, tpn, fpn = ((1, 10, 9, 1), (1, 20, 8, 1), (1, 10, 8, 2), (2, 20, 9, 2))[rep % 4]
            prior, tpr, fpr = Fraction(pn, pd), Fraction(tpn, 10), Fraction(fpn, 10)
            num = tpr * prior
            post = num / (num + fpr * (1 - prior))
            q = f"A condition has prevalence {_fmt_frac(prior * 100)}% in a population. A test has true-positive rate {_fmt_frac(tpr * 100)}% and false-positive rate {_fmt_frac(fpr * 100)}%. If a randomly selected person tests positive, what is the exact posterior probability they have the condition?"
            gold_s = f"probability {_fmt_frac(post)}"
            dist = [f"probability {_fmt_frac(tpr)}", f"probability {_fmt_frac(prior)}", f"probability {_fmt_frac(Fraction(1) - post)}"]
        else:
            ba, ee, mm = ((2, 10, 7), (3, 12, 11), (5, 14, 13), (7, 17, 11))[rep % 4]
            rem = pow(ba, ee, mm)
            q = f"What is the exact remainder when {ba}^{ee} is divided by {mm}?"
            gold_s = f"remainder {rem}"
            dist = [f"remainder {(rem + d) % mm}" for d in (1, 2, 3)]
        items.append({"family": "physics_math_laws", "question": q, "gold": gold_s, "options": _dedup_options(gold_s, dist, rng, prefix="ans")})
    return items


def _build_decoy_stress_items(rng: random.Random, count: int) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for idx in range(count):
        kind, rep = idx % 4, idx // 4
        if kind == 0:
            r1, r2 = ((10, 15), (20, 30), (30, 60), (20, 60), (12, 24), (15, 30))[rep % 6]
            rp = Fraction(r1 * r2, r1 + r2)
            q = f"Two resistors of {r1} ohms and {r2} ohms are wired strictly in parallel (not in series). What is their exact equivalent resistance?"
            gold_s = f"{_fmt_frac(rp)} ohms"
            dist = [f"Strictly {r1 + r2} ohms because {r1} ohms and {r2} ohms add directly in the circuit", f"Half the sum, {_fmt_frac(Fraction(r1 + r2, 2))} ohms, averaging the {r1} ohm and {r2} ohm branches", f"Exactly {r1 + r2 + 5} ohms including parallel junction impedance"]
        elif kind == 1:
            nv = (3, 5, 7, 9, 11, 13)[rep % 6]
            q = f"Let f(x) = x^2 - 1. Which statement is guaranteed FALSE when evaluating f({nv})?"
            gold_s = f"f({nv}) equals {nv * nv + 1}"
            dist = [f"f({nv}) equals {nv * nv - 1}", f"f({nv}) equals ({nv} - 1)*({nv} + 1)", f"f({nv}) is an even integer divisible by 4"]
        elif kind == 2:
            sm, ts = ((10, 40), (15, 60), (20, 80), (25, 120), (10, 120), (25, 40))[rep % 6]
            dm = sm * ts
            dk = Fraction(dm, 1000)
            q = f"A drone flies at a constant {sm} meters per second for {ts} seconds. How many kilometers does it travel?"
            gold_s = f"{_fmt_frac(dk)} km"
            dist = [f"{dm} km (direct product {sm} * {ts} without unit conversion)", f"{_fmt_frac(dk * 10)} km after scaling meters by 100", f"{_fmt_frac(dk / 10)} km after dividing by 10000"]
        else:
            nr, nb = ((3, 5), (4, 6), (5, 7), (3, 7), (4, 5), (5, 6))[rep % 6]
            tot = nr + nb
            pb = Fraction(nr * (nr - 1), tot * (tot - 1))
            q = f"An urn holds {nr} red and {nb} blue balls. Two balls are drawn sequentially WITHOUT replacement. What is the exact probability that both drawn balls are red?"
            gold_s = f"exact chance {_fmt_frac(pb)}"
            dist = [f"exact chance {_fmt_frac(Fraction(nr * nr, tot * tot))} assuming independent replacement on both draws", f"exact chance {_fmt_frac(Fraction(nr, tot))} matching the single-ball red fraction", f"exact chance {_fmt_frac(Fraction(1) - pb)} from complementary counting"]
        items.append({"family": "decoy_format_stress", "question": q, "gold": gold_s, "options": _dedup_options(gold_s, dist, rng, prefix="decoy")})
    return items


def build_s200_l_ans_eval_suite(bm_cfg: dict[str, Any], tok: Any) -> dict[str, Any]:
    rng_gen = random.Random(int(bm_cfg["benchmark_seed"]))
    rng_split = random.Random(int(bm_cfg["split_seed"]))
    per_fam = int(bm_cfg["total_items"]) // 4
    cal_fam = int(bm_cfg["cal_items"]) // 4
    builders = (
        _build_arithmetic_items(rng_gen, per_fam),
        _build_symbolic_logic_items(rng_gen, per_fam),
        _build_physics_math_items(rng_gen, per_fam),
        _build_decoy_stress_items(rng_gen, per_fam),
    )
    eval_items: list[dict[str, Any]] = []
    uid = 0
    for fam_items in builders:
        order = list(range(len(fam_items)))
        rng_split.shuffle(order)
        cal_set = set(order[:cal_fam])
        for li, raw_it in enumerate(fam_items):
            if li not in cal_set:
                g_idx = raw_it["options"].index(raw_it["gold"])
                eval_items.append(
                    {
                        "item_id": uid,
                        "family": raw_it["family"],
                        "question": raw_it["question"],
                        "options": list(raw_it["options"]),
                        "gold_idx": g_idx,
                        "gold_answer": raw_it["gold"],
                    }
                )
            uid += 1
    _require(len(eval_items) == int(bm_cfg["eval_items"]), "S200 eval count mismatch", GateFailureError)

    letter_ids = [int(tok.encode(f" {ch}", add_special_tokens=False)[-1]) for ch in OPTION_LETTERS]
    prompt_seqs: list[list[int]] = []
    prompt_lens: list[int] = []
    full_seqs: list[list[int]] = []
    full_lens: list[int] = []
    meta: list[dict[str, Any]] = []

    for it in eval_items:
        opts = it["options"]
        g_idx = int(it["gold_idx"])
        shift = (int(it["item_id"]) % 3) + 1
        perm_opts = [opts[(k - shift) % 4] for k in range(4)]
        perm_g = (g_idx + shift) % 4
        for cond, c_opts, cg in (("canon", opts, g_idx), ("perm_rot", perm_opts, perm_g)):
            p_txt = f"Question: {it['question']}\nA. {c_opts[0]}\nB. {c_opts[1]}\nC. {c_opts[2]}\nD. {c_opts[3]}\nAnswer:"
            p_ids = encode_with_explicit_bos(tok, p_txt)
            p_idx = len(prompt_seqs)
            prompt_seqs.append(p_ids)
            prompt_lens.append(len(p_ids))
            opt_indices: list[int] = []
            opt_ans_lens: list[int] = []
            opt_iter = [(cg, c_opts[cg])] if cond == "perm_rot" else list(enumerate(c_opts))
            for oi, o_txt in opt_iter:
                f_ids = encode_with_explicit_bos(tok, f"{p_txt} {OPTION_LETTERS[oi]}. {o_txt}")
                _require(len(f_ids) > len(p_ids), "Answer suffix empty", GateFailureError)
                opt_indices.append(len(full_seqs))
                opt_ans_lens.append(len(f_ids) - len(p_ids))
                full_seqs.append(f_ids)
                full_lens.append(len(f_ids))
            meta.append(
                {
                    "item_id": int(it["item_id"]),
                    "condition": cond,
                    "gold_idx": cg,
                    "p_idx": p_idx,
                    "p_len": len(p_ids),
                    "opt_indices": opt_indices,
                    "opt_ans_lens": opt_ans_lens,
                }
            )

    # Adjust opt_indices to index into combined (prompt_seqs + full_seqs)
    n_p = len(prompt_seqs)
    for rec in meta:
        rec["opt_indices"] = [n_p + int(x) for x in rec["opt_indices"]]

    max_len = max(max(prompt_lens), max(full_lens))
    all_seqs = [s + [GEMMA4_PAD_TOKEN_ID] * (max_len - len(s)) for s in (prompt_seqs + full_seqs)]
    return {
        "n_prompts": n_p,
        "all_seqs": all_seqs,
        "all_lens": prompt_lens + full_lens,
        "max_len": max_len,
        "letter_ids": letter_ids,
        "meta": meta,
    }


def _ranks(vals: Sequence[float]) -> list[float]:
    n = len(vals)
    order = sorted(range(n), key=lambda i: float(vals[i]))
    out = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and float(vals[order[j + 1]]) == float(vals[order[i]]):
            j += 1
        avg_r = 0.5 * float(i + j) + 1.0
        for k in range(i, j + 1):
            out[order[k]] = avg_r
        i = j + 1
    return out


def spearman_corr(x: Sequence[float], y: Sequence[float]) -> float:
    _require(len(x) == len(y) and len(x) >= 3, "Bad lengths for spearman", GateFailureError)
    rx = _ranks(x)
    ry = _ranks(y)
    mx = sum(rx) / float(len(rx))
    my = sum(ry) / float(len(ry))
    num = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    dx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    dy = math.sqrt(sum((b - my) ** 2 for b in ry))
    return num / max(dx * dy, 1e-12)


def summarize_s200_l_ans_arm(
    rows: Sequence[dict[str, Any]],
    ref_rows: Sequence[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    canon = [r for r in rows if r["condition"] == "canon"]
    perm = [r for r in rows if r["condition"] == "perm_rot"]
    _require(len(canon) == len(perm) == 64, "S200 eval condition count != 64", GateFailureError)

    def _sd(vals: Sequence[float]) -> float:
        m = sum(vals) / float(len(vals))
        return max(math.sqrt(sum((v - m) ** 2 for v in vals) / float(len(vals))), 1e-9)

    sd_ans = _sd([float(r["L_ans"]) for r in canon])
    sd_mcf = _sd([float(r["L_MCF"]) for r in canon])
    pvar_ans = sum(0.5 * ((float(p["L_ans"]) - float(c["L_ans"])) ** 2) for c, p in zip(canon, perm)) / float(len(canon)) / (sd_ans ** 2)
    pvar_mcf = sum(0.5 * ((float(p["L_MCF"]) - float(c["L_MCF"])) ** 2) for c, p in zip(canon, perm)) / float(len(canon)) / (sd_mcf ** 2)
    out: dict[str, Any] = {
        "n_eval": len(canon),
        "L_ans_mean": sum(float(r["L_ans"]) for r in canon) / float(len(canon)),
        "L_MCF_mean": sum(float(r["L_MCF"]) for r in canon) / float(len(canon)),
        "acc_01_mcf": sum(float(r["acc_01"]) for r in canon) / float(len(canon)),
        "ans_acc_01": sum(float(r["ans_acc_01"]) for r in canon) / float(len(canon)),
        "perm_var_z_L_ans": pvar_ans,
        "perm_var_z_L_MCF": pvar_mcf,
    }
    if ref_rows is not None:
        ref_canon = [r for r in ref_rows if r["condition"] == "canon"]
        out["spearman_L_ans_vs_bf16"] = spearman_corr([float(r["L_ans"]) for r in canon], [float(r["L_ans"]) for r in ref_canon])
        out["spearman_L_MCF_vs_bf16"] = spearman_corr([float(r["L_MCF"]) for r in canon], [float(r["L_MCF"]) for r in ref_canon])
    return out


# ---------------------------------------------------------------------------
# .slgb v3 Read-Only Loader & .slgb v4 Streaming Writer/Verifier
# ---------------------------------------------------------------------------


def compute_slgb_v3_header_crc32(hdr_bytes: bytes) -> int:
    buf = bytearray(hdr_bytes)
    struct.pack_into("<I", buf, 44, 0)
    return zlib.crc32(bytes(buf)) & 0xFFFFFFFF


def _dequant_slgb_v3_rows(
    f: Any,
    u4_base: int,
    sc_base: int,
    desc: tuple[int, ...],
    row_indices: Sequence[int] | None,
    rot_mat: Any,
    dev: Any,
) -> Any:
    import numpy as np
    import torch

    rows, cols = int(desc[2]), int(desc[3])
    u4_off, sc_off = int(desc[4]), int(desc[5])
    grps_per_row = cols // 32
    if row_indices is None:
        n_u4 = rows * (cols // 32)
        n_sc = rows * grps_per_row
        f.seek(u4_base + u4_off * 16)
        u4_np = np.frombuffer(f.read(n_u4 * 16), dtype=np.uint32).reshape(rows, grps_per_row, 4).copy()
        f.seek(sc_base + sc_off * 2)
        sc_np = np.frombuffer(f.read(n_sc * 2), dtype=np.float16).reshape(rows, grps_per_row, 1).copy()
    else:
        u4_np = np.empty((len(row_indices), grps_per_row, 4), dtype=np.uint32)
        sc_np = np.empty((len(row_indices), grps_per_row, 1), dtype=np.float16)
        for oi, r_idx in enumerate(row_indices):
            f.seek(u4_base + (u4_off + int(r_idx) * grps_per_row) * 16)
            u4_np[oi] = np.frombuffer(f.read(grps_per_row * 16), dtype=np.uint32).reshape(grps_per_row, 4)
            f.seek(sc_base + (sc_off + int(r_idx) * grps_per_row) * 2)
            sc_np[oi] = np.frombuffer(f.read(grps_per_row * 2), dtype=np.float16).reshape(grps_per_row, 1)

    u4_t = torch.from_numpy(u4_np).to(device=dev, dtype=torch.int64)
    sc_t = torch.from_numpy(sc_np).to(device=dev, dtype=torch.float32)
    shifts = torch.arange(0, 32, 4, device=dev, dtype=torch.int64)
    nib = ((u4_t.unsqueeze(-1) >> shifts) & 0xF).to(torch.int8)
    signed = torch.where(nib >= 8, nib - 16, nib).reshape(u4_t.shape[0], grps_per_row, 32)
    w_rot = (signed.to(torch.float32) * sc_t).reshape(u4_t.shape[0], cols)
    return unrotate_last_dim(w_rot, rot_mat).to(torch.bfloat16)


class SlgbV4StreamWriter:
    """Out-of-core .slgb v4 writer with per-linear bits in {4, 8}, SECDED(72,64), and CRC32."""

    def __init__(self, out_path: Path, stage_dir: Path) -> None:
        self.out_path = out_path
        self.stage_dir = stage_dir
        self.stage_dir.mkdir(parents=True, exist_ok=True)
        self._w64_path = stage_dir / f".v4_w64_{os.getpid()}.bin"
        self._sc_path = stage_dir / f".v4_sc_{os.getpid()}.bin"
        self._ecc_path = stage_dir / f".v4_ecc_{os.getpid()}.bin"
        self._w64_fh = open(self._w64_path, "wb")
        self._sc_fh = open(self._sc_path, "wb")
        self._ecc_fh = open(self._ecc_path, "wb")
        self.linear_descs: list[tuple[int, int, int, int, int, int, int]] = []
        self.norm_chunks: list[Any] = []
        self.total_w64 = 0
        self.total_sc = 0
        self.total_norms = 0
        self.farkas_upgraded = 0

    def append_linear(self, layer_idx: int, role_id: int, rows: int, cols: int, bits: int, w64_np: Any, sc_u16: Any, ecc8_np: Any) -> int:
        idx = len(self.linear_descs)
        expected_w64 = (rows * cols) // (16 if bits == 4 else 8)
        expected_sc = rows * (cols // 32)
        _require(int(w64_np.size) == expected_w64, f"w64 size mismatch at linear {idx}", GateFailureError)
        _require(int(ecc8_np.size) == expected_w64, f"ecc8 size mismatch at linear {idx}", GateFailureError)
        _require(int(sc_u16.size) == expected_sc, f"sc size mismatch at linear {idx}", GateFailureError)
        self.linear_descs.append((int(layer_idx), int(role_id), int(rows), int(cols), int(bits), self.total_w64, self.total_sc))
        self._w64_fh.write(w64_np.tobytes())
        self._sc_fh.write(sc_u16.tobytes())
        self._ecc_fh.write(ecc8_np.tobytes())
        self.total_w64 += expected_w64
        self.total_sc += expected_sc
        if bits == 8:
            self.farkas_upgraded += 1
        return idx

    def append_linear_from_files(
        self,
        layer_idx: int,
        role_id: int,
        rows: int,
        cols: int,
        bits: int,
        w64_path: Path,
        sc_path: Path,
        ecc_path: Path,
    ) -> int:
        idx = len(self.linear_descs)
        expected_w64 = (rows * cols) // (16 if bits == 4 else 8)
        expected_sc = rows * (cols // 32)
        _require(int(w64_path.stat().st_size) == expected_w64 * 8, "w64 file size mismatch", GateFailureError)
        _require(int(sc_path.stat().st_size) == expected_sc * 2, "sc file size mismatch", GateFailureError)
        _require(int(ecc_path.stat().st_size) == expected_w64, "ecc file size mismatch", GateFailureError)
        self.linear_descs.append((int(layer_idx), int(role_id), int(rows), int(cols), int(bits), self.total_w64, self.total_sc))
        for src, dst in ((w64_path, self._w64_fh), (sc_path, self._sc_fh), (ecc_path, self._ecc_fh)):
            with open(src, "rb") as fh:
                shutil.copyfileobj(fh, dst, length=4 << 20)
        self.total_w64 += expected_w64
        self.total_sc += expected_sc
        if bits == 8:
            self.farkas_upgraded += 1
        return idx

    def append_norm_f32(self, t_cpu: Any) -> int:
        import numpy as np

        arr = t_cpu.detach().cpu().float().contiguous().numpy().astype(np.float32).reshape(-1)
        off = self.total_norms
        self.norm_chunks.append(arr)
        self.total_norms += int(arr.size)
        return off

    def finalize(
        self,
        *,
        inv_slide: Any,
        inv_full: Any,
        rot_mode: int,
        emb_scale: float,
        ple_proj_scale: float,
        ple_in_scale: float,
        softcap: float,
    ) -> dict[str, Any]:
        import numpy as np

        self._w64_fh.close()
        self._sc_fh.close()
        self._ecc_fh.close()
        _require(len(self.linear_descs) == SLGB_V4_TOTAL_LINEARS, f"Expected {SLGB_V4_TOTAL_LINEARS} linears, got {len(self.linear_descs)}", GateFailureError)

        desc_bytes = b"".join(struct.pack(SLGB_V4_LINEAR_FMT, *d) for d in self.linear_descs)
        inv_s_bytes = inv_slide.detach().cpu().float().contiguous().numpy().astype(np.float32).tobytes()
        inv_f_bytes = inv_full.detach().cpu().float().contiguous().numpy().astype(np.float32).tobytes()
        norms_bytes = np.concatenate(self.norm_chunks, axis=0).astype(np.float32).tobytes()
        meta_bytes = desc_bytes + inv_s_bytes + inv_f_bytes + norms_bytes

        p_crc = zlib.crc32(meta_bytes) & 0xFFFFFFFF
        for p in (self._w64_path, self._sc_path, self._ecc_path):
            with open(p, "rb") as fh:
                while True:
                    chunk = fh.read(4 << 20)
                    if not chunk:
                        break
                    p_crc = zlib.crc32(chunk, p_crc) & 0xFFFFFFFF

        payload_bytes = len(meta_bytes) + self.total_w64 * 8 + self.total_sc * 2 + self.total_w64
        hdr_no_crc = struct.pack(
            SLGB_V4_HEADER_FMT,
            SLGB_V4_MAGIC, 4, GEMMA4_NUM_LAYERS, GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE, GEMMA4_PLE_DIM,
            GEMMA4_VOCAB_SIZE, len(self.linear_descs), int(rot_mode), 32, 0,
            self.total_w64, self.total_sc, self.total_norms, int(p_crc), int(self.farkas_upgraded),
            int(payload_bytes), float(emb_scale), float(ple_proj_scale), float(ple_in_scale), float(softcap), 0,
        )
        hdr_crc = zlib.crc32(hdr_no_crc) & 0xFFFFFFFF
        hdr_final = struct.pack(
            SLGB_V4_HEADER_FMT,
            SLGB_V4_MAGIC, 4, GEMMA4_NUM_LAYERS, GEMMA4_HIDDEN_SIZE, GEMMA4_INTERM_SIZE, GEMMA4_PLE_DIM,
            GEMMA4_VOCAB_SIZE, len(self.linear_descs), int(rot_mode), 32, int(hdr_crc),
            self.total_w64, self.total_sc, self.total_norms, int(p_crc), int(self.farkas_upgraded),
            int(payload_bytes), float(emb_scale), float(ple_proj_scale), float(ple_in_scale), float(softcap), 0,
        )

        self.out_path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.out_path.parent / f".{self.out_path.name}.tmp.{os.getpid()}"
        with open(tmp, "wb") as out_fh:
            out_fh.write(hdr_final)
            out_fh.write(meta_bytes)
            for p in (self._w64_path, self._sc_path, self._ecc_path):
                with open(p, "rb") as fh:
                    shutil.copyfileobj(fh, out_fh, length=4 << 20)
            out_fh.flush()
            os.fsync(out_fh.fileno())
        os.replace(tmp, self.out_path)
        for p in (self._w64_path, self._sc_path, self._ecc_path):
            if p.exists():
                p.unlink()
        return {
            "bytes": int(self.out_path.stat().st_size),
            "total_w64": int(self.total_w64),
            "total_sc": int(self.total_sc),
            "farkas_upgraded_linears": int(self.farkas_upgraded),
            "hdr_crc32": int(hdr_crc),
            "payload_crc32": int(p_crc),
        }

    def abort(self) -> None:
        for fh in (getattr(self, "_w64_fh", None), getattr(self, "_sc_fh", None), getattr(self, "_ecc_fh", None)):
            if fh is not None and not fh.closed:
                fh.close()
        for p in (self._w64_path, self._sc_path, self._ecc_path):
            if p.exists():
                p.unlink()


def _parse_slgb_v4_header(hdr_bytes: bytes) -> tuple[Any, ...]:
    hdr = struct.unpack(SLGB_V4_HEADER_FMT, hdr_bytes)
    _require(hdr[0] == SLGB_V4_MAGIC and hdr[1] == 4, "Invalid .slgb v4 magic/version", GateFailureError)
    buf = bytearray(hdr_bytes)
    struct.pack_into("<I", buf, 44, 0)
    _require((zlib.crc32(bytes(buf)) & 0xFFFFFFFF) == hdr[10], ".slgb v4 header CRC32 mismatch", GateFailureError)
    return hdr


def verify_slgb_v4(slgb_path: Path, dev: Any) -> dict[str, Any]:
    """Verify .slgb v4 header/payload CRC32, 100% SECDED(72,64) coverage, SEC heal & DED reject."""
    import numpy as np
    import torch

    fsize = int(slgb_path.stat().st_size)
    with open(slgb_path, "rb") as f:
        hdr_bytes = f.read(SLGB_V4_HEADER_SIZE)
        hdr = _parse_slgb_v4_header(hdr_bytes)
        num_lin, total_w64, total_sc, total_norms = int(hdr[7]), int(hdr[11]), int(hdr[12]), int(hdr[13])
        exp_pcrc, upg_cnt, exp_pbytes = int(hdr[14]), int(hdr[15]), int(hdr[16])
        _require(fsize == SLGB_V4_HEADER_SIZE + exp_pbytes, f"File size mismatch {fsize} != {SLGB_V4_HEADER_SIZE + exp_pbytes}", GateFailureError)

        pcrc = 0
        while True:
            chunk = f.read(4 << 20)
            if not chunk:
                break
            pcrc = zlib.crc32(chunk, pcrc) & 0xFFFFFFFF
        _require(pcrc == exp_pcrc, f"Payload CRC32 mismatch {pcrc:#x} != {exp_pcrc:#x}", GateFailureError)

        meta_len = num_lin * SLGB_V4_LINEAR_SIZE + (GEMMA4_SLIDING_HEAD_DIM // 2 + GEMMA4_GLOBAL_HEAD_DIM // 2 + total_norms) * 4
        w64_base = SLGB_V4_HEADER_SIZE + meta_len
        sc_base = w64_base + total_w64 * 8
        ecc_base = sc_base + total_sc * 2

        f.seek(SLGB_V4_HEADER_SIZE)
        descs = [struct.unpack(SLGB_V4_LINEAR_FMT, f.read(SLGB_V4_LINEAR_SIZE)) for _ in range(num_lin)]
        covered_w64 = sum((d[2] * d[3]) // (16 if d[4] == 4 else 8) for d in descs)
        _require(covered_w64 == total_w64, f"SECDED72 coverage mismatch {covered_w64} != {total_w64}", GateFailureError)

        mismatches = 0
        first_w0 = 0
        first_ecc = 0
        chunk_words = 1 << 20
        for w0_off in range(0, total_w64, chunk_words):
            cnt = min(chunk_words, total_w64 - w0_off)
            f.seek(w64_base + w0_off * 8)
            w_np = np.frombuffer(f.read(cnt * 8), dtype=np.uint64).copy()
            f.seek(ecc_base + w0_off)
            e_np = np.frombuffer(f.read(cnt), dtype=np.uint8).copy()
            if w0_off == 0:
                first_w0 = int(w_np[0])
                first_ecc = int(e_np[0])
            wt = torch.from_numpy(w_np.view(np.int64)).to(dev)
            et = torch.from_numpy(e_np).to(dev, dtype=torch.int64)
            lo = wt & 0xFFFFFFFF
            hi = (wt >> 32) & 0xFFFFFFFF
            calc = _secded72_encode_words_torch(lo, hi)
            mismatches += int((calc != et).sum().item())
            del wt, et, lo, hi, calc
        _require(mismatches == 0, f"SECDED72 syndrome mismatches: {mismatches}", GateFailureError)

    healed, st_sec = secded72_decode_heal_u64(first_w0 ^ (1 << 17), first_ecc)
    _require(st_sec == 1 and healed == first_w0, "Synthetic 1-bit SEC heal failed", GateFailureError)
    _, st_ded = secded72_decode_heal_u64(first_w0 ^ (1 << 3) ^ (1 << 41), first_ecc)
    _require(st_ded == 2, "Synthetic 2-bit DED detect failed", GateFailureError)
    tampered_hdr = bytearray(hdr_bytes)
    tampered_hdr[20] ^= 0xFF
    tamper_rejected = False
    try:
        _parse_slgb_v4_header(bytes(tampered_hdr))
    except GateFailureError:
        tamper_rejected = True
    _require(tamper_rejected, "Tampered header was not rejected", GateFailureError)

    return {
        "verify_pass": True,
        "slgb_bytes": fsize,
        "secded72_words_checked": total_w64,
        "secded72_mismatches": 0,
        "secded72_coverage_frac": 1.0,
        "sec_heal_ok": True,
        "ded_detect_ok": True,
        "tamper_rejected": tamper_rejected,
        "farkas_upgraded_linears": upg_cnt,
    }


def _dequant_slgb_v4_rows(
    f: Any,
    w64_base: int,
    sc_base: int,
    desc: tuple[Any, ...],
    row_indices: Sequence[int] | None,
    rot_mat: Any,
    dev: Any,
) -> Any:
    import numpy as np
    import torch

    rows, cols, bits = int(desc[2]), int(desc[3]), int(desc[4])
    w64_off, sc_off = int(desc[5]), int(desc[6])
    words_per_row = cols // (16 if bits == 4 else 8)
    grps_per_row = cols // 32
    if row_indices is None:
        f.seek(w64_base + w64_off * 8)
        w_np = np.frombuffer(f.read(rows * words_per_row * 8), dtype=np.uint64).copy()
        f.seek(sc_base + sc_off * 2)
        sc_np = np.frombuffer(f.read(rows * grps_per_row * 2), dtype=np.float16).reshape(rows, grps_per_row, 1).copy()
        n_rows = rows
    else:
        n_rows = len(row_indices)
        w_np = np.empty((n_rows, words_per_row), dtype=np.uint64)
        sc_np = np.empty((n_rows, grps_per_row, 1), dtype=np.float16)
        for oi, ri in enumerate(row_indices):
            f.seek(w64_base + (w64_off + int(ri) * words_per_row) * 8)
            w_np[oi] = np.frombuffer(f.read(words_per_row * 8), dtype=np.uint64)
            f.seek(sc_base + (sc_off + int(ri) * grps_per_row) * 2)
            sc_np[oi] = np.frombuffer(f.read(grps_per_row * 2), dtype=np.float16).reshape(grps_per_row, 1)
    w_t = torch.from_numpy(w_np.view(np.int64)).to(dev)
    q_i8 = unpack_u64_to_q_torch(w_t, bits, n_rows, cols).reshape(n_rows, grps_per_row, 32)
    sc_t = torch.from_numpy(sc_np).to(device=dev, dtype=torch.float32)
    w_rot = (q_i8.to(torch.float32) * sc_t).reshape(n_rows, cols)
    return unrotate_last_dim(w_rot, rot_mat).to(torch.bfloat16)


def eval_slgb_v4_prompt(
    slgb_path: Path,
    prompt_ids: Sequence[int],
    prompt_ple_tok_cpu: Any,
    dev: Any,
) -> Any:
    """Exact .slgb v4 prompt forward pass for round-trip parity verification."""
    import torch
    import torch.nn.functional as f_nn

    verify_bos_sequences([prompt_ids], "eval_slgb_v4_prompt")
    rot_h163 = _rot_matrix_torch(dev, torch.float32)
    pt_n = len(prompt_ids)
    with open(slgb_path, "rb") as f:
        hdr = _parse_slgb_v4_header(f.read(SLGB_V4_HEADER_SIZE))
        num_lin, total_w64, total_sc, total_norms = int(hdr[7]), int(hdr[11]), int(hdr[12]), int(hdr[13])
        emb_scale, ple_proj_scale, ple_in_scale, softcap = float(hdr[17]), float(hdr[18]), float(hdr[19]), float(hdr[20])
        descs = [struct.unpack(SLGB_V4_LINEAR_FMT, f.read(SLGB_V4_LINEAR_SIZE)) for _ in range(num_lin)]
        inv_s = torch.frombuffer(bytearray(f.read((GEMMA4_SLIDING_HEAD_DIM // 2) * 4)), dtype=torch.float32).to(dev)
        inv_f = torch.frombuffer(bytearray(f.read((GEMMA4_GLOBAL_HEAD_DIM // 2) * 4)), dtype=torch.float32).to(dev)
        norms_f32 = torch.frombuffer(bytearray(f.read(total_norms * 4)), dtype=torch.float32).to(dev)
        w64_base = f.tell()
        sc_base = w64_base + total_w64 * 8

        norm_cursor = 0
        layer_norms: list[dict[str, Any]] = []
        for l_idx in range(GEMMA4_NUM_LAYERS):
            is_full = (l_idx % 6) == 5
            is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
            hd = GEMMA4_GLOBAL_HEAD_DIM if is_full else GEMMA4_SLIDING_HEAD_DIM
            ln_d: dict[str, Any] = {}
            for nk, nsz in (
                ("in_nw", GEMMA4_HIDDEN_SIZE),
                ("q_norm", hd),
                ("pa_nw", GEMMA4_HIDDEN_SIZE),
                ("pf_nw", GEMMA4_HIDDEN_SIZE),
                ("pff_nw", GEMMA4_HIDDEN_SIZE),
                ("ppl_nw", GEMMA4_HIDDEN_SIZE),
            ):
                ln_d[nk] = norms_f32[norm_cursor : norm_cursor + nsz].to(torch.bfloat16)
                norm_cursor += nsz
            if not is_shared:
                ln_d["k_norm"] = norms_f32[norm_cursor : norm_cursor + hd].to(torch.bfloat16)
                norm_cursor += hd
            ln_d["layer_scalar"] = float(norms_f32[norm_cursor].item())
            norm_cursor += 1
            layer_norms.append(ln_d)
        ple_proj_nw = norms_f32[norm_cursor : norm_cursor + GEMMA4_PLE_DIM].to(torch.bfloat16)
        norm_cursor += GEMMA4_PLE_DIM
        final_nw = norms_f32[norm_cursor : norm_cursor + GEMMA4_HIDDEN_SIZE].to(torch.bfloat16)

        by_layer_role = {(d[0], d[1]): d for d in descs}
        lm_desc = by_layer_role[(-1, ROLE_TO_ID["embed_tokens"])]
        ple_desc = by_layer_role[(-1, ROLE_TO_ID["per_layer_model_projection"])]

        emb_rows = _dequant_slgb_v4_rows(f, w64_base, sc_base, lm_desc, prompt_ids, rot_h163, dev)
        h_cur = (emb_rows.float() * emb_scale).to(torch.bfloat16).view(1, pt_n, GEMMA4_HIDDEN_SIZE)
        ple_mod_w = _dequant_slgb_v4_rows(f, w64_base, sc_base, ple_desc, None, rot_h163, dev)
        ctx_raw = f_nn.linear(h_cur, ple_mod_w) * ple_proj_scale
        ctx_n = rms_norm_exact(ctx_raw.view(1, pt_n, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), ple_proj_nw)
        ple_comb = ((ctx_n + prompt_ple_tok_cpu.view(1, pt_n, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM).to(dev)) * ple_in_scale).to(torch.bfloat16)
        del ple_mod_w, emb_rows

        pos_ids = torch.arange(pt_n, device=dev, dtype=torch.float32).view(1, pt_n, 1)
        cos_s = (pos_ids * inv_s.view(1, 1, -1)).cos().repeat(1, 1, 2)
        sin_s = (pos_ids * inv_s.view(1, 1, -1)).sin().repeat(1, 1, 2)
        cos_f = (pos_ids * inv_f.view(1, 1, -1)).cos().repeat(1, 1, 2)
        sin_f = (pos_ids * inv_f.view(1, 1, -1)).sin().repeat(1, 1, 2)

        kv_st: dict[int, tuple[Any, Any]] = {}
        for l_idx in range(GEMMA4_NUM_LAYERS):
            is_full = (l_idx % 6) == 5
            is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
            kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else l_idx
            sw = None if is_full else GEMMA4_SLIDING_WINDOW
            wd = dict(layer_norms[l_idx])
            roles = ROLE_ORDER_SHARED if is_shared else ROLE_ORDER_KV
            for r in roles:
                wd[r] = _dequant_slgb_v4_rows(f, w64_base, sc_base, by_layer_role[(l_idx, ROLE_TO_ID[r])], None, rot_h163, dev)
            h_cur, kv_o = eval_e4b_layer_torch(
                h_cur,
                ple_comb[:, :, l_idx, :],
                wd,
                cos_f if is_full else cos_s,
                sin_f if is_full else sin_s,
                is_shared,
                kv_st.get(kv_slot),
                sw,
            )
            if not is_shared:
                kv_st[kv_slot] = kv_o
            del wd

        h_fin = rms_norm_exact(h_cur[:, -1, :], final_nw)
        logits_out = torch.empty((GEMMA4_VOCAB_SIZE,), device="cpu", dtype=torch.float32)
        for v0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
            v1 = min(GEMMA4_VOCAB_SIZE, v0 + 32768)
            w_lm = _dequant_slgb_v4_rows(f, w64_base, sc_base, lm_desc, list(range(v0, v1)), rot_h163, dev)
            lg = f_nn.linear(h_fin, w_lm).float().squeeze(0)
            logits_out[v0:v1] = (softcap * torch.tanh(lg / softcap)).cpu()
            del w_lm
        return logits_out.numpy()


# ---------------------------------------------------------------------------
# Statistical Tests, Verdict Evaluator, and Report Renderer
# ---------------------------------------------------------------------------


def paired_sign_flip_perm_test(
    a: Sequence[float],
    b: Sequence[float],
    *,
    n_iters: int = 4000,
    seed: int = 20401,
) -> dict[str, Any]:
    _require(len(a) == len(b) and len(a) >= 4, "Need >=4 paired values", GateFailureError)
    diffs = [float(x) - float(y) for x, y in zip(a, b)]
    n = len(diffs)
    obs_mean = sum(diffs) / float(n)
    rng = random.Random(seed)
    boot_means: list[float] = []
    ge_cnt = 1
    for _ in range(n_iters):
        b_sample = [diffs[rng.randrange(n)] for _ in range(n)]
        boot_means.append(sum(b_sample) / float(n))
        s_val = sum((d if rng.getrandbits(1) else -d) for d in diffs) / float(n)
        if s_val >= obs_mean:
            ge_cnt += 1
    boot_means.sort()
    return {
        "n": n,
        "mean_delta": obs_mean,
        "ci95_low": boot_means[int(0.025 * (n_iters - 1))],
        "ci95_high": boot_means[int(0.975 * (n_iters - 1))],
        "one_sided_perm_p": float(ge_cnt) / float(n_iters + 1),
        "positive_frac": sum(1 for d in diffs if d > 0.0) / float(n),
    }


def logit_vector_metrics(a_np: Any, b_np: Any) -> dict[str, Any]:
    import numpy as np

    af = a_np.astype(np.float64).reshape(-1)
    bf = b_np.astype(np.float64).reshape(-1)
    cos_raw = float(np.dot(af, bf)) / max(float(np.linalg.norm(af)) * float(np.linalg.norm(bf)), 1e-12)
    ac = af - float(np.mean(af))
    bc = bf - float(np.mean(bf))
    cos_cent = float(np.dot(ac, bc)) / max(float(np.linalg.norm(ac)) * float(np.linalg.norm(bc)), 1e-12)
    mad = float(np.max(np.abs(af - bf)))
    t1_a = int(np.argmax(af))
    t1_b = int(np.argmax(bf))
    t5_a = set(np.argsort(af)[-5:].tolist())
    t5_b = set(np.argsort(bf)[-5:].tolist())
    return {
        "cos_sc": cos_raw,
        "cos_cent": cos_cent,
        "max_abs_diff": mad,
        "top1_test": t1_a,
        "top1_ref": t1_b,
        "top1_match": t1_a == t1_b,
        "top5_overlap": len(t5_a & t5_b),
    }


def evaluate_s204_verdict(
    prereg: dict[str, Any],
    prereg_sha: str,
    *,
    diagnosis: dict[str, Any],
    farkas_cert_summary: dict[str, Any],
    proof44_controls: dict[str, Any],
    cosine_summary: dict[str, Any],
    nll_metrics: dict[str, Any],
    l_ans_metrics: dict[str, Any],
    slgb_verify: dict[str, Any],
    nvml_telemetry: dict[str, Any],
    runtime_stats: dict[str, Any],
    hygiene_status: dict[str, Any],
) -> dict[str, Any]:
    anc = prereg["immutable_anchors"]
    kgs = prereg["kill_gates"]
    kg1_cfg = kgs["KG-1"]
    kg2_cfg = kgs["KG-2"]
    kg3_cfg = kgs["KG-3"]

    _require(int(runtime_stats["rot_mode"]) == int(anc["rot_mode"]), "rot_mode anchor mismatch", GateFailureError)
    _require(str(nll_metrics["eval_precision_parity"]) == str(anc["eval_precision_parity"]), "eval_precision_parity anchor mismatch", GateFailureError)
    _require(bool(anc["zero_claude_policy"]) and bool(anc["zero_backprop_policy"]), "Policy anchors violated", GateFailureError)

    farkas_cos = cosine_summary[ARM_FARKAS]
    p_vs_s193 = float(cosine_summary["paired_farkas_vs_s193_cos_sc"]["one_sided_perm_p"])
    p_vs_shuf = float(cosine_summary["paired_farkas_vs_shuf_cos_sc"]["one_sided_perm_p"])

    kg1_pass = (
        float(farkas_cos["canonical_cos_sc"]) >= float(kg1_cfg["min_canonical_hf_cosine"])
        and float(farkas_cos["eval_mean_cos_sc"]) >= float(kg1_cfg["min_held_out_mean_hf_cosine"])
        and int(farkas_cos["eval_n_prompts"]) >= int(kg1_cfg["min_held_out_prompts"])
        and p_vs_s193 < float(kg1_cfg["max_perm_p_vs_s193"])
        and p_vs_shuf < float(kg1_cfg["max_perm_p_vs_shuffled_null"])
    )

    farkas_nll = nll_metrics[ARM_FARKAS]
    wt2_nll = float(farkas_nll["wt2_eval_nll"])
    gsm_nll = float(farkas_nll["gsm8k_eval_nll"])
    top1_eval = float(farkas_cos["eval_top1_agree"])
    top1_canon = bool(farkas_cos["canonical_top1_match"])
    delta_pct = float(runtime_stats["footprint_delta_pct"])

    kg2_pass = (
        wt2_nll <= float(kg2_cfg["max_wt2_eval_nll"])
        and gsm_nll <= float(kg2_cfg["max_gsm8k_eval_nll"])
        and top1_eval >= float(kg2_cfg["min_top1_agreement"])
        and top1_canon
        and delta_pct <= float(kg2_cfg["max_footprint_delta_pct"])
        and bool(slgb_verify["verify_pass"]) == bool(kg2_cfg["require_slgb_verify_pass"])
        and float(slgb_verify["secded72_coverage_frac"]) == 1.0
        and int(slgb_verify["secded72_mismatches"]) == 0
    )

    kg3_pass = (
        float(runtime_stats["peak_gpu_vram_gib"]) < float(kg3_cfg["max_gpu_vram_gib"])
        and int(runtime_stats["cuda_alloc_after_teardown"]) == 0
        and float(nvml_telemetry["nvml_hz"]) >= max(float(kg3_cfg["min_nvml_hz"]), float(anc["min_nvml_hz"]))
        and int(nvml_telemetry["nvml_samples"]) >= max(int(kg3_cfg["min_nvml_samples"]), int(anc["min_nvml_samples"]))
        and NVML_DISCLAIMER in str(nvml_telemetry["disclaimer"])
        and int(hygiene_status["backward_calls"]) == 0
        and int(hygiene_status["bare_asserts"]) == 0
        and int(hygiene_status["weight_files_in_expedition"]) == 0
        and bool(farkas_cert_summary["cohomological_identity_verified"])
        and bool(farkas_cert_summary["zero_overallocation_verified"])
        and bool(proof44_controls["unsafe_stale_rejected"])
        and bool(proof44_controls["negative_cycle_rejected"])
    )

    if kg1_pass and kg2_pass and kg3_pass:
        decision = "PROMOTE_SILIGEMMA4_E4B"
    elif kg1_pass and kg3_pass and wt2_nll <= float(kg2_cfg["max_wt2_eval_nll"]) and gsm_nll <= float(kg2_cfg["max_gsm8k_eval_nll"]) and delta_pct <= float(kg2_cfg["max_footprint_delta_pct"]):
        decision = "PARTIAL"
    else:
        decision = "HOLD_COSINE_BOUNDARY" if (not kg1_pass and kg3_pass) else "FALSIFIED"

    return {
        "schema": VERDICT_SCHEMA,
        "track": str(prereg["track"]),
        "experiment": str(prereg["experiment"]),
        "model": str(prereg["model"]),
        "model_snapshot": str(prereg["model_snapshot"]),
        "prereg_sha256": str(prereg_sha),
        "novelty_tags": ["N0", "N1", "N2"],
        "oracle_classes": ["exact", "sampled", "anchor"],
        "decision": decision,
        "kill_gates": {
            "KG-1": "PASS" if kg1_pass else "FAIL",
            "KG-2": "PASS" if kg2_pass else "FAIL",
            "KG-3": "PASS" if kg3_pass else "FAIL",
        },
        "diagnosis": diagnosis,
        "farkas_cert_summary": farkas_cert_summary,
        "proof44_controls": proof44_controls,
        "cosine_summary": cosine_summary,
        "nll_metrics": nll_metrics,
        "l_ans_metrics": l_ans_metrics,
        "slgb_verify": slgb_verify,
        "nvml_telemetry": nvml_telemetry,
        "runtime_stats": runtime_stats,
        "hygiene_status": hygiene_status,
    }


def render_stage1_report(v: dict[str, Any]) -> str:
    cs = v["cosine_summary"]
    nm = v["nll_metrics"]
    la = v["l_ans_metrics"]
    nv = v["nvml_telemetry"]
    rs = v["runtime_stats"]
    sv = v["slgb_verify"]
    fc = v["farkas_cert_summary"]
    diag = v["diagnosis"]
    p44 = v["proof44_controls"]

    lines = [
        f"# Track {v['track']} Stage-1 Report (`{v['experiment']}`: `quotient-lp-bounds PR#5` Farkas Peeling on `Gemma-4-E4B-it`)",
        "",
        f"- **Model:** `{v['model']}` (`{v['model_snapshot']}`)",
        f"- **PREREG SHA-256:** `{v['prereg_sha256']}`",
        f"- **Novelty & Oracle Tags:** `{', '.join(v['novelty_tags'])}` | oracles `{', '.join(v['oracle_classes'])}`",
        f"- **Decision:** **`{v['decision']}`** (`KG-1={v['kill_gates']['KG-1']}`, `KG-2={v['kill_gates']['KG-2']}`, `KG-3={v['kill_gates']['KG-3']}`)",
        "",
        "## Diagnosis of `Track S193` `0.8824` Raw-262K HF BF16 Cosine Gap",
        f"- **S193 `.slgb v3` Canonical Prompt:** `cos_sc={cs[ARM_S193]['canonical_cos_sc']:.6f}`, `cos_cent={cs[ARM_S193]['canonical_cos_cent']:.6f}`, `top1={cs[ARM_S193]['canonical_top1_test']}/{cs[ARM_S193]['canonical_top1_ref']}`",
        f"- **Root Attribution:** {diag['attribution_summary']}",
        f"- **1-Cochain Farkas Tower (`Q1 -> Q2`, pure `Fraction`):** `cohomological_identity={fc['cohomological_identity_verified']}`, `zero_overallocation={fc['zero_overallocation_verified']}`, `sum_H={fc['sum_H_total']}`, `upgraded_linears={fc['upgraded_count']}` (`+{rs['footprint_delta_pct']:.2f}%` bytes); `PROOF.md s4.4` must-fail controls `unsafe_stale_rejected={p44['unsafe_stale_rejected']}`, `neg_cycle_rejected={p44['negative_cycle_rejected']}`.",
        "",
        "## Matched Arm Comparison (Raw-262K Logit Cosine, NLL, & `S200` `L_ans` Fidelity)",
        f"- **Canonical 5-Tok Prompt (`[2, 107, 236743, 818, 2248]`):** `S193={cs[ARM_S193]['canonical_cos_sc']:.6f}` -> `Shuffled={cs[ARM_SHUF]['canonical_cos_sc']:.6f}` -> `Pareto#15550={cs[ARM_PARETO]['canonical_cos_sc']:.6f}` -> **`S204 Farkas={cs[ARM_FARKAS]['canonical_cos_sc']:.6f}`** (`cos_cent={cs[ARM_FARKAS]['canonical_cos_cent']:.6f}`, `top1={cs[ARM_FARKAS]['canonical_top1_test']}/{cs[ARM_FARKAS]['canonical_top1_ref']}`)",
        f"- **Held-Out `Eval` Prompts (`N={cs[ARM_FARKAS]['eval_n_prompts']}`):** `S193 mean={cs[ARM_S193]['eval_mean_cos_sc']:.6f}` (`cent={cs[ARM_S193]['eval_mean_cos_cent']:.6f}`, `top1={cs[ARM_S193]['eval_top1_agree']:.1%}`) | `Shuffled mean={cs[ARM_SHUF]['eval_mean_cos_sc']:.6f}` (`cent={cs[ARM_SHUF]['eval_mean_cos_cent']:.6f}`, `top1={cs[ARM_SHUF]['eval_top1_agree']:.1%}`) | `Pareto mean={cs[ARM_PARETO]['eval_mean_cos_sc']:.6f}` (`cent={cs[ARM_PARETO]['eval_mean_cos_cent']:.6f}`, `top1={cs[ARM_PARETO]['eval_top1_agree']:.1%}`) | **`S204 Farkas mean={cs[ARM_FARKAS]['eval_mean_cos_sc']:.6f}`** (`cent={cs[ARM_FARKAS]['eval_mean_cos_cent']:.6f}`, `top1={cs[ARM_FARKAS]['eval_top1_agree']:.1%}`)",
        f"- **Paired Permutation Tests (`cos_sc` / `cos_cent`):** `Farkas vs S193` `d_cos={cs['paired_farkas_vs_s193_cos_sc']['mean_delta']:+.6f}` (`p={cs['paired_farkas_vs_s193_cos_sc']['one_sided_perm_p']:.5f}`), `d_cent={cs['paired_farkas_vs_s193_cos_cent']['mean_delta']:+.6f}` (`p={cs['paired_farkas_vs_s193_cos_cent']['one_sided_perm_p']:.5f}`); `Farkas vs Shuffled` `d_cos={cs['paired_farkas_vs_shuf_cos_sc']['mean_delta']:+.6f}` (`p={cs['paired_farkas_vs_shuf_cos_sc']['one_sided_perm_p']:.5f}`), `d_cent={cs['paired_farkas_vs_shuf_cos_cent']['mean_delta']:+.6f}` (`p={cs['paired_farkas_vs_shuf_cos_cent']['one_sided_perm_p']:.5f}`)",
        f"- **Held-Out `WT2` (`12,240` tok) & `GSM8K` (`11,701` tok) (`{nm['eval_precision_parity']}`):** `Ref BF16=({nm[ARM_REF]['wt2_eval_nll']:.4f}, {nm[ARM_REF]['gsm8k_eval_nll']:.4f})`, `S193=({nm[ARM_S193]['wt2_eval_nll']:.4f}, {nm[ARM_S193]['gsm8k_eval_nll']:.4f})`, `Shuffled=({nm[ARM_SHUF]['wt2_eval_nll']:.4f}, {nm[ARM_SHUF]['gsm8k_eval_nll']:.4f})`, `Pareto=({nm[ARM_PARETO]['wt2_eval_nll']:.4f}, {nm[ARM_PARETO]['gsm8k_eval_nll']:.4f})`, **`S204 Farkas=({nm[ARM_FARKAS]['wt2_eval_nll']:.4f}, {nm[ARM_FARKAS]['gsm8k_eval_nll']:.4f})`** (full-seq `top1={nm[ARM_FARKAS]['full_seq_top1_agree']:.2%}`)",
        f"- **Track `S200` Calibrated `L_ans` Fidelity (`64` held-out MCQ items):** `Ref perm_var_z(L_ans/L_MCF)=({la[ARM_REF]['perm_var_z_L_ans']:.4f}, {la[ARM_REF]['perm_var_z_L_MCF']:.4f})`; `S193 rho(L_ans/L_MCF)=({la[ARM_S193]['spearman_L_ans_vs_bf16']:.4f}, {la[ARM_S193]['spearman_L_MCF_vs_bf16']:.4f})`; **`S204 Farkas rho(L_ans/L_MCF)=({la[ARM_FARKAS]['spearman_L_ans_vs_bf16']:.4f}, {la[ARM_FARKAS]['spearman_L_MCF_vs_bf16']:.4f})`** (`perm_var_z={la[ARM_FARKAS]['perm_var_z_L_ans']:.4f}` vs `L_MCF={la[ARM_FARKAS]['perm_var_z_L_MCF']:.4f}`)",
        "",
        "## Packed `.slgb v4` Integrity, Resource Discipline & Live NVML",
        f"- **`.slgb v4` Size & `SECDED(72,64)`:** `{sv['slgb_bytes']:,}` B (`+{rs['footprint_delta_pct']:.2f}%` vs `S193` `2,904,684,336` B <= `+5.0%`), `SECDED72={sv['secded72_words_checked']:,}` words (`0` mismatches, `100%` coverage), `sec_heal={sv['sec_heal_ok']}`, `ded_detect={sv['ded_detect_ok']}`, `tamper_rejected={sv['tamper_rejected']}`, `slgb_v4_roundtrip_cos={rs['slgb_v4_roundtrip_cos']:.6f}`",
        f"- **Memory & Teardown:** `peak_vram={rs['peak_gpu_vram_gib']:.3f} GiB` (`< 7.0 GiB`), `peak_rss={rs['peak_cpu_rss_gib']:.3f} GiB`, `cuda_alloc_after={rs['cuda_alloc_after_teardown']} B`, `wall_s={rs['wall_s']:.2f} s`",
        f"- **Live NVML (`{nv['provenance']}`):** `{nv['nvml_avg_power_w']:.2f} W`, `{nv['energy_j_per_tok']:.5f} J/tok`, `{nv['energy_tok_per_j']:.2f} tok/J`, `{nv['energy_wh_run']:.6f} Wh`, `peak={nv['gpu_temp_c']} C` (`{nv['nvml_samples']}` @ `{nv['nvml_hz']:.1f} Hz`) — {nv['disclaimer']}",
    ]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Self-Tests (--cpu-selftest & --torch-selftest)
# ---------------------------------------------------------------------------


def run_cpu_selftest() -> int:
    t0 = time.monotonic()
    tdir = track_dir()
    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)
    prereg = read_json_strict(tdir / PREREG_FILENAME)
    _require(prereg["track"] == "S204" and prereg["experiment"] == "EXP-Q96", "Unexpected PREREG", GateFailureError)
    verify_orthogonal_q(had163_matrix_q(), "Had.16.3")

    # Verify SLGB_V4_HEADER_FMT CRC offset == 44 and total linears
    _require(SLGB_V4_TOTAL_LINEARS == 344, "SLGB_V4_TOTAL_LINEARS must be 344", GateFailureError)
    test_hdr = struct.pack(
        SLGB_V4_HEADER_FMT, SLGB_V4_MAGIC, 4, 42, 2560, 10240, 256, 262144, 344, 1, 32, 0x12345678,
        0, 0, 0, 0, 0, 0, 1.0, 1.0, 1.0, 30.0, 0,
    )
    _require(struct.unpack_from("<I", test_hdr, 44)[0] == 0x12345678, "Header CRC offset != 44", GateFailureError)

    snap = hf_model_snapshot_dir()
    from transformers import AutoTokenizer

    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    _require(int(tok.bos_token_id) == GEMMA4_BOS_TOKEN_ID, f"Expected bos_token_id=2, got {tok.bos_token_id}", BosContractError)
    s200_chk = build_s200_l_ans_eval_suite(prereg["s200_l_ans_benchmark"], tok)
    _require(len(s200_chk["meta"]) == 128 and s200_chk["n_prompts"] == 128, "S200 suite meta count mismatch", GateFailureError)
    bad_bos = False
    try:
        verify_bos_sequences([[107, 236743]], "bad_bos")
    except BosContractError:
        bad_bos = True
    _require(bad_bos, "BOS violation did not raise BosContractError", GateFailureError)

    p44 = verify_proof44_floor_controls()
    synth_stats = []
    for li in range(GEMMA4_NUM_LAYERS):
        roles = ROLE_ORDER_SHARED if li >= GEMMA4_FIRST_SHARED_LAYER else ROLE_ORDER_KV
        for r in roles:
            m_d = GEMMA4_INTERM_SIZE if r in ("gate_proj", "up_proj") else (GEMMA4_PLE_DIM if r in ("ple_gate", "ple_proj") else GEMMA4_HIDDEN_SIZE)
            k_d = GEMMA4_INTERM_SIZE if r == "down_proj" else (GEMMA4_PLE_DIM if r == "ple_proj" else GEMMA4_HIDDEN_SIZE)
            synth_stats.append(
                {
                    "linear_idx": len(synth_stats),
                    "layer_idx": li,
                    "role": r,
                    "params": m_d * k_d,
                    "cal_local_mse": 0.02 if li in (22, 23, 41) else 0.01,
                    "cal_weighted_err": 0.05 if li in (0, 22, 23, 41) else 0.01,
                }
            )
    synth_stats.append(
        {
            "linear_idx": len(synth_stats),
            "layer_idx": -1,
            "role": "per_layer_model_projection",
            "params": GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM * GEMMA4_HIDDEN_SIZE,
            "cal_local_mse": 0.03,
            "cal_weighted_err": 0.08,
        }
    )
    farkas_res = build_gemma4_farkas_dag_and_allocate(synth_stats, [1.1] * GEMMA4_NUM_LAYERS, max_delta_bytes=137_000_000)
    _require(farkas_res["cohomological_identity_verified"] and farkas_res["zero_overallocation_verified"], "Farkas tower check failed", GateFailureError)
    shuf_sel, shuf_bytes = make_shuffled_null_allocation(farkas_res["items"], farkas_res["farkas_delta_bytes"], 137_000_000, 20496)
    _require(len(shuf_sel) > 0 and shuf_bytes <= 137_000_000, "Shuffled null allocation failed", GateFailureError)

    w_t = 0x123456789ABCDEF0
    e_t = secded72_encode_u64(w_t)
    w_heal, st1 = secded72_decode_heal_u64(w_t ^ (1 << 5), e_t)
    _, st2 = secded72_decode_heal_u64(w_t ^ (1 << 5) ^ (1 << 39), e_t)
    _require(st1 == 1 and w_heal == w_t and st2 == 2, "SECDED72 scalar check failed", GateFailureError)

    mock_cos = {
        ARM_S193: {"canonical_cos_sc": 0.882, "canonical_cos_cent": 0.96, "canonical_top1_test": 568, "canonical_top1_ref": 568, "canonical_top1_match": True, "eval_n_prompts": 24, "eval_mean_cos_sc": 0.94, "eval_mean_cos_cent": 0.97, "eval_top1_agree": 0.92},
        ARM_SHUF: {"canonical_cos_sc": 0.91, "canonical_cos_cent": 0.97, "canonical_top1_test": 568, "canonical_top1_ref": 568, "canonical_top1_match": True, "eval_n_prompts": 24, "eval_mean_cos_sc": 0.95, "eval_mean_cos_cent": 0.98, "eval_top1_agree": 0.95},
        ARM_PARETO: {"canonical_cos_sc": 0.92, "canonical_cos_cent": 0.97, "canonical_top1_test": 568, "canonical_top1_ref": 568, "canonical_top1_match": True, "eval_n_prompts": 24, "eval_mean_cos_sc": 0.96, "eval_mean_cos_cent": 0.98, "eval_top1_agree": 0.96},
        ARM_FARKAS: {"canonical_cos_sc": 0.97, "canonical_cos_cent": 0.985, "canonical_top1_test": 568, "canonical_top1_ref": 568, "canonical_top1_match": True, "eval_n_prompts": 24, "eval_mean_cos_sc": 0.988, "eval_mean_cos_cent": 0.992, "eval_top1_agree": 1.0},
        "paired_farkas_vs_s193_cos_sc": {"mean_delta": 0.048, "one_sided_perm_p": 0.00025},
        "paired_farkas_vs_s193_cos_cent": {"mean_delta": 0.022, "one_sided_perm_p": 0.00025},
        "paired_farkas_vs_shuf_cos_sc": {"mean_delta": 0.038, "one_sided_perm_p": 0.00025},
        "paired_farkas_vs_shuf_cos_cent": {"mean_delta": 0.012, "one_sided_perm_p": 0.00025},
    }
    mock_nll = {
        "eval_precision_parity": "exact_slgb_quantized",
        ARM_REF: {"wt2_eval_nll": 4.814, "gsm8k_eval_nll": 2.364},
        ARM_S193: {"wt2_eval_nll": 4.839, "gsm8k_eval_nll": 2.379, "full_seq_top1_agree": 0.88},
        ARM_SHUF: {"wt2_eval_nll": 4.835, "gsm8k_eval_nll": 2.377, "full_seq_top1_agree": 0.89},
        ARM_PARETO: {"wt2_eval_nll": 4.834, "gsm8k_eval_nll": 2.376, "full_seq_top1_agree": 0.89},
        ARM_FARKAS: {"wt2_eval_nll": 4.825, "gsm8k_eval_nll": 2.370, "full_seq_top1_agree": 0.92},
    }
    mock_la = {
        ARM_REF: {"perm_var_z_L_ans": 0.02, "perm_var_z_L_MCF": 0.8},
        ARM_S193: {"spearman_L_ans_vs_bf16": 0.95, "spearman_L_MCF_vs_bf16": 0.82},
        ARM_FARKAS: {"spearman_L_ans_vs_bf16": 0.97, "spearman_L_MCF_vs_bf16": 0.86, "perm_var_z_L_ans": 0.02, "perm_var_z_L_MCF": 0.78},
    }
    mock_sv = {"verify_pass": True, "slgb_bytes": 3_020_000_000, "secded72_words_checked": 1000, "secded72_mismatches": 0, "secded72_coverage_frac": 1.0, "sec_heal_ok": True, "ded_detect_ok": True, "tamper_rejected": True}
    mock_nv = {"provenance": "UNCONTROLLED_LAPTOP_NOT_CLAIMED", "disclaimer": NVML_DISCLAIMER, "nvml_hz": 100.0, "nvml_samples": 100, "nvml_avg_power_w": 75.0, "energy_j_per_tok": 0.1, "energy_tok_per_j": 10.0, "energy_wh_run": 0.01, "gpu_temp_c": 65}
    mock_rs = {"rot_mode": 1, "footprint_delta_pct": 4.0, "peak_gpu_vram_gib": 3.5, "peak_cpu_rss_gib": 3.0, "cuda_alloc_after_teardown": 0, "wall_s": 10.0, "slgb_v4_roundtrip_cos": 0.9999}
    mock_hyg = {"backward_calls": 0, "bare_asserts": 0, "weight_files_in_expedition": 0}
    mv = evaluate_s204_verdict(
        prereg, file_sha256(tdir / PREREG_FILENAME),
        diagnosis={"attribution_summary": "smoke"},
        farkas_cert_summary={"cohomological_identity_verified": True, "zero_overallocation_verified": True, "sum_H_total": "1", "upgraded_count": 10},
        proof44_controls=p44,
        cosine_summary=mock_cos, nll_metrics=mock_nll, l_ans_metrics=mock_la,
        slgb_verify=mock_sv, nvml_telemetry=mock_nv, runtime_stats=mock_rs, hygiene_status=mock_hyg,
    )
    _require(mv["decision"] == "PROMOTE_SILIGEMMA4_E4B" and len(render_stage1_report(mv)) > 200, "Dry-run verdict failed", GateFailureError)
    print(json.dumps({"cpu_selftest": "PASS", "hygiene_py": hyg_py, "hygiene_dir": hyg_dir, "proof44": p44, "wall_s": round(time.monotonic() - t0, 3)}, indent=2))
    return 0


def _torch_selftest_cuda_body(dev: Any, snap: Path) -> float:
    import torch
    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextDecoderLayer, Gemma4TextRotaryEmbedding

    text_cfg, inv_slide, inv_full = build_e4b_rope_tensors(snap)
    text_cfg._attn_implementation = "eager"
    rope_hf = Gemma4TextRotaryEmbedding(text_cfg).to(dev)
    torch.manual_seed(20400)
    x_t = torch.randn((1, 32, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.float32) * 0.25
    ple_t = torch.randn((1, 32, GEMMA4_PLE_DIM), device=dev, dtype=torch.float32) * 0.25
    pos_ids = torch.arange(32, device=dev).unsqueeze(0)
    mask_map = {
        "full_attention": create_causal_mask(config=text_cfg, inputs_embeds=x_t, attention_mask=None, cache=None, position_ids=pos_ids),
        "sliding_attention": create_sliding_window_causal_mask(config=text_cfg, inputs_embeds=x_t, attention_mask=None, cache=None, position_ids=pos_ids),
    }
    shared_kv_hf: dict[str, Any] = {}
    stored_kv: dict[str, tuple[Any, Any]] = {}
    for l_idx, l_type, is_sh, sw in ((22, "sliding_attention", False, GEMMA4_SLIDING_WINDOW), (23, "full_attention", False, None), (25, "sliding_attention", True, GEMMA4_SLIDING_WINDOW)):
        layer_hf = Gemma4TextDecoderLayer(text_cfg, layer_idx=l_idx).to(dev).eval()
        for p in layer_hf.parameters():
            if p.ndim >= 2:
                torch.nn.init.normal_(p, mean=0.0, std=0.02)
            elif p.numel() == 1:
                torch.nn.init.constant_(p, 0.85)
            else:
                torch.nn.init.uniform_(p, 0.8, 1.2)
        cos_f, sin_f = rope_hf(x_t, pos_ids, l_type)
        with torch.no_grad():
            y_hf = layer_hf(x_t, per_layer_input=ple_t, shared_kv_states=shared_kv_hf, position_embeddings=(cos_f, sin_f), attention_mask=mask_map[l_type], position_ids=pos_ids)
            sd = layer_hf.state_dict()
            wd = {
                "in_nw": sd["input_layernorm.weight"], "q_norm": sd["self_attn.q_norm.weight"],
                "pa_nw": sd["post_attention_layernorm.weight"], "pf_nw": sd["pre_feedforward_layernorm.weight"],
                "pff_nw": sd["post_feedforward_layernorm.weight"], "ppl_nw": sd["post_per_layer_input_norm.weight"],
                "layer_scalar": float(sd["layer_scalar"].item()),
                "q_proj": sd["self_attn.q_proj.weight"], "o_proj": sd["self_attn.o_proj.weight"],
                "gate_proj": sd["mlp.gate_proj.weight"], "up_proj": sd["mlp.up_proj.weight"], "down_proj": sd["mlp.down_proj.weight"],
                "ple_gate": sd["per_layer_input_gate.weight"], "ple_proj": sd["per_layer_projection.weight"],
            }
            if not is_sh:
                wd["k_norm"] = sd["self_attn.k_norm.weight"]
                wd["k_proj"] = sd["self_attn.k_proj.weight"]
                wd["v_proj"] = sd["self_attn.v_proj.weight"]
            y_ours, kv_o = eval_e4b_layer_torch(x_t, ple_t, wd, cos_f, sin_f, is_sh, stored_kv.get(l_type), sw)
            if not is_sh:
                stored_kv[l_type] = kv_o
            diff = float((y_hf - y_ours).abs().max().item())
            _require(diff < 5e-4, f"Layer {l_idx} parity diff {diff} >= 5e-4", GateFailureError)
        del layer_hf, sd, wd, y_hf, y_ours
    del x_t, ple_t, pos_ids, mask_map, shared_kv_hf, stored_kv, rope_hf

    rot_m = _rot_matrix_torch(dev, torch.float32)
    for bits in (4, 8):
        w_syn = (torch.randn((256, 2560), device=dev, dtype=torch.float32) * 0.02).to(torch.bfloat16)
        x_corr = torch.randn((128, 2560), device=dev, dtype=torch.float32)
        x_corr[:, ::16] *= 6.0
        xr = rotate_last_dim(x_corr, rot_m)
        h_rot = (xr.t() @ xr) / 128.0
        q_res = quantize_linear_g32_farkas(w_syn, rot_m, bits=bits, h_act_raw=h_rot, use_1d_gram_floor=True, pack_bits=True)
        w64_t = torch.from_numpy(q_res["w64_np"].view("int64")).to(dev)
        q_unp = unpack_u64_to_q_torch(w64_t, bits, 256, 2560)
        sc_t = torch.from_numpy(q_res["sc_u16"].view("float16")).to(dev, dtype=torch.float32).reshape(256, 80, 1)
        w_rec = unrotate_last_dim((q_unp.reshape(256, 80, 32).float() * sc_t).reshape(256, 2560), rot_m).to(torch.bfloat16)
        _require(float((w_rec - q_res["w_hat_bf16"]).abs().max().item()) < 1e-4, f"Pack/unpack mismatch bits={bits}", GateFailureError)
        del w_syn, x_corr, xr, h_rot, q_res, w64_t, q_unp, sc_t, w_rec

    with SafeTensorsPreReader(snap / "model.safetensors") as sf:
        nw = sf.get_tensor("model.language_model.norm.weight")
        _require(nw.shape == (GEMMA4_HIDDEN_SIZE,), "Unexpected norm.weight shape", GateFailureError)

    del rot_m, inv_slide, inv_full
    return float(torch.cuda.max_memory_allocated(dev)) / float(1024**3)


def run_torch_selftest() -> int:
    import torch

    _require(torch.cuda.is_available(), "CUDA required for --torch-selftest", GateFailureError)
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _init_t = torch.empty((1,), device=dev)
    del _init_t
    torch.cuda.reset_peak_memory_stats(dev)
    snap = hf_model_snapshot_dir()
    peak_gb = _torch_selftest_cuda_body(dev, snap)
    gc.collect()
    torch.cuda.empty_cache()
    alloc_after = int(torch.cuda.memory_allocated(dev))
    _require(alloc_after == 0, f"VRAM leak post-teardown: {alloc_after}", GateFailureError)
    _require(peak_gb < 5.0, f"Peak VRAM {peak_gb:.3f} >= 5.0 GiB", GateFailureError)
    print(json.dumps({"torch_selftest": "PASS", "peak_vram_gib": round(peak_gb, 4), "cuda_alloc_after": alloc_after}, indent=2))
    return 0


# ---------------------------------------------------------------------------
# Guarded Live GPU Execution (EXP-Q96)
# ---------------------------------------------------------------------------


def _eval_batches_layer(
    h_cpu_bf16: Any,
    ple_cpu_bf16: Any,
    w_gpu: dict[str, Any],
    cos_m: Any,
    sin_m: Any,
    is_shared: bool,
    shared_kv: Any,
    sw: int | None,
    dev: Any,
    *,
    collect_hess_rot: Any | None = None,
    cal_valid_lens: Sequence[int] | None = None,
    n_cal_seq: int = 0,
    batch_sz: int = 32,
    store_kv_on_cpu: bool = False,
) -> tuple[Any, Any, dict[str, Any] | None]:
    import torch

    n_seq, seq_len, d_model = h_cpu_bf16.shape
    h_out_cpu = torch.empty_like(h_cpu_bf16)
    kv_out_k = torch.empty((n_seq, GEMMA4_NUM_KV_HEADS, seq_len, w_gpu["q_norm"].shape[0]), dtype=torch.bfloat16, device="cpu") if store_kv_on_cpu else None
    kv_out_v = torch.empty_like(kv_out_k) if store_kv_on_cpu else None

    hess_bufs: dict[str, Any] | None = None
    if collect_hess_rot is not None:
        q_dim = GEMMA4_NUM_ATTN_HEADS * int(w_gpu["q_norm"].shape[0])
        hess_bufs = {
            "attn_in": torch.zeros((d_model, d_model), device=dev, dtype=torch.float32),
            "o_in": torch.zeros((q_dim, q_dim), device=dev, dtype=torch.float32),
            "mlp_in": torch.zeros((d_model, d_model), device=dev, dtype=torch.float32),
            "down_in": torch.zeros((GEMMA4_INTERM_SIZE, GEMMA4_INTERM_SIZE), device=dev, dtype=torch.float32),
            "ple_gate_in": torch.zeros((d_model, d_model), device=dev, dtype=torch.float32),
            "ple_proj_in": torch.zeros((GEMMA4_PLE_DIM, GEMMA4_PLE_DIM), device=dev, dtype=torch.float32),
        }

    with torch.no_grad():
        for b0 in range(0, n_seq, batch_sz):
            b1 = min(n_seq, b0 + batch_sz)
            hb = h_cpu_bf16[b0:b1].to(dev)
            pb = ple_cpu_bf16[b0:b1].to(dev)
            skv = None
            if is_shared and shared_kv is not None:
                skv = (shared_kv[0][b0:b1].to(dev), shared_kv[1][b0:b1].to(dev))
            h_ctx = None
            if hess_bufs is not None and b0 < n_cal_seq and cal_valid_lens is not None:
                n_cb = min(b1, n_cal_seq) - b0
                mask = torch.zeros((n_cb, seq_len), device=dev, dtype=torch.bool)
                for rr in range(n_cb):
                    mask[rr, : int(cal_valid_lens[b0 + rr])] = True
                h_ctx = {"bufs": hess_bufs, "rot": collect_hess_rot, "n_cb": n_cb, "mask_flat": mask.reshape(-1)}
            h_b_out, (kb, vb) = eval_e4b_layer_torch(
                hb,
                pb,
                w_gpu,
                cos_m[: (b1 - b0)],
                sin_m[: (b1 - b0)],
                is_shared,
                skv,
                sw,
                hess_ctx=h_ctx,
            )
            h_out_cpu[b0:b1] = h_b_out.cpu()
            if kv_out_k is not None and kv_out_v is not None:
                kv_out_k[b0:b1] = kb.cpu()
                kv_out_v[b0:b1] = vb.cpu()
            del hb, pb, h_b_out, kb, vb, skv, h_ctx
    return h_out_cpu, ((kv_out_k, kv_out_v) if store_kv_on_cpu else None), hess_bufs


def _compute_ple_cpu(
    h_init_cpu: Any,
    seqs: Sequence[Sequence[int]],
    ple_map: dict[int, Any],
    ple_proj_w_gpu: Any,
    ple_proj_nw_gpu: Any,
    dev: Any,
    *,
    batch_sz: int = 16,
) -> Any:
    import torch
    import torch.nn.functional as f_nn

    n_seq, seq_len, _ = h_init_cpu.shape
    ple_tok_scale = math.sqrt(float(GEMMA4_PLE_DIM))
    ple_proj_scale = 1.0 / math.sqrt(float(GEMMA4_HIDDEN_SIZE))
    ple_in_scale = 1.0 / math.sqrt(2.0)
    out = torch.empty((n_seq, GEMMA4_NUM_LAYERS, seq_len, GEMMA4_PLE_DIM), dtype=torch.bfloat16, device="cpu")
    with torch.no_grad():
        for b0 in range(0, n_seq, batch_sz):
            b1 = min(n_seq, b0 + batch_sz)
            hb = h_init_cpu[b0:b1].to(dev)
            ctx_raw = f_nn.linear(hb, ple_proj_w_gpu) * ple_proj_scale
            ctx_n = rms_norm_exact(ctx_raw.view(b1 - b0, seq_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM), ple_proj_nw_gpu)
            pt = torch.stack([torch.stack([ple_map[int(t)] for t in seqs[r]], dim=0) for r in range(b0, b1)], dim=0).to(dev).float() * ple_tok_scale
            comb = ((ctx_n + pt.view(b1 - b0, seq_len, GEMMA4_NUM_LAYERS, GEMMA4_PLE_DIM)) * ple_in_scale).to(torch.bfloat16)
            out[b0:b1] = comb.permute(0, 2, 1, 3).cpu()
            del hb, ctx_raw, ctx_n, pt, comb
    return out


def _eval_lm_head_all_metrics(
    arm_name: str,
    h_final_cpu: Any,
    h_prompts_cpu: Any,
    h_s200_cpu: Any | None,
    final_nw_gpu: Any,
    w_lm_loader: Callable[[int, int], Any],
    all_seqs: Sequence[Sequence[int]],
    all_lens: Sequence[int],
    n_cal: int,
    wt2_n: int,
    prompt_lens: Sequence[int],
    s200_suite: dict[str, Any] | None,
    dev: Any,
    *,
    eval_offset: int | None = None,
    ref_wt2_eval_top1: Any | None = None,
    ref_gsm_eval_top1: Any | None = None,
) -> dict[str, Any]:
    import torch
    import torch.nn.functional as f_nn

    wt2_e0, wt2_e1 = n_cal, n_cal + wt2_n
    gsm_e0, gsm_e1 = wt2_e1, len(all_seqs)
    n_gsm_e = gsm_e1 - gsm_e0
    seq_len = len(all_seqs[0])
    h_off = n_cal if eval_offset is None else int(eval_offset)

    with torch.no_grad():
        hn_wt2 = rms_norm_exact(h_final_cpu[h_off : h_off + wt2_n, :-1, :].to(dev), final_nw_gpu).reshape(-1, GEMMA4_HIDDEN_SIZE)
        hn_gsm = rms_norm_exact(h_final_cpu[h_off + wt2_n : h_off + wt2_n + n_gsm_e, :-1, :].to(dev), final_nw_gpu).reshape(-1, GEMMA4_HIDDEN_SIZE)
        tgt_wt2 = torch.tensor([all_seqs[i][1:] for i in range(wt2_e0, wt2_e1)], device=dev, dtype=torch.long).reshape(-1)
        tgt_gsm = torch.tensor([all_seqs[i][1:] for i in range(gsm_e0, gsm_e1)], device=dev, dtype=torch.long).reshape(-1)
        gsm_mask = torch.zeros((n_gsm_e, seq_len - 1), device=dev, dtype=torch.bool)
        for ri in range(n_gsm_e):
            gsm_mask[ri, : (int(all_lens[gsm_e0 + ri]) - 1)] = True
        gsm_mask_flat = gsm_mask.reshape(-1)
        hn_gsm = hn_gsm[gsm_mask_flat]
        tgt_gsm = tgt_gsm[gsm_mask_flat]

        n_pr = len(prompt_lens)
        pr_idx = torch.arange(n_pr)
        pr_pos = torch.tensor([ln - 1 for ln in prompt_lens])
        hn_prompts = rms_norm_exact(h_prompts_cpu[pr_idx, pr_pos, :].to(dev), final_nw_gpu)
        logits_prompts = torch.empty((n_pr, GEMMA4_VOCAB_SIZE), device="cpu", dtype=torch.float32)

        run_s200 = h_s200_cpu is not None and s200_suite is not None
        if run_s200:
            _require(s200_suite is not None and h_s200_cpu is not None, "Missing S200 inputs", GateFailureError)
            n_s200_p = int(s200_suite["n_prompts"])
            s200_lens = s200_suite["all_lens"]
            s200_p_pos = torch.tensor([int(s200_lens[i]) - 1 for i in range(n_s200_p)])
            hn_s200_p = rms_norm_exact(h_s200_cpu[:n_s200_p][torch.arange(n_s200_p), s200_p_pos, :].to(dev), final_nw_gpu)
            s200_p_logits = torch.empty((n_s200_p, GEMMA4_VOCAB_SIZE), device="cpu", dtype=torch.float32)
            suf_h_list: list[Any] = []
            suf_t_list: list[int] = []
            suf_slices: list[tuple[int, int]] = []
            s_off = 0
            for rec in s200_suite["meta"]:
                p_len = int(rec["p_len"])
                for o_idx, ans_len in zip(rec["opt_indices"], rec["opt_ans_lens"]):
                    if ans_len > 1:
                        h_sl = h_s200_cpu[o_idx, p_len : p_len + ans_len - 1, :].to(dev)
                        suf_h_list.append(rms_norm_exact(h_sl, final_nw_gpu))
                        t_sl = [int(x) for x in s200_suite["all_seqs"][o_idx][p_len + 1 : p_len + ans_len]]
                        suf_t_list.extend(t_sl)
                        suf_slices.append((s_off, s_off + len(t_sl)))
                        s_off += len(t_sl)
                    else:
                        suf_slices.append((s_off, s_off))
            hn_s200_suf = torch.cat(suf_h_list, dim=0) if suf_h_list else torch.empty((0, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.bfloat16)
            tgt_s200_suf = torch.tensor(suf_t_list, device=dev, dtype=torch.long)
            s200_suf_max = torch.full((hn_s200_suf.shape[0],), -1e9, device=dev, dtype=torch.float32)
            s200_suf_sumexp = torch.zeros((hn_s200_suf.shape[0],), device=dev, dtype=torch.float32)
            s200_suf_tgt_lg = torch.zeros((hn_s200_suf.shape[0],), device=dev, dtype=torch.float32)
        else:
            hn_s200_p = None
            s200_p_logits = None
            hn_s200_suf = None
            tgt_s200_suf = None
            suf_slices = []

        wt2_max = torch.full((hn_wt2.shape[0],), -1e9, device=dev, dtype=torch.float32)
        wt2_arg = torch.zeros((hn_wt2.shape[0],), device=dev, dtype=torch.long)
        wt2_sumexp = torch.zeros((hn_wt2.shape[0],), device=dev, dtype=torch.float32)
        wt2_tgt_lg = torch.zeros((hn_wt2.shape[0],), device=dev, dtype=torch.float32)

        gsm_max = torch.full((hn_gsm.shape[0],), -1e9, device=dev, dtype=torch.float32)
        gsm_arg = torch.zeros((hn_gsm.shape[0],), device=dev, dtype=torch.long)
        gsm_sumexp = torch.zeros((hn_gsm.shape[0],), device=dev, dtype=torch.float32)
        gsm_tgt_lg = torch.zeros((hn_gsm.shape[0],), device=dev, dtype=torch.float32)

        def _accum_online_lse(
            h_mat: Any,
            w_blk: Any,
            v0: int,
            tgt_ids: Any,
            cur_max: Any,
            cur_sumexp: Any,
            cur_tgt: Any,
            cur_arg: Any | None = None,
        ) -> tuple[Any, Any, Any, Any | None]:
            n_tok = h_mat.shape[0]
            for t0 in range(0, n_tok, 4096):
                t1 = min(n_tok, t0 + 4096)
                lg = f_nn.linear(h_mat[t0:t1], w_blk).float()
                lg = GEMMA4_FINAL_SOFTCAP * torch.tanh(lg / GEMMA4_FINAL_SOFTCAP)
                blk_m, blk_a = lg.max(dim=-1)
                if cur_arg is not None:
                    better = blk_m > cur_max[t0:t1]
                    cur_arg[t0:t1] = torch.where(better, blk_a + v0, cur_arg[t0:t1])
                new_m = torch.maximum(cur_max[t0:t1], blk_m)
                cur_sumexp[t0:t1] = cur_sumexp[t0:t1] * torch.exp(cur_max[t0:t1] - new_m) + torch.exp(lg - new_m.unsqueeze(-1)).sum(dim=-1)
                cur_max[t0:t1] = new_m
                sub_tgt = tgt_ids[t0:t1]
                in_rng = (sub_tgt >= v0) & (sub_tgt < v0 + w_blk.shape[0])
                if bool(in_rng.any().item()):
                    idx_r = torch.nonzero(in_rng, as_tuple=False).flatten()
                    cur_tgt[t0 + idx_r] = lg[idx_r, sub_tgt[idx_r] - v0]
                del lg
            return cur_max, cur_sumexp, cur_tgt, cur_arg

        for v0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
            v1 = min(GEMMA4_VOCAB_SIZE, v0 + 32768)
            w_blk = w_lm_loader(v0, v1)
            wt2_max, wt2_sumexp, wt2_tgt_lg, wt2_arg = _accum_online_lse(hn_wt2, w_blk, v0, tgt_wt2, wt2_max, wt2_sumexp, wt2_tgt_lg, wt2_arg)
            gsm_max, gsm_sumexp, gsm_tgt_lg, gsm_arg = _accum_online_lse(hn_gsm, w_blk, v0, tgt_gsm, gsm_max, gsm_sumexp, gsm_tgt_lg, gsm_arg)
            lg_p = f_nn.linear(hn_prompts, w_blk).float()
            logits_prompts[:, v0:v1] = (GEMMA4_FINAL_SOFTCAP * torch.tanh(lg_p / GEMMA4_FINAL_SOFTCAP)).cpu()
            if run_s200 and hn_s200_p is not None and s200_p_logits is not None and hn_s200_suf is not None and tgt_s200_suf is not None:
                if hn_s200_suf.shape[0] > 0:
                    s200_suf_max, s200_suf_sumexp, s200_suf_tgt_lg, _ = _accum_online_lse(hn_s200_suf, w_blk, v0, tgt_s200_suf, s200_suf_max, s200_suf_sumexp, s200_suf_tgt_lg, None)
                lg_sp = f_nn.linear(hn_s200_p, w_blk).float()
                s200_p_logits[:, v0:v1] = (GEMMA4_FINAL_SOFTCAP * torch.tanh(lg_sp / GEMMA4_FINAL_SOFTCAP)).cpu()
                del lg_sp
            del w_blk, lg_p

        wt2_nll = float((wt2_max + torch.log(wt2_sumexp) - wt2_tgt_lg).mean().item())
        gsm_nll = float((gsm_max + torch.log(gsm_sumexp) - gsm_tgt_lg).mean().item())
        full_seq_top1_agree = 1.0
        if ref_wt2_eval_top1 is not None and ref_gsm_eval_top1 is not None:
            m_w = int((wt2_arg.cpu() == ref_wt2_eval_top1).sum().item())
            m_g = int((gsm_arg.cpu() == ref_gsm_eval_top1).sum().item())
            full_seq_top1_agree = float(m_w + m_g) / float(wt2_arg.numel() + gsm_arg.numel())

        s200_rows: list[dict[str, Any]] = []
        if run_s200 and s200_suite is not None and s200_p_logits is not None:
            s200_suf_logp = (s200_suf_tgt_lg - (s200_suf_max + torch.log(s200_suf_sumexp))).cpu()
            s200_p_logp = torch.log_softmax(s200_p_logits.double(), dim=-1)
            letter_ids = s200_suite["letter_ids"]
            sl_idx = 0
            for rec in s200_suite["meta"]:
                pi = int(rec["p_idx"])
                gi = int(rec["gold_idx"])
                mcf_sc = [float(s200_p_logp[pi, lid].item()) for lid in letter_ids]
                acc_01 = 1.0 if max(range(4), key=lambda k: mcf_sc[k]) == gi else 0.0
                ans_norm: list[float] = []
                for oi, (o_idx, ans_len) in enumerate(zip(rec["opt_indices"], rec["opt_ans_lens"])):
                    first_id = int(s200_suite["all_seqs"][o_idx][int(rec["p_len"])])
                    ll = float(s200_p_logp[pi, first_id].item())
                    a0, a1 = suf_slices[sl_idx]
                    sl_idx += 1
                    if a1 > a0:
                        ll += float(s200_suf_logp[a0:a1].sum().item())
                    ans_norm.append(ll / float(ans_len))
                if str(rec["condition"]) == "perm_rot":
                    l_ans_val = ans_norm[0]
                    ans_acc_01 = 0.0
                else:
                    l_ans_val = ans_norm[gi]
                    ans_acc_01 = 1.0 if max(range(4), key=lambda k: ans_norm[k]) == gi else 0.0
                s200_rows.append(
                    {
                        "item_id": int(rec["item_id"]),
                        "condition": str(rec["condition"]),
                        "acc_01": acc_01,
                        "L_MCF": mcf_sc[gi],
                        "L_ans": l_ans_val,
                        "ans_acc_01": ans_acc_01,
                    }
                )

        out = {
            "arm": arm_name,
            "wt2_eval_nll": wt2_nll,
            "gsm8k_eval_nll": gsm_nll,
            "wt2_eval_top1_cpu": wt2_arg.cpu(),
            "gsm8k_eval_top1_cpu": gsm_arg.cpu(),
            "full_seq_top1_agree": full_seq_top1_agree,
            "prompts_logits_np": logits_prompts.numpy(),
            "s200_rows": s200_rows,
        }
        del hn_wt2, hn_gsm, hn_prompts, wt2_max, wt2_sumexp, wt2_tgt_lg, gsm_max, gsm_sumexp, gsm_tgt_lg
        if hn_s200_p is not None:
            del hn_s200_p, s200_p_logits, hn_s200_suf, tgt_s200_suf
        return out


def _run_live_gpu_body(dev: Any) -> tuple[dict[str, Any], float]:
    import numpy as np
    import torch
    import torch.nn.functional as f_nn
    from transformers import AutoTokenizer
    from transformers.masking_utils import create_causal_mask, create_sliding_window_causal_mask
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextDecoderLayer, Gemma4TextRotaryEmbedding, KVSharingDict

    t_start = time.monotonic()
    tdir = track_dir()
    prereg_path = tdir / PREREG_FILENAME
    prereg = read_json_strict(prereg_path)
    prereg_sha = file_sha256(prereg_path)
    s193_path = s193_slgb_path()
    _require(file_sha256(s193_path) == str(prereg["s193_baseline"]["slgb_sha256"]), "S193 baseline SHA-256 mismatch", GateFailureError)

    snap = hf_model_snapshot_dir()
    tok = AutoTokenizer.from_pretrained(str(snap), local_files_only=True)
    _require(int(tok.bos_token_id) == GEMMA4_BOS_TOKEN_ID, "Tokenizer BOS mismatch", BosContractError)

    wt2 = build_disjoint_wt2_splits(tok)
    gsm = build_disjoint_gsm8k_splits(tok)
    eval_prompts = build_held_out_eval_prompts(wt2["eval_seqs"], gsm["eval_seqs"])
    canon_prompt = list(prereg["eval_prompts"]["canonical_parity_prompt_ids"])
    all_prompt_seqs = [canon_prompt] + [p["ids"] for p in eval_prompts]
    prompt_lens = [len(s) for s in all_prompt_seqs]
    max_p_len = max(prompt_lens)
    pad_prompts = [s + [GEMMA4_PAD_TOKEN_ID] * (max_p_len - len(s)) for s in all_prompt_seqs]
    s200_suite = build_s200_l_ans_eval_suite(prereg["s200_l_ans_benchmark"], tok)

    all_seqs = wt2["cal_seqs"] + gsm["cal_seqs"] + wt2["eval_seqs"] + gsm["eval_seqs"]
    all_lens = wt2["cal_lens"] + gsm["cal_lens"] + wt2["eval_lens"] + gsm["eval_lens"]
    n_cal = len(wt2["cal_seqs"]) + len(gsm["cal_seqs"])
    n_tot = len(all_seqs)
    cal_sens_n = int(prereg["operator_params"]["cal_sens_seqs"])
    seq_len = WT2_SEQ_LEN

    uniq_toks = sorted(
        {t for s in all_seqs for t in s}
        | {t for s in pad_prompts for t in s}
        | {t for s in s200_suite["all_seqs"] for t in s}
        | {GEMMA4_PAD_TOKEN_ID}
    )

    text_cfg, inv_slide, inv_full = build_e4b_rope_tensors(snap)
    text_cfg._attn_implementation = "eager"
    emb_scale = math.sqrt(float(GEMMA4_HIDDEN_SIZE))
    ple_proj_scale = 1.0 / math.sqrt(float(GEMMA4_HIDDEN_SIZE))
    ple_in_scale = 1.0 / math.sqrt(2.0)

    work_dir = s204_work_dir()
    if work_dir.exists():
        shutil.rmtree(work_dir)
    work_dir.mkdir(parents=True, exist_ok=True)
    slgb_v4_path = s204_release_dir() / "gemma4_e4b_s204_farkas.slgb"
    writer = SlgbV4StreamWriter(slgb_v4_path, work_dir / "v4_stage")

    peak_rss_mib = 0.0
    def _track_rss() -> None:
        nonlocal peak_rss_mib
        with open("/proc/self/status", "r", encoding="utf-8") as f_st:
            for ln in f_st:
                if ln.startswith("VmHWM:"):
                    peak_rss_mib = max(peak_rss_mib, float(ln.split()[1]) / 1024.0)
                    break

    nvml = NvmlEnergyMonitor(device_index=0, sample_hz=100.0)
    total_tokens_gpu = 0
    try:
        with nvml, SafeTensorsPreReader(snap / "model.safetensors") as sf, open(s193_path, "rb") as f_s193:
            _require(sf.header_sha256 == str(prereg["safetensors_header_sha256"]), "safetensors header SHA mismatch", GateFailureError)
            hdr_v3_b = f_s193.read(136)
            hdr_v3 = struct.unpack("<12I4Q4f4i2I3fI", hdr_v3_b)
            _require(hdr_v3[11] == compute_slgb_v3_header_crc32(hdr_v3_b), "S193 .slgb CRC mismatch", GateFailureError)
            v3_nlin, v3_u4, v3_sc, v3_norms = int(hdr_v3[7]), int(hdr_v3[12]), int(hdr_v3[13]), int(hdr_v3[14])
            v3_linears = [struct.unpack("<4I2Q", f_s193.read(32)) for _ in range(v3_nlin)]
            v3_layers = [struct.unpack("<6Iif7Q10I", f_s193.read(128)) for _ in range(GEMMA4_NUM_LAYERS)]
            f_s193.read((GEMMA4_SLIDING_HEAD_DIM // 2 + GEMMA4_GLOBAL_HEAD_DIM // 2) * 4)
            v3_norms_f32 = torch.frombuffer(bytearray(f_s193.read(v3_norms * 4)), dtype=torch.float32)
            v3_u4_base = f_s193.tell()
            v3_sc_base = v3_u4_base + v3_u4 * 16
            v3_lm_desc = v3_linears[LIVE_LINEAR_COUNT]
            v3_ple_desc = v3_linears[LIVE_LINEAR_COUNT - 1]

            rot_h163 = _rot_matrix_torch(dev, torch.float32)
            pos_s_arr = torch.arange(seq_len, device=dev, dtype=torch.float32).view(1, seq_len, 1)
            cos_slide = (pos_s_arr * inv_slide.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_slide = (pos_s_arr * inv_slide.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)
            cos_full = (pos_s_arr * inv_full.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_full = (pos_s_arr * inv_full.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)

            pos_p_arr = torch.arange(max_p_len, device=dev, dtype=torch.float32).view(1, max_p_len, 1)
            cos_ps = (pos_p_arr * inv_slide.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_ps = (pos_p_arr * inv_slide.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)
            cos_pf = (pos_p_arr * inv_full.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_pf = (pos_p_arr * inv_full.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)

            s200_max_l = int(s200_suite["max_len"])
            pos_200 = torch.arange(s200_max_l, device=dev, dtype=torch.float32).view(1, s200_max_l, 1)
            cos_2s = (pos_200 * inv_slide.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_2s = (pos_200 * inv_slide.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)
            cos_2f = (pos_200 * inv_full.to(dev).view(1, 1, -1)).cos().repeat(1, 1, 2)
            sin_2f = (pos_200 * inv_full.to(dev).view(1, 1, -1)).sin().repeat(1, 1, 2)

            emb_ref_map = load_row_subsets_safetensors(sf, "model.language_model.embed_tokens.weight", uniq_toks, chunk_rows=32768)
            ple_map = load_row_subsets_safetensors(sf, "model.language_model.embed_tokens_per_layer.weight", uniq_toks, chunk_rows=16384)
            ple_proj_w_cpu = sf.get_tensor("model.language_model.per_layer_model_projection.weight")
            ple_proj_nw_gpu = sf.get_tensor("model.language_model.per_layer_projection_norm.weight").to(dev)
            final_nw_gpu = sf.get_tensor("model.language_model.norm.weight").to(dev)

            def _emb_lookup_tensor(emap: dict[int, Any], seq_list: Sequence[Sequence[int]]) -> Any:
                out_t = torch.empty((len(seq_list), len(seq_list[0]), GEMMA4_HIDDEN_SIZE), dtype=torch.bfloat16, device="cpu")
                for ri, row in enumerate(seq_list):
                    out_t[ri] = (torch.stack([emap[int(t)] for t in row], dim=0).float() * emb_scale).to(torch.bfloat16)
                return out_t

            h_ref = _emb_lookup_tensor(emb_ref_map, all_seqs)
            h_ref_p = _emb_lookup_tensor(emb_ref_map, pad_prompts)
            h_ref_200 = _emb_lookup_tensor(emb_ref_map, s200_suite["all_seqs"])

            ple_proj_w_gpu = ple_proj_w_cpu.to(dev)
            ple_ref_all = _compute_ple_cpu(h_ref, all_seqs, ple_map, ple_proj_w_gpu, ple_proj_nw_gpu, dev)
            ple_ref_p = _compute_ple_cpu(h_ref_p, pad_prompts, ple_map, ple_proj_w_gpu, ple_proj_nw_gpu, dev, batch_sz=25)
            ple_ref_200 = _compute_ple_cpu(h_ref_200, s200_suite["all_seqs"], ple_map, ple_proj_w_gpu, ple_proj_nw_gpu, dev, batch_sz=32)

            h_ple_cal = torch.zeros((GEMMA4_HIDDEN_SIZE, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.float32)
            for b0 in range(0, n_cal, 16):
                b1 = min(n_cal, b0 + 16)
                mask = torch.zeros((b1 - b0, seq_len), device=dev, dtype=torch.bool)
                for rr in range(b1 - b0):
                    mask[rr, : int(all_lens[b0 + rr])] = True
                xr = rotate_last_dim(h_ref[b0:b1].to(dev).float().reshape(-1, GEMMA4_HIDDEN_SIZE)[mask.reshape(-1)], rot_h163)
                h_ple_cal.addmm_(xr.t(), xr)
                del xr, mask
            h_ple_cal.div_(float(max(1, sum(all_lens[:n_cal]))))
            del ple_proj_w_gpu

            rope_hf = Gemma4TextRotaryEmbedding(text_cfg).to(dev)
            h_hf_p = h_ref_p.to(dev)
            pos_hf = torch.arange(max_p_len, device=dev).unsqueeze(0).expand(len(pad_prompts), max_p_len)
            mask_hf_map = {
                "full_attention": create_causal_mask(config=text_cfg, inputs_embeds=h_hf_p, attention_mask=None, cache=None, position_ids=pos_hf),
                "sliding_attention": create_sliding_window_causal_mask(config=text_cfg, inputs_embeds=h_hf_p, attention_mask=None, cache=None, position_ids=pos_hf),
            }
            kv_hf_shared = KVSharingDict()

            print("[s204 Pass 1] Streaming Ref BF16 + 1/D-floored 4.5bpw quant + cal-only sensitivity...")
            kv_ref: dict[int, Any] = {}
            kv_ref_200: dict[int, Any] = {}
            cal_tensor_stats: list[dict[str, Any]] = []
            cal_layer_gains: list[float] = []
            lin_counter = 0
            gram_denom = int(prereg["operator_params"]["gram_floor_denom"])
            final_nw_sq = (final_nw_gpu.float() ** 2).clamp(min=1e-6)

            for l_idx in range(GEMMA4_NUM_LAYERS):
                is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
                is_full = (l_idx % 6) == 5
                l_type = "full_attention" if is_full else "sliding_attention"
                sw = None if is_full else GEMMA4_SLIDING_WINDOW
                kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else l_idx
                store_kv = l_idx in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL)

                w_cpu = load_single_layer_weights_sf(sf, l_idx)
                with torch.no_grad():
                    layer_hf = Gemma4TextDecoderLayer(text_cfg, layer_idx=l_idx).to(dev, dtype=torch.bfloat16).eval()
                    sd_map = {
                        "input_layernorm.weight": w_cpu["in_nw"], "self_attn.q_norm.weight": w_cpu["q_norm"],
                        "post_attention_layernorm.weight": w_cpu["pa_nw"], "pre_feedforward_layernorm.weight": w_cpu["pf_nw"],
                        "post_feedforward_layernorm.weight": w_cpu["pff_nw"], "post_per_layer_input_norm.weight": w_cpu["ppl_nw"],
                        "layer_scalar": torch.tensor([w_cpu["layer_scalar"]], dtype=torch.bfloat16),
                        "self_attn.q_proj.weight": w_cpu["q_proj"], "self_attn.o_proj.weight": w_cpu["o_proj"],
                        "mlp.gate_proj.weight": w_cpu["gate_proj"], "mlp.up_proj.weight": w_cpu["up_proj"],
                        "mlp.down_proj.weight": w_cpu["down_proj"], "per_layer_input_gate.weight": w_cpu["ple_gate"],
                        "per_layer_projection.weight": w_cpu["ple_proj"],
                    }
                    if not is_shared:
                        sd_map["self_attn.k_norm.weight"] = w_cpu["k_norm"]
                        sd_map["self_attn.k_proj.weight"] = w_cpu["k_proj"]
                        sd_map["self_attn.v_proj.weight"] = w_cpu["v_proj"]
                    layer_hf.load_state_dict(sd_map, strict=True)
                    cos_hp, sin_hp = rope_hf(h_hf_p, pos_hf, l_type)
                    h_hf_p = layer_hf(
                        h_hf_p, per_layer_input=ple_ref_p[:, l_idx, :, :].to(dev),
                        shared_kv_states=kv_hf_shared, position_embeddings=(cos_hp, sin_hp),
                        attention_mask=mask_hf_map[l_type], position_ids=pos_hf,
                    )
                    del layer_hf, sd_map, cos_hp, sin_hp

                w_gpu = {k: (v.to(dev) if isinstance(v, torch.Tensor) else v) for k, v in w_cpu.items()}
                h_ref_in_sens = h_ref[:cal_sens_n].clone()
                h_ref, kv_out, h_act_c = _eval_batches_layer(
                    h_ref, ple_ref_all[:, l_idx, :, :], w_gpu,
                    cos_full if is_full else cos_slide, sin_full if is_full else sin_slide,
                    is_shared, kv_ref.get(kv_slot), sw, dev,
                    collect_hess_rot=rot_h163, cal_valid_lens=all_lens[:n_cal], n_cal_seq=n_cal, store_kv_on_cpu=store_kv,
                )
                total_tokens_gpu += n_tot * seq_len
                if store_kv and kv_out is not None:
                    kv_ref[kv_slot] = kv_out

                h_ref_200, kv_200_out, _ = _eval_batches_layer(
                    h_ref_200, ple_ref_200[:, l_idx, :, :], w_gpu,
                    cos_2f if is_full else cos_2s, sin_2f if is_full else sin_2s,
                    is_shared, kv_ref_200.get(kv_slot), sw, dev, batch_sz=64, store_kv_on_cpu=store_kv,
                )
                total_tokens_gpu += len(s200_suite["all_seqs"]) * s200_max_l
                if store_kv and kv_200_out is not None:
                    kv_ref_200[kv_slot] = kv_200_out

                in_norm = float(h_ref_in_sens.float().pow(2).mean().item())
                out_norm = float(h_ref[:cal_sens_n].float().pow(2).mean().item())
                cal_layer_gains.append(math.sqrt(max(out_norm, 1e-8) / max(in_norm, 1e-8)))

                hess_map = {
                    "q_proj": h_act_c["attn_in"], "k_proj": h_act_c["attn_in"], "v_proj": h_act_c["attn_in"],
                    "o_proj": h_act_c["o_in"], "gate_proj": h_act_c["mlp_in"], "up_proj": h_act_c["mlp_in"],
                    "down_proj": h_act_c["down_in"], "ple_gate": h_act_c["ple_gate_in"], "ple_proj": h_act_c["ple_proj_in"],
                }
                roles = ROLE_ORDER_SHARED if is_shared else ROLE_ORDER_KV
                q4_layer: dict[str, Any] = {}
                with torch.no_grad():
                    for r in roles:
                        qr = quantize_linear_g32_farkas(
                            w_gpu[r], rot_h163, bits=4, h_act_raw=hess_map[r], use_1d_gram_floor=True, gram_denom=gram_denom, pack_bits=True,
                        )
                        q4_layer[r] = {"w_hat_bf16": qr["w_hat_bf16"].cpu(), "w64_np": qr["w64_np"], "sc_u16": qr["sc_u16"], "ecc8_np": qr["ecc8_np"]}
                        # Exact cal-only Gram-weighted projection MSE Tr(dW H dW^T) / Tr(W H W^T) across all cal tokens
                        h_r = hess_map[r]
                        w_ref_rot = rotate_last_dim(w_gpu[r].float(), rot_h163)
                        dw_rot = rotate_last_dim((w_gpu[r] - qr["w_hat_bf16"]).float(), rot_h163)
                        sig_e = float(torch.sum((w_ref_rot @ h_r) * w_ref_rot).item())
                        err_e = float(torch.sum((dw_rot @ h_r) * dw_rot).item())
                        loc_mse = err_e / max(sig_e, 1e-8)
                        if r in ("o_proj", "down_proj", "ple_proj"):
                            nw_col = final_nw_sq.unsqueeze(1)
                            sig_w = float(torch.sum(((w_ref_rot * nw_col) @ h_r) * w_ref_rot).item())
                            err_w = float(torch.sum(((dw_rot * nw_col) @ h_r) * dw_rot).item())
                            w_err = err_w / max(sig_w, 1e-8)
                        else:
                            w_err = loc_mse
                        cal_tensor_stats.append(
                            {
                                "linear_idx": lin_counter,
                                "layer_idx": l_idx,
                                "role": r,
                                "params": int(w_cpu[r].numel()),
                                "cal_local_mse": loc_mse,
                                "cal_weighted_err": w_err,
                            }
                        )
                        lin_counter += 1
                        del qr, w_ref_rot, dw_rot

                torch.save(q4_layer, work_dir / f"q4_L{l_idx:02d}.pt")
                del q4_layer, h_act_c, hess_map, w_cpu, w_gpu, h_ref_in_sens
                _track_rss()
                gc.collect()
                if (l_idx + 1) % 7 == 0 or l_idx == GEMMA4_NUM_LAYERS - 1:
                    print(f"  [Pass 1] L{l_idx:02d}/41 elapsed={time.monotonic() - t_start:.1f}s")

            ple_mod_gpu = ple_proj_w_cpu.to(dev)
            q4_ple_mod = quantize_linear_g32_farkas(ple_mod_gpu, rot_h163, bits=4, h_act_raw=h_ple_cal, use_1d_gram_floor=True, gram_denom=gram_denom, pack_bits=True)
            with torch.no_grad():
                hb_c = h_ref[:cal_sens_n].to(dev)
                yr_p = (f_nn.linear(hb_c, ple_mod_gpu) * ple_proj_scale).float()
                yq_p = (f_nn.linear(hb_c, q4_ple_mod["w_hat_bf16"]) * ple_proj_scale).float()
                ple_mse = float((yr_p - yq_p).pow(2).mean().item()) / max(float(yr_p.pow(2).mean().item()), 1e-8)
                del hb_c, yr_p, yq_p
            cal_tensor_stats.append(
                {
                    "linear_idx": lin_counter,
                    "layer_idx": -1,
                    "role": "per_layer_model_projection",
                    "params": int(ple_proj_w_cpu.numel()),
                    "cal_local_mse": ple_mse,
                    "cal_weighted_err": ple_mse * 2.0,
                }
            )
            ple_mod_lin_idx = lin_counter
            del ple_mod_gpu

            h_lm_cal = torch.zeros((GEMMA4_HIDDEN_SIZE, GEMMA4_HIDDEN_SIZE), device=dev, dtype=torch.float32)
            for b0 in range(0, n_cal, 16):
                b1 = min(n_cal, b0 + 16)
                hn = rms_norm_exact(h_ref[b0:b1].to(dev), final_nw_gpu)
                mask = torch.zeros((b1 - b0, seq_len), device=dev, dtype=torch.bool)
                for rr in range(b1 - b0):
                    mask[rr, : int(all_lens[b0 + rr])] = True
                xr = rotate_last_dim(hn.reshape(-1, GEMMA4_HIDDEN_SIZE)[mask.reshape(-1)].float(), rot_h163)
                h_lm_cal.addmm_(xr.t(), xr)
                del hn, mask, xr
            h_lm_cal.div_(float(max(1, sum(all_lens[:n_cal]))))

            ref_metrics = _eval_lm_head_all_metrics(
                ARM_REF, h_ref, h_hf_p.cpu(), h_ref_200, final_nw_gpu,
                lambda v0, v1: sf.get_slice_rows("model.language_model.embed_tokens.weight", v0, v1).to(dev),
                all_seqs, all_lens, n_cal, WT2_NUM_SEQS, prompt_lens, s200_suite, dev,
            )
            del h_ref, h_ref_p, h_ref_200, h_hf_p, kv_hf_shared, kv_ref, kv_ref_200, rope_hf, pos_hf, mask_hf_map
            gc.collect()

            s193_bytes = int(prereg["s193_baseline"]["slgb_bytes"])
            max_delta_b = int(float(s193_bytes) * float(prereg["operator_params"]["farkas_budget_max_delta_pct"]) / 100.0)
            p44_ctrl = verify_proof44_floor_controls()
            alloc = build_gemma4_farkas_dag_and_allocate(
                cal_tensor_stats, cal_layer_gains, max_delta_bytes=max_delta_b,
                grid_denom=int(prereg["operator_params"]["farkas_cost_grid_denom"]),
            )
            farkas_set = set(alloc["farkas_selected_indices"])
            pareto_set = set(alloc["pareto_selected_indices"])
            shuf_list, shuf_bytes = make_shuffled_null_allocation(
                alloc["items"], alloc["farkas_delta_bytes"], max_delta_b, int(prereg["operator_params"]["shuffled_null_seed"]),
            )
            shuf_set = set(shuf_list)

            print("[s204] Quantizing tied embed_tokens/lm_head with 1/D-floored balanced Gram (alpha=1/16)...")
            d_lm = torch.diag(h_lm_cal).clamp(min=0.0).mean().clamp(min=1e-8)
            h_lm_norm = h_lm_cal / d_lm
            h_emb_bal = (15.0 / 16.0) * torch.eye(GEMMA4_HIDDEN_SIZE, device=dev, dtype=torch.float32) + (1.0 / 16.0) * h_lm_norm
            emb_s204_bin = work_dir / "emb_s204.bin"
            lm_w64_path = work_dir / "lm_w64.bin"
            lm_sc_path = work_dir / "lm_sc.bin"
            lm_ecc_path = work_dir / "lm_ecc.bin"
            emb_s204_map: dict[int, Any] = {}
            emb_s193_map: dict[int, Any] = {}
            uid_t = torch.as_tensor(uniq_toks, dtype=torch.int64)
            with open(emb_s204_bin, "wb") as f_eb, open(lm_w64_path, "wb") as f_lw, open(lm_sc_path, "wb") as f_ls, open(lm_ecc_path, "wb") as f_le:
                for r0 in range(0, GEMMA4_VOCAB_SIZE, 32768):
                    r1 = min(GEMMA4_VOCAB_SIZE, r0 + 32768)
                    sel = uid_t[(uid_t >= r0) & (uid_t < r1)]
                    w_blk = sf.get_slice_rows("model.language_model.embed_tokens.weight", r0, r1).to(dev)
                    qr = quantize_linear_g32_farkas(
                        w_blk, rot_h163, bits=4, h_act_raw=h_emb_bal, use_1d_gram_floor=True, gram_denom=gram_denom, pack_bits=True,
                    )
                    wh = qr["w_hat_bf16"]
                    f_eb.write(wh.cpu().contiguous().view(torch.uint16).numpy().tobytes())
                    f_lw.write(qr["w64_np"].tobytes())
                    f_ls.write(qr["sc_u16"].tobytes())
                    f_le.write(qr["ecc8_np"].tobytes())
                    if sel.numel() > 0:
                        picked = wh[sel.to(dev) - r0].cpu()
                        for uv, rt in zip(sel.tolist(), picked):
                            emb_s204_map[int(uv)] = rt
                        del picked
                    del w_blk, qr, wh
            del h_lm_cal, h_lm_norm, h_emb_bal, uid_t

            s193_rows = _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_lm_desc, uniq_toks, rot_h163, dev).cpu()
            for uv, rt in zip(uniq_toks, s193_rows):
                emb_s193_map[int(uv)] = rt
            del s193_rows

            ple_mod_s193_w = _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_ple_desc, None, rot_h163, dev)
            ple_mod_q8 = None
            if ple_mod_lin_idx in (farkas_set | pareto_set | shuf_set):
                ple_mod_q8 = quantize_linear_g32_farkas(ple_proj_w_cpu.to(dev), rot_h163, bits=8, h_act_raw=h_ple_cal, use_1d_gram_floor=True, gram_denom=gram_denom, pack_bits=True)
            del h_ple_cal

            arm_names = (ARM_S193, ARM_SHUF, ARM_PARETO, ARM_FARKAS)
            s200_arms = {ARM_S193, ARM_FARKAS}
            traj: dict[str, Any] = {}
            traj_p: dict[str, Any] = {}
            traj_200: dict[str, Any] = {}
            ples_all: dict[str, Any] = {}
            ples_p: dict[str, Any] = {}
            ples_200: dict[str, Any] = {}
            prompt_ple_tok_canon = torch.stack([ple_map[int(t)] for t in canon_prompt], dim=0).float() * math.sqrt(float(GEMMA4_PLE_DIM))

            for an in arm_names:
                emap = emb_s193_map if an == ARM_S193 else emb_s204_map
                seq_slice = all_seqs if an == ARM_FARKAS else all_seqs[n_cal:]
                traj[an] = _emb_lookup_tensor(emap, seq_slice)
                traj_p[an] = _emb_lookup_tensor(emap, pad_prompts)
                if an == ARM_S193:
                    pw_use = ple_mod_s193_w
                elif (
                    (an == ARM_FARKAS and ple_mod_lin_idx in farkas_set)
                    or (an == ARM_PARETO and ple_mod_lin_idx in pareto_set)
                    or (an == ARM_SHUF and ple_mod_lin_idx in shuf_set)
                ) and ple_mod_q8 is not None:
                    pw_use = ple_mod_q8["w_hat_bf16"]
                else:
                    pw_use = q4_ple_mod["w_hat_bf16"].to(dev)
                ples_all[an] = _compute_ple_cpu(traj[an], seq_slice, ple_map, pw_use, ple_proj_nw_gpu, dev, batch_sz=32)
                ples_p[an] = _compute_ple_cpu(traj_p[an], pad_prompts, ple_map, pw_use, ple_proj_nw_gpu, dev, batch_sz=25)
                if an in s200_arms:
                    traj_200[an] = _emb_lookup_tensor(emap, s200_suite["all_seqs"])
                    ples_200[an] = _compute_ple_cpu(traj_200[an], s200_suite["all_seqs"], ple_map, pw_use, ple_proj_nw_gpu, dev, batch_sz=64)

            ple_mod_farkas_pack = ple_mod_q8 if (ple_mod_lin_idx in farkas_set and ple_mod_q8 is not None) else q4_ple_mod
            ple_mod_farkas_bits = 8 if (ple_mod_lin_idx in farkas_set and ple_mod_q8 is not None) else 4
            del emb_s204_map, emb_s193_map, emb_ref_map, ple_map, ple_mod_s193_w, ple_proj_w_cpu, ple_mod_q8, q4_ple_mod

            lin_lookup: dict[tuple[int, str], int] = {}
            for st in cal_tensor_stats:
                if int(st["layer_idx"]) >= 0:
                    lin_lookup[(int(st["layer_idx"]), str(st["role"]))] = int(st["linear_idx"])

            print("[s204 Pass 2] Streaming 42 layers across S193, Shuffled, Pareto#15550, S204 Farkas & writing .slgb v4...")
            kv_arms: dict[str, dict[int, Any]] = {an: {} for an in arm_names}
            kv_arms_p: dict[str, dict[int, Any]] = {an: {} for an in arm_names}
            kv_arms_200: dict[str, dict[int, Any]] = {an: {} for an in s200_arms}

            for l_idx in range(GEMMA4_NUM_LAYERS):
                is_shared = l_idx >= GEMMA4_FIRST_SHARED_LAYER
                is_full = (l_idx % 6) == 5
                sw = None if is_full else GEMMA4_SLIDING_WINDOW
                kv_slot = (GEMMA4_KV_STORE_FULL if is_full else GEMMA4_KV_STORE_SLIDING) if is_shared else l_idx
                store_kv = l_idx in (GEMMA4_KV_STORE_SLIDING, GEMMA4_KV_STORE_FULL)
                roles = ROLE_ORDER_SHARED if is_shared else ROLE_ORDER_KV

                q4_layer = torch.load(work_dir / f"q4_L{l_idx:02d}.pt", map_location="cpu", weights_only=False)
                need_q8 = [r for r in roles if lin_lookup[(l_idx, r)] in (farkas_set | pareto_set | shuf_set)]
                need_shuf_q8 = [r for r in roles if lin_lookup[(l_idx, r)] in shuf_set]
                w_cpu = load_single_layer_weights_sf(sf, l_idx)

                for nk in ("in_nw", "q_norm", "pa_nw", "pf_nw", "pff_nw", "ppl_nw"):
                    writer.append_norm_f32(w_cpu[nk])
                if not is_shared:
                    writer.append_norm_f32(w_cpu["k_norm"])
                writer.append_norm_f32(torch.tensor([w_cpu["layer_scalar"]], dtype=torch.float32))

                q8_weights: dict[str, dict[str, Any]] = {}
                shuf_q8_weights: dict[str, Any] = {}
                if need_q8:
                    w_tmp_gpu = {k: (w_cpu[k].to(dev) if isinstance(w_cpu[k], torch.Tensor) else w_cpu[k]) for k in w_cpu}
                    _, _, h_act_q8 = _eval_batches_layer(
                        traj[ARM_FARKAS][:n_cal], ples_all[ARM_FARKAS][:n_cal, l_idx, :, :], w_tmp_gpu,
                        cos_full if is_full else cos_slide, sin_full if is_full else sin_slide,
                        is_shared, kv_arms[ARM_FARKAS].get(kv_slot), sw, dev,
                        collect_hess_rot=rot_h163, cal_valid_lens=all_lens[:n_cal], n_cal_seq=n_cal, store_kv_on_cpu=False,
                    )
                    hess_map_q8 = {
                        "q_proj": h_act_q8["attn_in"], "k_proj": h_act_q8["attn_in"], "v_proj": h_act_q8["attn_in"],
                        "o_proj": h_act_q8["o_in"], "gate_proj": h_act_q8["mlp_in"], "up_proj": h_act_q8["mlp_in"],
                        "down_proj": h_act_q8["down_in"], "ple_gate": h_act_q8["ple_gate_in"], "ple_proj": h_act_q8["ple_proj_in"],
                    }
                    for r in need_q8:
                        q8_weights[r] = quantize_linear_g32_farkas(
                            w_tmp_gpu[r], rot_h163, bits=8, h_act_raw=hess_map_q8[r], use_1d_gram_floor=True, gram_denom=gram_denom,
                            pack_bits=(lin_lookup[(l_idx, r)] in farkas_set),
                        )
                    for r in need_shuf_q8:
                        k_dim = hess_map_q8[r].shape[0]
                        perm_g = torch.Generator(device="cpu").manual_seed(int(prereg["operator_params"]["shuffled_null_seed"]) + l_idx * 17 + ROLE_TO_ID[r])
                        perm_idx = torch.randperm(k_dim, generator=perm_g).to(dev)
                        shuf_q8_weights[r] = quantize_linear_g32_farkas(
                            w_tmp_gpu[r], rot_h163, bits=8, h_act_raw=hess_map_q8[r], use_1d_gram_floor=True, gram_denom=gram_denom,
                            shuffle_diag_perm=perm_idx, pack_bits=False,
                        )["w_hat_bf16"]
                    del w_tmp_gpu, h_act_q8, hess_map_q8

                lay_v3 = v3_layers[l_idx]
                w_s193 = {
                    "in_nw": v3_norms_f32[lay_v3[8] : lay_v3[8] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "q_norm": v3_norms_f32[lay_v3[9] : lay_v3[9] + int(lay_v3[4])].to(dev, dtype=torch.bfloat16),
                    "pa_nw": v3_norms_f32[lay_v3[11] : lay_v3[11] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "pf_nw": v3_norms_f32[lay_v3[12] : lay_v3[12] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "pff_nw": v3_norms_f32[lay_v3[13] : lay_v3[13] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "ppl_nw": v3_norms_f32[lay_v3[14] : lay_v3[14] + GEMMA4_HIDDEN_SIZE].to(dev, dtype=torch.bfloat16),
                    "layer_scalar": float(lay_v3[7]),
                    "q_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[15]], None, rot_h163, dev),
                    "o_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[18]], None, rot_h163, dev),
                    "gate_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[19]], None, rot_h163, dev),
                    "up_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[20]], None, rot_h163, dev),
                    "down_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[21]], None, rot_h163, dev),
                    "ple_gate": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[22]], None, rot_h163, dev),
                    "ple_proj": _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[23]], None, rot_h163, dev),
                }
                if not is_shared:
                    w_s193["k_norm"] = v3_norms_f32[lay_v3[10] : lay_v3[10] + int(lay_v3[4])].to(dev, dtype=torch.bfloat16)
                    w_s193["k_proj"] = _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[16]], None, rot_h163, dev)
                    w_s193["v_proj"] = _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_linears[lay_v3[17]], None, rot_h163, dev)

                w_base_s204 = {k: (v.to(dev) if isinstance(v, torch.Tensor) else v) for k, v in w_cpu.items() if k not in roles}
                for r in roles:
                    w_base_s204[r] = q4_layer[r]["w_hat_bf16"].to(dev)

                for r in roles:
                    li_id = lin_lookup[(l_idx, r)]
                    if li_id in farkas_set:
                        pk, bits_w = q8_weights[r], 8
                    else:
                        pk, bits_w = q4_layer[r], 4
                    rows_w, cols_w = w_cpu[r].shape
                    writer.append_linear(l_idx, ROLE_TO_ID[r], rows_w, cols_w, bits_w, pk["w64_np"], pk["sc_u16"], pk["ecc8_np"])

                for an in arm_names:
                    if an == ARM_S193:
                        w_use = w_s193
                    elif an == ARM_SHUF:
                        w_use = dict(w_base_s204)
                        for r in need_shuf_q8:
                            w_use[r] = shuf_q8_weights[r]
                    else:
                        sel_set = farkas_set if an == ARM_FARKAS else pareto_set
                        w_use = dict(w_base_s204)
                        for r in roles:
                            if lin_lookup[(l_idx, r)] in sel_set:
                                w_use[r] = q8_weights[r]["w_hat_bf16"]

                    traj[an], kv_o, _ = _eval_batches_layer(
                        traj[an], ples_all[an][:, l_idx, :, :], w_use,
                        cos_full if is_full else cos_slide, sin_full if is_full else sin_slide,
                        is_shared, kv_arms[an].get(kv_slot), sw, dev, batch_sz=32, store_kv_on_cpu=store_kv,
                    )
                    total_tokens_gpu += traj[an].shape[0] * seq_len
                    if store_kv and kv_o is not None:
                        kv_arms[an][kv_slot] = kv_o

                    traj_p[an], kv_po, _ = _eval_batches_layer(
                        traj_p[an], ples_p[an][:, l_idx, :, :], w_use,
                        cos_pf if is_full else cos_ps, sin_pf if is_full else sin_ps,
                        is_shared, kv_arms_p[an].get(kv_slot), sw, dev, batch_sz=25, store_kv_on_cpu=store_kv,
                    )
                    total_tokens_gpu += len(pad_prompts) * max_p_len
                    if store_kv and kv_po is not None:
                        kv_arms_p[an][kv_slot] = kv_po

                    if an in s200_arms:
                        traj_200[an], kv_2o, _ = _eval_batches_layer(
                            traj_200[an], ples_200[an][:, l_idx, :, :], w_use,
                            cos_2f if is_full else cos_2s, sin_2f if is_full else sin_2s,
                            is_shared, kv_arms_200[an].get(kv_slot), sw, dev, batch_sz=64, store_kv_on_cpu=store_kv,
                        )
                        total_tokens_gpu += len(s200_suite["all_seqs"]) * s200_max_l
                        if store_kv and kv_2o is not None:
                            kv_arms_200[an][kv_slot] = kv_2o
                    del w_use

                del w_s193, w_base_s204, q4_layer, q8_weights, shuf_q8_weights, w_cpu
                (work_dir / f"q4_L{l_idx:02d}.pt").unlink()
                _track_rss()
                gc.collect()
                if (l_idx + 1) % 7 == 0 or l_idx == GEMMA4_NUM_LAYERS - 1:
                    print(f"  [Pass 2] L{l_idx:02d}/41 elapsed={time.monotonic() - t_start:.1f}s")

            # Append ple_mod, norms, and tied embed_tokens/lm_head to .slgb v4 and finalize
            writer.append_linear(-1, ROLE_TO_ID["per_layer_model_projection"], GEMMA4_NUM_LAYERS * GEMMA4_PLE_DIM, GEMMA4_HIDDEN_SIZE, ple_mod_farkas_bits, ple_mod_farkas_pack["w64_np"], ple_mod_farkas_pack["sc_u16"], ple_mod_farkas_pack["ecc8_np"])
            writer.append_norm_f32(ple_proj_nw_gpu.cpu())
            writer.append_norm_f32(final_nw_gpu.cpu())
            writer.append_linear_from_files(-1, ROLE_TO_ID["embed_tokens"], GEMMA4_VOCAB_SIZE, GEMMA4_HIDDEN_SIZE, 4, lm_w64_path, lm_sc_path, lm_ecc_path)
            for p_rm in (lm_w64_path, lm_sc_path, lm_ecc_path):
                if p_rm.exists():
                    p_rm.unlink()
            del ple_mod_farkas_pack, kv_arms, kv_arms_p, kv_arms_200, ples_all, ples_p, ples_200

            slgb_hdr_stats = writer.finalize(
                inv_slide=inv_slide, inv_full=inv_full, rot_mode=1,
                emb_scale=emb_scale, ple_proj_scale=ple_proj_scale, ple_in_scale=ple_in_scale, softcap=GEMMA4_FINAL_SOFTCAP,
            )

            # Evaluate lm_head metrics across all 4 quantized arms using exact shipped weights
            def _load_emb_s204(v0: int, v1: int) -> Any:
                row_b = GEMMA4_HIDDEN_SIZE * 2
                with open(emb_s204_bin, "rb") as f_e:
                    f_e.seek(v0 * row_b)
                    arr = np.frombuffer(f_e.read((v1 - v0) * row_b), dtype=np.uint16).reshape(v1 - v0, GEMMA4_HIDDEN_SIZE).copy()
                return torch.from_numpy(arr).view(torch.bfloat16).to(dev)

            def _load_emb_s193(v0: int, v1: int) -> Any:
                return _dequant_slgb_v3_rows(f_s193, v3_u4_base, v3_sc_base, v3_lm_desc, list(range(v0, v1)), rot_h163, dev)

            arm_metrics: dict[str, Any] = {}
            for an in arm_names:
                loader = _load_emb_s193 if an == ARM_S193 else _load_emb_s204
                arm_metrics[an] = _eval_lm_head_all_metrics(
                    an, traj[an], traj_p[an], traj_200.get(an), final_nw_gpu, loader,
                    all_seqs, all_lens, n_cal, WT2_NUM_SEQS, prompt_lens,
                    s200_suite if an in s200_arms else None, dev,
                    eval_offset=(n_cal if an == ARM_FARKAS else 0),
                    ref_wt2_eval_top1=ref_metrics["wt2_eval_top1_cpu"],
                    ref_gsm_eval_top1=ref_metrics["gsm8k_eval_top1_cpu"],
                )
            if emb_s204_bin.exists():
                emb_s204_bin.unlink()
            del traj, traj_p, traj_200, final_nw_gpu, ple_proj_nw_gpu

            # Verify .slgb v4 integrity (CRC32 + 100% SECDED72 + SEC/DED/tamper + roundtrip parity)
            slgb_verify = verify_slgb_v4(slgb_v4_path, dev)
            v4_canon_logits = eval_slgb_v4_prompt(slgb_v4_path, canon_prompt, prompt_ple_tok_canon, dev)
            v4_roundtrip_cos = logit_vector_metrics(v4_canon_logits, arm_metrics[ARM_FARKAS]["prompts_logits_np"][0])["cos_sc"]
            _require(v4_roundtrip_cos >= 0.999, f".slgb v4 roundtrip cos {v4_roundtrip_cos} < 0.999", GateFailureError)
            del rot_h163

        nvml_summary = nvml.summary(total_tokens_gpu)
        peak_vram_gib = float(torch.cuda.max_memory_allocated(dev)) / float(1024**3)
        if work_dir.exists():
            shutil.rmtree(work_dir)

        # Compute cosine & paired permutation comparisons
        ref_prompts = ref_metrics["prompts_logits_np"]
        cosine_summary: dict[str, Any] = {}
        per_arm_eval_cos: dict[str, list[float]] = {}
        per_arm_eval_cent: dict[str, list[float]] = {}
        for an in arm_names:
            plg = arm_metrics[an]["prompts_logits_np"]
            c_met = logit_vector_metrics(plg[0], ref_prompts[0])
            ev_cos: list[float] = []
            ev_cent: list[float] = []
            ev_t1 = 0
            for idx in range(1, len(all_prompt_seqs)):
                m_i = logit_vector_metrics(plg[idx], ref_prompts[idx])
                ev_cos.append(float(m_i["cos_sc"]))
                ev_cent.append(float(m_i["cos_cent"]))
                if m_i["top1_match"]:
                    ev_t1 += 1
            per_arm_eval_cos[an] = ev_cos
            per_arm_eval_cent[an] = ev_cent
            cosine_summary[an] = {
                "canonical_cos_sc": float(c_met["cos_sc"]),
                "canonical_cos_cent": float(c_met["cos_cent"]),
                "canonical_max_abs_diff": float(c_met["max_abs_diff"]),
                "canonical_top1_test": int(c_met["top1_test"]),
                "canonical_top1_ref": int(c_met["top1_ref"]),
                "canonical_top1_match": bool(c_met["top1_match"]),
                "canonical_top5_overlap": int(c_met["top5_overlap"]),
                "eval_n_prompts": len(ev_cos),
                "eval_mean_cos_sc": sum(ev_cos) / float(len(ev_cos)),
                "eval_min_cos_sc": min(ev_cos),
                "eval_mean_cos_cent": sum(ev_cent) / float(len(ev_cent)),
                "eval_min_cos_cent": min(ev_cent),
                "eval_top1_agree": float(ev_t1) / float(len(ev_cos)),
            }

        b_iters = int(prereg["operator_params"]["bootstrap_iters"])
        b_seed = int(prereg["operator_params"]["bootstrap_seed"])
        cosine_summary["paired_farkas_vs_s193_cos_sc"] = paired_sign_flip_perm_test(per_arm_eval_cos[ARM_FARKAS], per_arm_eval_cos[ARM_S193], n_iters=b_iters, seed=b_seed)
        cosine_summary["paired_farkas_vs_s193_cos_cent"] = paired_sign_flip_perm_test(per_arm_eval_cent[ARM_FARKAS], per_arm_eval_cent[ARM_S193], n_iters=b_iters, seed=b_seed + 1)
        cosine_summary["paired_farkas_vs_shuf_cos_sc"] = paired_sign_flip_perm_test(per_arm_eval_cos[ARM_FARKAS], per_arm_eval_cos[ARM_SHUF], n_iters=b_iters, seed=b_seed + 2)
        cosine_summary["paired_farkas_vs_shuf_cos_cent"] = paired_sign_flip_perm_test(per_arm_eval_cent[ARM_FARKAS], per_arm_eval_cent[ARM_SHUF], n_iters=b_iters, seed=b_seed + 3)

        nll_metrics: dict[str, Any] = {
            "eval_precision_parity": "exact_slgb_quantized",
            ARM_REF: {"wt2_eval_nll": float(ref_metrics["wt2_eval_nll"]), "gsm8k_eval_nll": float(ref_metrics["gsm8k_eval_nll"])},
        }
        for an in arm_names:
            nll_metrics[an] = {
                "wt2_eval_nll": float(arm_metrics[an]["wt2_eval_nll"]),
                "gsm8k_eval_nll": float(arm_metrics[an]["gsm8k_eval_nll"]),
                "full_seq_top1_agree": float(arm_metrics[an]["full_seq_top1_agree"]),
            }

        l_ans_metrics = {
            ARM_REF: summarize_s200_l_ans_arm(ref_metrics["s200_rows"], None),
            ARM_S193: summarize_s200_l_ans_arm(arm_metrics[ARM_S193]["s200_rows"], ref_metrics["s200_rows"]),
            ARM_FARKAS: summarize_s200_l_ans_arm(arm_metrics[ARM_FARKAS]["s200_rows"], ref_metrics["s200_rows"]),
        }

        delta_pct = (float(slgb_hdr_stats["bytes"] - s193_bytes) / float(s193_bytes)) * 100.0
        farkas_cert_summary = {
            "tower_layers": alloc["tower_layers"],
            "sum_H_total": alloc["sum_H_total"],
            "sum_d_exact": alloc["sum_d_exact"],
            "cohomological_identity_verified": bool(alloc["cohomological_identity_verified"]),
            "zero_overallocation_verified": bool(alloc["zero_overallocation_verified"]),
            "upgraded_count": len(farkas_set),
            "farkas_delta_bytes": int(alloc["farkas_delta_bytes"]),
            "pareto_upgraded_count": len(pareto_set),
            "pareto_delta_bytes": int(alloc["pareto_delta_bytes"]),
            "shuffled_upgraded_count": len(shuf_set),
            "shuffled_delta_bytes": int(shuf_bytes),
            "upgraded_roles_sample": sorted(f"{it.layer_idx}:{it.role}" for it in alloc["items"] if it.linear_idx in farkas_set)[:24],
        }
        diagnosis = {
            "attribution_summary": (
                "Track S193 quantized tied embed_tokens/lm_head using output-only h_lm_cal ActGram-EF (-1.66 dB input lookup loss, 18.78 dB -> 20.44 dB RTN) "
                "and left coupled KV-sharing roots (L22/L23), L0, L41, and ple_mod at uniform 4.5 bpw with unfloored Gram damping, producing a -2.11 global DC logit shift "
                "on near-zero-mean prompts; 1/D-floored balanced embed_tokens (alpha=1/16) + 2-layer 1-cochain Farkas 8.5 bpw peeling resolves both within <= +5% bytes."
            ),
            "s193_canonical_cos_sc": cosine_summary[ARM_S193]["canonical_cos_sc"],
            "s193_canonical_cos_cent": cosine_summary[ARM_S193]["canonical_cos_cent"],
            "s204_canonical_cos_sc": cosine_summary[ARM_FARKAS]["canonical_cos_sc"],
            "s204_canonical_cos_cent": cosine_summary[ARM_FARKAS]["canonical_cos_cent"],
        }
        hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
        hyg_dir = scan_track_text_hygiene(tdir)
        hygiene_status = {**hyg_py, **hyg_dir}

        runtime_stats = {
            "rot_mode": 1,
            "footprint_delta_pct": delta_pct,
            "peak_gpu_vram_gib": peak_vram_gib,
            "peak_cpu_rss_gib": peak_rss_mib / 1024.0,
            "cuda_alloc_after_teardown": 0,
            "wall_s": time.monotonic() - t_start,
            "slgb_v4_filename": slgb_v4_path.name,
            "slgb_v4_sha256": file_sha256(slgb_v4_path),
            "slgb_v4_roundtrip_cos": float(v4_roundtrip_cos),
        }

        verdict = evaluate_s204_verdict(
            prereg, prereg_sha,
            diagnosis=diagnosis,
            farkas_cert_summary=farkas_cert_summary,
            proof44_controls=p44_ctrl,
            cosine_summary=cosine_summary,
            nll_metrics=nll_metrics,
            l_ans_metrics=l_ans_metrics,
            slgb_verify=slgb_verify,
            nvml_telemetry=nvml_summary,
            runtime_stats=runtime_stats,
            hygiene_status=hygiene_status,
        )
        return verdict, peak_vram_gib
    except Exception:
        writer.abort()
        if work_dir.exists():
            shutil.rmtree(work_dir)
        raise


def run_live_gpu() -> int:
    import torch

    _require(torch.cuda.is_available(), "CUDA required for --run-live-gpu", GateFailureError)
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _init_t = torch.empty((1,), device=dev)
    del _init_t
    torch.cuda.reset_peak_memory_stats(dev)
    verdict, _ = _run_live_gpu_body(dev)

    # Flush verdict & report BEFORE isolated teardown check, then refresh dir hygiene over all 4 files
    tdir = track_dir()
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)
    write_text_atomic(tdir / REPORT_FILENAME, render_stage1_report(verdict))
    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)
    verdict = {**verdict, "hygiene_status": {**hyg_py, **hyg_dir}}
    write_json_atomic(tdir / VERDICT_FILENAME, verdict)

    gc.collect()
    torch.cuda.empty_cache()
    alloc_after = int(torch.cuda.memory_allocated(dev))
    _require(alloc_after == 0, f"CUDA allocation remaining after teardown: {alloc_after} B", GateFailureError)
    print(json.dumps({
        "decision": verdict["decision"],
        "kill_gates": verdict["kill_gates"],
        "s193_canon_cos": verdict["cosine_summary"][ARM_S193]["canonical_cos_sc"],
        "s204_canon_cos": verdict["cosine_summary"][ARM_FARKAS]["canonical_cos_sc"],
        "s204_eval_mean_cos": verdict["cosine_summary"][ARM_FARKAS]["eval_mean_cos_sc"],
        "wt2_eval": verdict["nll_metrics"][ARM_FARKAS]["wt2_eval_nll"],
        "gsm8k_eval": verdict["nll_metrics"][ARM_FARKAS]["gsm8k_eval_nll"],
        "footprint_delta_pct": verdict["runtime_stats"]["footprint_delta_pct"],
        "peak_vram_gib": verdict["runtime_stats"]["peak_gpu_vram_gib"],
        "cuda_alloc_after": alloc_after,
    }, indent=2))
    return 0


def run_check_verdict() -> int:
    tdir = track_dir()
    prereg = read_json_strict(tdir / PREREG_FILENAME)
    prereg_sha = file_sha256(tdir / PREREG_FILENAME)
    verdict = read_json_strict(tdir / VERDICT_FILENAME)
    report_txt = read_regular_bytes_nofollow(tdir / REPORT_FILENAME).decode("utf-8")

    _require(verdict["prereg_sha256"] == prereg_sha, "PREREG SHA-256 mismatch", GateFailureError)
    hyg_py = scan_python_ast_and_hygiene(Path(__file__).resolve())
    hyg_dir = scan_track_text_hygiene(tdir)
    p44_re = verify_proof44_floor_controls()
    _require(p44_re == verdict["proof44_controls"], "PROOF.md s4.4 controls mismatch", GateFailureError)

    rederived = evaluate_s204_verdict(
        prereg,
        prereg_sha,
        diagnosis=verdict["diagnosis"],
        farkas_cert_summary=verdict["farkas_cert_summary"],
        proof44_controls=p44_re,
        cosine_summary=verdict["cosine_summary"],
        nll_metrics=verdict["nll_metrics"],
        l_ans_metrics=verdict["l_ans_metrics"],
        slgb_verify=verdict["slgb_verify"],
        nvml_telemetry=verdict["nvml_telemetry"],
        runtime_stats=verdict["runtime_stats"],
        hygiene_status={**hyg_py, **hyg_dir},
    )
    _require(rederived == verdict, "Rederived verdict != STAGE1_VERDICT.json", GateFailureError)
    rendered = render_stage1_report(rederived)
    _require(rendered == report_txt, "Rendered report != STAGE1_REPORT.md", GateFailureError)

    out = {
        "check_status": "PASS",
        "decision": rederived["decision"],
        "kill_gates": rederived["kill_gates"],
        "prereg_sha256": prereg_sha,
        "verdict_sha256": file_sha256(tdir / VERDICT_FILENAME),
        "report_sha256": file_sha256(tdir / REPORT_FILENAME),
        "hygiene": {**hyg_py, **hyg_dir},
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S204 (EXP-Q96) Gemma-4-E4B-it Farkas Peeling")
    parser.add_argument("--cpu-selftest", action="store_true")
    parser.add_argument("--torch-selftest", action="store_true")
    parser.add_argument("--run-live-gpu", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args(argv)
    modes = [args.cpu_selftest, args.torch_selftest, args.run_live_gpu, args.check]
    _require(sum(1 for m in modes if m) == 1, "Specify exactly one mode flag", GateFailureError)
    if args.cpu_selftest:
        return run_cpu_selftest()
    if args.torch_selftest:
        return run_torch_selftest()
    if args.run_live_gpu:
        return run_live_gpu()
    return run_check_verdict()


if __name__ == "__main__":
    raise SystemExit(main())
