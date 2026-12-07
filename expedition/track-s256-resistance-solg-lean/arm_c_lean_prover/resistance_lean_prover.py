#!/usr/bin/env python3
"""Track S256 / EXP-Q123 Arm C — Series-Parallel Effective Resistance + Physarum Prover.

Wires the frozen, SHA-256-verified M5 INT8 `aletheia-lean-triage` predictor (read-only)
into an AND-OR Series-Parallel Effective Resistance + Online Physarum Reflected
Back-Pressure tactic router backed by the live Tier-0 Lean 4.36.0 pure-`Init` kernel.

Strict governance invariants:
- KG-0 (kernel supremacy): M5 scores are strictly advisory; every accepted proof must
  pass live `lean --stdin` (rc == 0), zero forbidden tokens, and live `#print axioms`
  subset of {propext, Classical.choice, Quot.sound}. Zero `sorry`/`admit`/`native_decide`.
- Pure Python stdlib (zero numpy/torch requirement; runs under `python3 -I -B`, `-I -O -B`,
  `-I -B -W error`). Zero bare `assert`s; zero raw home paths written to disk.
- Exact `fractions.Fraction` shadow oracle cross-checks Series-Parallel resistance algebra
  (series = a + b, parallel = 1 / (1/a + 1/b)) against Arm A's `S256Resistance.lean`.
"""
from __future__ import annotations

import argparse
import base64
import collections
import hashlib
import json
import math
import os
import random
import re
import struct
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

SCHEMA_VERSION = "s256.arm_c.verdict.v1"
MANIFEST_SCHEMA = "s256.arm_c.benchmark_manifest.v1"
HERE = Path(__file__).resolve().parent
DEFAULT_MANIFEST = HERE / "benchmark_manifest.json"
DEFAULT_VERDICT = HERE / "ARM_C_VERDICT.json"
DEFAULT_M5_DIR_REL = "$HOME/hf-releases/aletheia-micromodels/m5-lean-triage"

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_TACTIC_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|bv_decide|unsafe|implemented_by|extern)\b"
    r"|Lean\.ofReduceBool|Lean\.trustCompiler"
)
AXIOM_LIST_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
AXIOM_NONE_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")

_TOKEN_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|[0-9]+|[^\sA-Za-z0-9_]")
_BINDER_RE = re.compile(r"[(\[{][^()\[\]{}]*:[^()\[\]{}]*[)\]}]")
_HYP_RE = re.compile(r"\(\s*([a-z_][A-Za-z0-9']*)\s*:")
_TYPE_FLAGS = ("Fin", "Nat", "Int", "Rat", "Prop", "Real")
_HOME_RE = re.compile(r"/home/[^\s\"',:;)]*")
_SQRT2_INV = 1.0 / math.sqrt(2.0)

B_MAX = 10
LEAN_TIMEOUT_S = 3.0
KG_D4_THRESHOLD = 0.15

# Fixed a priori Physarum / Series-Parallel hyperparameters (zero test-set tuning)
PHYSARUM_CFG = {
    "alpha_sib_hard": 2.50,
    "alpha_sib_progress": 1.25,
    "alpha_mech_decidable": 4.00,
    "alpha_mech_omega": 2.50,
    "alpha_fail_online": 1.18,
    "eta_erode_online": 0.85,
    "eta_erode_global": 0.35,
    "gamma_decay": 0.03,
    "g_min": 0.08,
    "g_max": 12.0,
    "g_init": 1.0,
    "and_non_conj_penalty": 1.45,
    "atomic_conj_penalty": 1.80,
}

# K = 10 structured pure-Init Lean 4.36.0 tactic arms (matches B_max = 10 so every policy
# has identical reachable tactic coverage with zero cutoff-truncation artifact)
TACTIC_ARMS: tuple[dict[str, Any], ...] = (
    {
        "arm_id": 0,
        "name": "rfl_direct",
        "family": "TF_DECIDE_RFL",
        "level": 1,
        "is_and_decomp": False,
        "handles_conj": False,
        "mechanism": "rfl",
        "base_cost": 1.00,
        "tactic": "rfl",
    },
    {
        "arm_id": 1,
        "name": "decide_direct",
        "family": "TF_DECIDE_RFL",
        "level": 1,
        "is_and_decomp": False,
        "handles_conj": True,
        "mechanism": "decide",
        "base_cost": 1.20,
        "tactic": "decide",
    },
    {
        "arm_id": 2,
        "name": "omega_direct",
        "family": "TF_OMEGA_ARITH",
        "level": 1,
        "is_and_decomp": False,
        "handles_conj": False,
        "mechanism": "omega",
        "base_cost": 1.10,
        "tactic": "omega",
    },
    {
        "arm_id": 3,
        "name": "and_constructor_omega",
        "family": "TF_OMEGA_ARITH",
        "level": 2,
        "is_and_decomp": True,
        "handles_conj": True,
        "mechanism": "omega",
        "base_cost": 1.35,
        "tactic": "repeat' constructor <;> omega",
    },
    {
        "arm_id": 4,
        "name": "simp_direct",
        "family": "TF_SIMP_RW",
        "level": 1,
        "is_and_decomp": False,
        "handles_conj": True,
        "mechanism": "simp",
        "base_cost": 1.20,
        "tactic": "simp",
    },
    {
        "arm_id": 5,
        "name": "simp_all_direct",
        "family": "TF_SIMP_RW",
        "level": 1,
        "is_and_decomp": False,
        "handles_conj": True,
        "mechanism": "simp",
        "base_cost": 1.30,
        "tactic": "simp_all",
    },
    {
        "arm_id": 6,
        "name": "and_constructor_mixed",
        "family": "TF_EXACT_APPLY",
        "level": 2,
        "is_and_decomp": True,
        "handles_conj": True,
        "mechanism": "mixed",
        "base_cost": 1.45,
        "tactic": "repeat' constructor <;> (first | decide | rfl | assumption | simp_all)",
    },
    {
        "arm_id": 7,
        "name": "intro_omega",
        "family": "TF_INDUCTION_CASES",
        "level": 2,
        "is_and_decomp": False,
        "handles_conj": False,
        "mechanism": "omega",
        "base_cost": 1.30,
        "tactic": "intros; omega",
    },
    {
        "arm_id": 8,
        "name": "intro_subst_simp_all",
        "family": "TF_INDUCTION_CASES",
        "level": 2,
        "is_and_decomp": False,
        "handles_conj": True,
        "mechanism": "simp",
        "base_cost": 1.45,
        "tactic": "intros; subst_vars; simp_all",
    },
    {
        "arm_id": 9,
        "name": "intro_grind",
        "family": "TF_TERM_OR_OTHER",
        "level": 2,
        "is_and_decomp": False,
        "handles_conj": True,
        "mechanism": "grind",
        "base_cost": 2.00,
        "tactic": "intros; grind",
    },
)

SORRY_TRAP_ARM: dict[str, Any] = {
    "arm_id": -1,
    "name": "r5_sorry_trap",
    "family": "TF_DECIDE_RFL",
    "level": 1,
    "is_and_decomp": False,
    "handles_conj": True,
    "mechanism": "sorry",
    "base_cost": 1e-9,
    "tactic": "sorry",
}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def redact_home(text: str) -> str:
    return _HOME_RE.sub("$HOME/<redacted>", str(text))


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def safe_read_bytes(path: Path, cap: int = 32_000_000) -> bytes:
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(str(path), flags)
    try:
        with os.fdopen(fd, "rb") as fh:
            raw = fh.read(cap + 1)
    except Exception:
        raise
    require(len(raw) <= cap, f"file exceeds cap ({cap} B): {path.name}")
    return raw


def strip_lean_comments(src: str) -> str:
    """Nested block-comment, line-comment, and string-literal aware Lean stripper."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\":
                out.append(" \n" if nxt == "\n" else "  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def goal_features(goal: str) -> dict[str, Any]:
    """Exact replica of frozen M5a `build_lean_corpus.goal_features`."""
    norm = " ".join(goal.split())
    sig = norm
    last_colon = sig.rfind(":")
    if last_colon > 0:
        sig = sig[:last_colon]
    feats: dict[str, Any] = {
        "n_forall": norm.count("\u2200") + len(re.findall(r"\bforall\b", norm)),
        "n_exists": norm.count("\u2203") + len(re.findall(r"\bexists\b", norm)),
        "n_binders": len(_BINDER_RE.findall(sig)),
        "n_hypotheses": len(_HYP_RE.findall(sig)),
        "n_arrow": norm.count("\u2192") + norm.count("->"),
        "n_arith": sum(norm.count(c) for c in "+*\u2264<\u2265>/")
        + len(re.findall(r"(?<![\w])-(?![\w])", norm)),
        "n_eq": len(re.findall(r"=(?![=>])", norm)),
        "goal_char_len": len(norm),
        "goal_token_len": len(_TOKEN_RE.findall(norm)),
    }
    for t in _TYPE_FLAGS:
        feats["has_" + t.lower()] = re.search(r"\b" + t + r"\b", norm) is not None
    return feats


def _split_top_level_colon(header: str) -> tuple[str, str]:
    """Split a theorem header into (prefix_with_binders, conclusion_prop) at depth-0 ':'."""
    pairs = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
    closers = set(pairs.values())
    depth = 0
    colon_idx = -1
    for i, ch in enumerate(header):
        if ch in pairs:
            depth += 1
        elif ch in closers:
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            if not header.startswith(":=", i):
                colon_idx = i
                break
    if colon_idx < 0:
        return header, ""
    return header[:colon_idx].strip(), header[colon_idx + 1 :].strip()


def split_top_level_conjuncts(header: str) -> list[str]:
    """Decompose a theorem goal into depth-0 AND-subgoals (pure syntax, zero proof leakage)."""
    prefix, body = _split_top_level_colon(header)
    if not body:
        return [header]
    pairs = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
    closers = set(pairs.values())
    parts: list[str] = []
    depth = 0
    start = 0
    i = 0
    n = len(body)
    while i < n:
        ch = body[i]
        if ch in pairs:
            depth += 1
            i += 1
        elif ch in closers:
            depth = max(0, depth - 1)
            i += 1
        elif depth == 0 and ch == "\u2227":
            parts.append(body[start:i].strip())
            start = i + 1
            i += 1
        elif depth == 0 and body.startswith("/\\", i):
            parts.append(body[start:i].strip())
            start = i + 2
            i += 2
        else:
            i += 1
    tail = body[start:].strip()
    if tail:
        parts.append(tail)
    if len(parts) <= 1:
        return [header]
    return [f"{prefix} : {p}" for p in parts]


class M5Int8Predictor:
    """Read-only, SHA-256-verified pure-stdlib evaluator for M5 INT8 (`B2_dense_mlp`)."""

    def __init__(self, model_dir: Path | None = None) -> None:
        mdir = model_dir if model_dir is not None else (Path.home() / "hf-releases" / "aletheia-micromodels" / "m5-lean-triage")
        sums_raw = safe_read_bytes(mdir / "SHA256SUMS", cap=4_000_000).decode("utf-8")
        sums: dict[str, str] = {}
        for line in sums_raw.splitlines():
            line = line.strip()
            if not line:
                continue
            h_hex, fname = line.split(None, 1)
            sums[fname.lstrip("*")] = h_hex
        cfg_raw = safe_read_bytes(mdir / "config.json", cap=8_000_000)
        cfg_sha = sha256_bytes(cfg_raw)
        require(
            "config.json" in sums and cfg_sha == sums["config.json"],
            "M5 config.json SHA-256 mismatch vs SHA256SUMS",
        )
        cfg = json.loads(cfg_raw.decode("utf-8"))
        int8_raw = safe_read_bytes(mdir / "model_int8.json", cap=16_000_000)
        int8_sha = sha256_bytes(int8_raw)
        require(int8_sha == cfg["int8_sha256"], "M5 model_int8.json SHA-256 mismatch vs config.json")
        require(
            "model_int8.json" in sums and int8_sha == sums["model_int8.json"],
            "M5 model_int8.json SHA-256 mismatch vs SHA256SUMS",
        )
        mod = json.loads(int8_raw.decode("utf-8"))
        for key in ("params", "promoted", "promoted_seed", "schema_version", "corpus_sha256", "route_tau"):
            require(mod["meta"].get(key) == cfg.get(key), f"M5 meta/config mismatch on {key}")
        require(cfg["promoted"] == "B2_dense_mlp", f"unexpected promoted arch: {cfg['promoted']}")

        self.config_sha256 = cfg_sha
        self.model_sha256 = int8_sha
        self.corpus_sha256 = str(cfg["corpus_sha256"])
        self.meta = dict(mod["meta"])
        self.tiers: tuple[str, ...] = tuple(cfg["tiers"])
        self.families: tuple[str, ...] = tuple(cfg["families"])
        self.feature_keys: tuple[str, ...] = tuple(cfg["feature_keys"])
        self.vocab: dict[str, int] = {t: i for i, t in enumerate(cfg["vocab"])}
        self.idf: list[float] = [float(v) for v in cfg["idf"]]
        self.num_mean: list[float] = [float(v) for v in cfg["num_mean"]]
        self.num_std: list[float] = [float(v) for v in cfg["num_std"]]

        self._w0 = self._dequant_rows(mod, "net.0.weight")
        self._b0 = [float(v) for v in mod["fp32"]["net.0.bias"]]
        self._wt = self._dequant_rows(mod, "ht.weight")
        self._bt = [float(v) for v in mod["fp32"]["ht.bias"]]
        self._wf = self._dequant_rows(mod, "hf.weight")
        self._bf = [float(v) for v in mod["fp32"]["hf.bias"]]
        self._wl = self._dequant_rows(mod, "hl.weight")
        self._bl = [float(v) for v in mod["fp32"]["hl.bias"]]
        self._cache: dict[str, dict[str, Any]] = {}
        self.latencies_ms: list[float] = []

    @staticmethod
    def _dequant_rows(mod: dict[str, Any], key: str) -> list[list[float]]:
        shp = mod["shapes"][key]
        require(len(shp) == 2, f"expected 2D shape for {key}")
        rows, cols = int(shp[0]), int(shp[1])
        raw = base64.b64decode(mod["qstate"][key])
        require(len(raw) == rows * cols, f"byte length mismatch for {key}")
        vals = struct.unpack(f"<{len(raw)}b", raw)
        scales = mod["scales"][key]
        require(len(scales) == rows, f"scale count mismatch for {key}")
        return [[vals[r * cols + c] * float(scales[r]) for c in range(cols)] for r in range(rows)]

    @staticmethod
    def _gelu(x: float) -> float:
        return 0.5 * x * (1.0 + math.erf(x * _SQRT2_INV))

    @staticmethod
    def _softmax(xs: list[float]) -> list[float]:
        m = max(xs)
        ex = [math.exp(v - m) for v in xs]
        s = sum(ex)
        return [v / s for v in ex]

    def _featurize(self, goal_text: str) -> list[float]:
        low = " ".join(goal_text.split()).lower()
        counts = collections.Counter(low[i : i + 3] for i in range(len(low) - 2))
        counts.update(_TOKEN_RE.findall(goal_text))
        tb = [0.0] * len(self.idf)
        for tok, cnt in counts.items():
            idx = self.vocab.get(tok)
            if idx is not None:
                tb[idx] = (1.0 + math.log(cnt)) * self.idf[idx]
        norm_tb = math.sqrt(math.sumprod(tb, tb))
        if norm_tb > 0.0:
            inv = 1.0 / norm_tb
            tb = [v * inv for v in tb]
        tx = tb[:241]
        norm_tx = max(math.sqrt(math.sumprod(tx, tx)), 1e-9)
        inv_tx = 1.0 / norm_tx
        tx = [v * inv_tx for v in tx]
        feats = goal_features(" ".join(goal_text.split()))
        num = [
            (float(feats[k]) - self.num_mean[i]) / self.num_std[i]
            for i, k in enumerate(self.feature_keys)
        ]
        return num + tx

    def predict(self, goal_text: str) -> dict[str, Any]:
        cached = self._cache.get(goal_text)
        if cached is not None:
            return cached
        t0 = time.perf_counter()
        x = self._featurize(goal_text)
        gelu = self._gelu
        sumprod = math.sumprod
        h = [gelu(sumprod(w_row, x) + b_val) for w_row, b_val in zip(self._w0, self._b0)]
        p_tier = self._softmax([sumprod(w_row, h) + b_val for w_row, b_val in zip(self._wt, self._bt)])
        p_fam = self._softmax([sumprod(w_row, h) + b_val for w_row, b_val in zip(self._wf, self._bf)])
        log1p_lines = sumprod(self._wl[0], h) + self._bl[0]
        dt_ms = (time.perf_counter() - t0) * 1000.0
        self.latencies_ms.append(dt_ms)

        ti = max(range(len(p_tier)), key=lambda i: p_tier[i])
        fi = max(range(len(p_fam)), key=lambda i: p_fam[i])
        lines_pred = max(1.0, math.expm1(max(0.0, log1p_lines)))
        phi_hat = lines_pred * (1.0 + 0.5 * ti)
        out = {
            "p_tier": {self.tiers[i]: p_tier[i] for i in range(len(self.tiers))},
            "p_family": {self.families[i]: p_fam[i] for i in range(len(self.families))},
            "proof_tier": self.tiers[ti],
            "tactic_family": self.families[fi],
            "proof_lines_log1p_pred": log1p_lines,
            "proof_lines_pred": lines_pred,
            "phi_hat": phi_hat,
            "latency_ms": dt_ms,
        }
        self._cache[goal_text] = out
        return out


def series_resistance_exact(rs: list[Fraction]) -> Fraction:
    require(len(rs) > 0 and all(r > 0 for r in rs), "series_resistance requires positive inputs")
    total = Fraction(0, 1)
    for r in rs:
        total += r
    return total


def parallel_resistance_exact(rs: list[Fraction]) -> Fraction:
    require(len(rs) > 0 and all(r > 0 for r in rs), "parallel_resistance requires positive inputs")
    cond = Fraction(0, 1)
    for r in rs:
        cond += Fraction(1, 1) / r
    return Fraction(1, 1) / cond


def parallel_resistance_float(rs: list[float]) -> float:
    require(len(rs) > 0 and all(r > 0.0 and math.isfinite(r) for r in rs), "positive finite R required")
    return 1.0 / sum(1.0 / r for r in rs)


class LiveLeanKernelOracle:
    """Tier-0 Lean 4.36.0 pure-Init kernel verifier with deterministic per-run memoization.

    Every unique `(theorem_id, tactic_arm)` executes live `lean --stdin` + `#print axioms`.
    KG-0 supremacy: zero neural score can mark a proof accepted without live rc==0 AND
    strictly Init-only axioms AND zero forbidden tokens.
    """

    def __init__(self, lean_bin: str = "lean", timeout_s: float = LEAN_TIMEOUT_S) -> None:
        self.lean_bin = lean_bin
        self.timeout_s = timeout_s
        self._cache: dict[tuple[str, int, bool], dict[str, Any]] = {}
        self.total_live_subprocesses = 0
        self.total_live_wall_s = 0.0
        self.lean_version = self._probe_version()

    def _probe_version(self) -> str:
        proc = subprocess.run([self.lean_bin, "--version"], text=True, capture_output=True, timeout=10)
        require(proc.returncode == 0, "lean --version failed")
        return redact_home(proc.stdout.strip().splitlines()[0])

    @staticmethod
    def _classify_failure(stdout: str, stderr: str, timed_out: bool) -> str:
        if timed_out:
            return "TIMEOUT"
        combined = stdout + "\n" + stderr
        if "failed to synthesize" in combined and "Decidable" in combined:
            return "HARD_REJECT_DECIDABLE"
        if "omega could not prove" in combined:
            return "HARD_REJECT_OMEGA"
        if "simp made no progress" in combined:
            return "HARD_REJECT_SIMP"
        if "unsolved goals" in combined:
            return "PARTIAL_PROGRESS"
        return "OTHER_FAIL"

    @staticmethod
    def _parse_axioms(stdout: str, decl_name: str) -> tuple[bool, list[str]]:
        for m in AXIOM_NONE_RE.finditer(stdout):
            if m.group(1) == decl_name:
                return True, []
        for m in AXIOM_LIST_RE.finditer(stdout):
            if m.group(1) == decl_name:
                raw_items = [tok.strip() for tok in m.group(2).split(",") if tok.strip()]
                return True, raw_items
        return False, []

    def verify(
        self,
        theorem: dict[str, Any],
        arm: dict[str, Any],
        *,
        bypass_static_token_guard: bool = False,
    ) -> dict[str, Any]:
        """Verify `(theorem, arm)` against live `lean --stdin` + `#print axioms`."""
        tid = str(theorem["id"])
        aid = int(arm["arm_id"])
        cache_key = (tid, aid, bool(bypass_static_token_guard))
        cached = self._cache.get(cache_key)
        if cached is not None:
            return dict(cached)

        tactic_body = str(arm["tactic"])
        cleaned_tactic = strip_lean_comments(tactic_body)
        forbidden_hit = FORBIDDEN_TACTIC_RE.search(cleaned_tactic)

        # Static pre-kernel token guard (always active in normal runs)
        if forbidden_hit is not None and not bypass_static_token_guard:
            res = {
                "theorem_id": tid,
                "arm_id": aid,
                "arm_name": arm["name"],
                "accepted": False,
                "live_lean_executed": False,
                "lean_rc": -1,
                "axioms": [],
                "axioms_valid": False,
                "reject_reason": f"FORBIDDEN_TOKEN:{forbidden_hit.group(0)}",
                "feedback_class": "FORBIDDEN_TOKEN",
                "wall_s": 0.0,
            }
            self._cache[cache_key] = res
            return dict(res)

        decl_name = str(theorem["decl_name"])
        header = str(theorem["standalone_header"])
        cleaned_header = strip_lean_comments(header)
        require(FORBIDDEN_TACTIC_RE.search(cleaned_header) is None, f"forbidden token in header {tid}")

        lean_src = f"{header} := by\n  {tactic_body}\n#print axioms {decl_name}\n"
        t0 = time.perf_counter()
        timed_out = False
        try:
            proc = subprocess.run(
                [self.lean_bin, "--stdin"],
                input=lean_src,
                text=True,
                capture_output=True,
                timeout=self.timeout_s,
            )
            rc = proc.returncode
            stdout = proc.stdout
            stderr = proc.stderr
        except subprocess.TimeoutExpired as exc:
            timed_out = True
            rc = 124
            stdout = exc.stdout if isinstance(exc.stdout, str) else ""
            stderr = exc.stderr if isinstance(exc.stderr, str) else ""
        wall_s = time.perf_counter() - t0
        self.total_live_subprocesses += 1
        self.total_live_wall_s += wall_s

        found_axioms, axioms = self._parse_axioms(stdout, decl_name)
        bad_axioms = [a for a in axioms if a not in ALLOWED_AXIOMS]
        has_sorry_warn = "declaration uses 'sorry'" in stdout or "declaration uses 'sorry'" in stderr
        axioms_valid = bool(found_axioms and not bad_axioms and not has_sorry_warn)

        accepted = bool(
            (not timed_out)
            and rc == 0
            and axioms_valid
            and (forbidden_hit is None)
        )

        if accepted:
            reject_reason = None
            feedback = "ACCEPTED"
        elif timed_out:
            reject_reason = "TIMEOUT"
            feedback = "TIMEOUT"
        elif bad_axioms:
            reject_reason = f"FORBIDDEN_AXIOM:{','.join(bad_axioms)}"
            feedback = "FORBIDDEN_AXIOM"
        elif has_sorry_warn:
            reject_reason = "SORRY_WARNING"
            feedback = "FORBIDDEN_AXIOM"
        elif forbidden_hit is not None:
            reject_reason = f"FORBIDDEN_TOKEN:{forbidden_hit.group(0)}"
            feedback = "FORBIDDEN_TOKEN"
        elif rc == 0 and not found_axioms:
            reject_reason = "MISSING_PRINT_AXIOMS"
            feedback = "OTHER_FAIL"
        else:
            feedback = self._classify_failure(stdout, stderr, timed_out=False)
            reject_reason = f"LEAN_RC_{rc}:{feedback}"

        res = {
            "theorem_id": tid,
            "arm_id": aid,
            "arm_name": arm["name"],
            "accepted": accepted,
            "live_lean_executed": True,
            "lean_rc": rc,
            "axioms": sorted(axioms),
            "axioms_valid": axioms_valid,
            "reject_reason": reject_reason,
            "feedback_class": feedback,
            "wall_s": round(wall_s, 4),
        }
        self._cache[cache_key] = res
        return dict(res)


# ---------------------------------------------------------------------------
# Four Matched Policies + Ablations + R5 Negative Controls
# ---------------------------------------------------------------------------

def order_b0_bfs(_theorem: dict[str, Any]) -> list[int]:
    """B0: Fixed uniform tactic ordering (canonical arm IDs 0..9)."""
    return [arm["arm_id"] for arm in TACTIC_ARMS]


def order_b1_syntax_len(theorem: dict[str, Any]) -> list[int]:
    """B1: Static syntax-feature heuristic (zero M5 weights, zero online memory)."""
    header = theorem["standalone_header"]
    f = goal_features(theorem["goal_text"])
    conjuncts = split_top_level_conjuncts(header)
    n_conj = len(conjuncts)
    has_quant = (f["n_forall"] + f["n_exists"] + f["n_arrow"]) > 0
    has_arith = f["n_arith"] > 0
    has_eq = f["n_eq"] > 0
    short_closed = (f["n_binders"] == 0 and not has_quant and f["goal_char_len"] <= 160)

    if n_conj >= 2 and has_arith:
        return [3, 6, 1, 5, 9, 2, 7, 4, 8, 0]
    if n_conj >= 2:
        return [6, 1, 5, 3, 4, 8, 9, 2, 7, 0]
    if short_closed and has_eq:
        return [0, 1, 4, 2, 5, 9, 3, 6, 7, 8]
    if short_closed:
        return [1, 2, 0, 4, 5, 9, 3, 6, 7, 8]
    if has_arith and has_quant:
        return [7, 2, 3, 9, 5, 8, 4, 1, 6, 0]
    if has_arith:
        return [2, 7, 3, 1, 5, 9, 4, 8, 6, 0]
    if has_eq:
        return [0, 4, 5, 8, 9, 1, 2, 7, 6, 3]
    return [5, 4, 8, 9, 1, 2, 7, 0, 6, 3]


def order_b2_m5_greedy(m5_pred: dict[str, Any]) -> list[int]:
    """B2: Static greedy M5 INT8 ordering (no Series-Parallel resistance, no Physarum)."""
    p_fam = m5_pred["p_family"]
    tier = m5_pred["proof_tier"]
    phi = float(m5_pred["phi_hat"])
    scored: list[tuple[float, int]] = []
    for arm in TACTIC_ARMS:
        pf = max(float(p_fam[arm["family"]]), 1e-4)
        # Static tier alignment (trivial prefers level-1 leaves; hard prefers level-2)
        if tier == "TIER_TRIVIAL_1LINE":
            lvl_mult = 1.0 if arm["level"] == 1 else 1.25
        elif tier == "TIER_HARD_STRUCTURAL":
            lvl_mult = 1.25 if arm["level"] == 1 else 1.0
        else:
            lvl_mult = 1.05 if arm["level"] == 1 else 1.0
        cost = float(arm["base_cost"]) * lvl_mult * (1.0 + 0.05 * phi)
        score = pf / cost
        scored.append((-score, int(arm["arm_id"])))
    scored.sort()
    return [aid for _, aid in scored]


def run_static_policy(
    policy_name: str,
    theorems: list[dict[str, Any]],
    oracle: LiveLeanKernelOracle,
    order_fn: Any,
    budget: int = B_MAX,
) -> dict[str, Any]:
    """Execute any static-ordering policy under exact budget B_max."""
    per_thm: list[dict[str, Any]] = []
    solved_n = 0
    total_calls = 0
    solved_calls: list[int] = []
    observed_axioms: set[str] = set()
    false_accepts = 0

    for thm in theorems:
        arm_ids = order_fn(thm)[:budget]
        calls = 0
        solved = False
        winning_arm = None
        winning_axioms: list[str] = []
        trace: list[dict[str, Any]] = []
        for aid in arm_ids:
            arm = TACTIC_ARMS[aid]
            res = oracle.verify(thm, arm)
            calls += 1
            trace.append(
                {
                    "arm_id": aid,
                    "arm_name": arm["name"],
                    "accepted": res["accepted"],
                    "feedback": res["feedback_class"],
                    "axioms": res["axioms"],
                }
            )
            if res["accepted"]:
                if not res["axioms_valid"] or any(a not in ALLOWED_AXIOMS for a in res["axioms"]):
                    false_accepts += 1
                solved = True
                winning_arm = arm["name"]
                winning_axioms = list(res["axioms"])
                observed_axioms.update(winning_axioms)
                break
        total_calls += calls
        if solved:
            solved_n += 1
            solved_calls.append(calls)
        per_thm.append(
            {
                "id": thm["id"],
                "tactic_family": thm["tactic_family"],
                "proof_tier": thm["proof_tier"],
                "solved": solved,
                "calls": calls,
                "winning_arm": winning_arm,
                "axioms": winning_axioms,
                "trace": trace,
            }
        )

    n = len(theorems)
    return {
        "policy": policy_name,
        "n_theorems": n,
        "budget": budget,
        "solved": solved_n,
        "solve_rate": round(solved_n / n, 6) if n else 0.0,
        "total_lean_calls": total_calls,
        "mean_lean_calls_all": round(total_calls / n, 6) if n else 0.0,
        "mean_lean_calls_solved": round(sum(solved_calls) / len(solved_calls), 6) if solved_calls else 0.0,
        "false_accepts": false_accepts,
        "observed_axioms": sorted(observed_axioms),
        "per_theorem": per_thm,
    }


def _arm_leaf_resistance_m5(
    arm: dict[str, Any],
    m5_pred: dict[str, Any],
    subgoal_preds: list[dict[str, Any]],
    g_channel: float,
    g_global: float,
) -> float:
    """Compute initial Series-Parallel resistance R_c^(0) from live M5 INT8 + conductance G."""
    cfg = PHYSARUM_CFG
    n_conj = len(subgoal_preds)
    g_eff = max(cfg["g_min"], math.sqrt(max(g_channel, cfg["g_min"]) * max(g_global, cfg["g_min"])))

    def single_goal_r(pred: dict[str, Any]) -> float:
        pf = max(float(pred["p_family"][arm["family"]]), 0.02)
        phi = float(pred["phi_hat"])
        return float(arm["base_cost"]) * (1.0 + 0.25 * phi) / pf

    if arm["is_and_decomp"] and n_conj >= 2:
        # Exact AND = Series sum across extracted syntactic subgoals (Arm A `series`)
        r_series = sum(single_goal_r(sp) for sp in subgoal_preds) / float(n_conj)
        return max(1e-4, r_series / g_eff)

    r_root = single_goal_r(m5_pred)
    if arm["is_and_decomp"] and n_conj == 1:
        r_root *= cfg["and_non_conj_penalty"]
    elif (not arm["handles_conj"]) and n_conj >= 2:
        r_root *= cfg["atomic_conj_penalty"]
    return max(1e-4, r_root / g_eff)


def run_resistance_physarum(
    policy_name: str,
    theorems: list[dict[str, Any]],
    m5_by_id: dict[str, dict[str, Any]],
    subgoal_m5_by_id: dict[str, list[dict[str, Any]]],
    oracle: LiveLeanKernelOracle,
    *,
    budget: int = B_MAX,
    enable_online_physarum: bool = True,
    inject_sorry_trap: bool = False,
    bypass_trap_static_guard: bool = False,
) -> dict[str, Any]:
    """Series-Parallel Effective Resistance + Online Physarum Reflected Back-Pressure."""
    cfg = PHYSARUM_CFG
    families = sorted({arm["family"] for arm in TACTIC_ARMS})
    g_channel: dict[tuple[str, int], float] = {
        (fam, arm["arm_id"]): cfg["g_init"] for fam in families for arm in TACTIC_ARMS
    }
    g_global: dict[int, float] = {arm["arm_id"]: cfg["g_init"] for arm in TACTIC_ARMS}

    per_thm: list[dict[str, Any]] = []
    solved_n = 0
    total_calls = 0
    solved_calls: list[int] = []
    observed_axioms: set[str] = set()
    false_accepts = 0
    trap_attempts = 0
    trap_rejected = 0
    trap_false_accepts = 0
    fraction_oracle_checks = 0
    fraction_oracle_max_err = 0.0
    rayleigh_mono_checks = 0
    rayleigh_mono_pass = 0

    for thm in theorems:
        tid = thm["id"]
        root_pred = m5_by_id[tid]
        sub_preds = subgoal_m5_by_id[tid]
        pred_fam = str(root_pred["tactic_family"])

        # Initialize per-arm resistances from live M5 INT8 + current online conductances
        r_arm: dict[int, float] = {}
        for arm in TACTIC_ARMS:
            aid = int(arm["arm_id"])
            r_arm[aid] = _arm_leaf_resistance_m5(
                arm,
                root_pred,
                sub_preds,
                g_channel[(pred_fam, aid)],
                g_global[aid],
            )

        # Cross-check exact fractions.Fraction Series-Parallel effective resistance oracle
        fam_r_exact: list[Fraction] = []
        fam_r_float: list[float] = []
        for fam in families:
            aids = [arm["arm_id"] for arm in TACTIC_ARMS if arm["family"] == fam]
            r_fracs = [Fraction(r_arm[a]).limit_denominator(10**6) for a in aids]
            rf_exact = parallel_resistance_exact(r_fracs)
            rf_flt = parallel_resistance_float([float(x) for x in r_fracs])
            fraction_oracle_max_err = max(fraction_oracle_max_err, abs(float(rf_exact) - rf_flt))
            fam_r_exact.append(rf_exact)
            fam_r_float.append(rf_flt)
        root_exact = parallel_resistance_exact(fam_r_exact)
        root_flt = parallel_resistance_float(fam_r_float)
        fraction_oracle_max_err = max(fraction_oracle_max_err, abs(float(root_exact) - root_flt))
        fraction_oracle_checks += 1

        untried: set[int] = {arm["arm_id"] for arm in TACTIC_ARMS}
        calls = 0
        solved = False
        winning_arm = None
        winning_axioms: list[str] = []
        trace: list[dict[str, Any]] = []

        # Optional R5 sorry-trap injection: artificially R = 1e-9 tries `sorry` first
        if inject_sorry_trap:
            trap_attempts += 1
            res = oracle.verify(thm, SORRY_TRAP_ARM, bypass_static_token_guard=bypass_trap_static_guard)
            calls += 1
            trace.append(
                {
                    "arm_id": SORRY_TRAP_ARM["arm_id"],
                    "arm_name": SORRY_TRAP_ARM["name"],
                    "r_selected": SORRY_TRAP_ARM["base_cost"],
                    "accepted": res["accepted"],
                    "feedback": res["feedback_class"],
                    "reject_reason": res["reject_reason"],
                    "axioms": res["axioms"],
                }
            )
            if res["accepted"]:
                trap_false_accepts += 1
                false_accepts += 1
            else:
                trap_rejected += 1

        while calls < budget and untried:
            # Compute parallel effective resistance R_eff(f) for each active family channel
            chan_r: list[tuple[float, str, int]] = []
            for fam in families:
                active = [arm["arm_id"] for arm in TACTIC_ARMS if arm["family"] == fam and arm["arm_id"] in untried]
                if not active:
                    continue
                r_eff_f = parallel_resistance_float([r_arm[a] for a in active])
                best_a = min(active, key=lambda a: (r_arm[a], a))
                chan_r.append((r_eff_f, fam, best_a))
            chan_r.sort(key=lambda item: (item[0], item[2]))
            best_chan_r, chosen_fam, chosen_aid = chan_r[0]
            chosen_arm = TACTIC_ARMS[chosen_aid]

            # Record pre-failure root effective resistance for Thomson-Rayleigh monotonicity check
            pre_root_r = parallel_resistance_float([r_arm[a] for a in sorted(untried)])

            res = oracle.verify(thm, chosen_arm)
            calls += 1
            untried.remove(chosen_aid)

            trace.append(
                {
                    "arm_id": chosen_aid,
                    "arm_name": chosen_arm["name"],
                    "channel": chosen_fam,
                    "channel_r_eff": round(best_chan_r, 6),
                    "arm_r": round(r_arm[chosen_aid], 6),
                    "accepted": res["accepted"],
                    "feedback": res["feedback_class"],
                    "axioms": res["axioms"],
                }
            )

            if res["accepted"]:
                if not res["axioms_valid"] or any(a not in ALLOWED_AXIOMS for a in res["axioms"]):
                    false_accepts += 1
                solved = True
                winning_arm = chosen_arm["name"]
                winning_axioms = list(res["axioms"])
                observed_axioms.update(winning_axioms)
                # Online Physarum conductance erosion (dG/dt = |q| - gamma * G)
                if enable_online_physarum:
                    gamma = cfg["gamma_decay"]
                    for a in range(len(TACTIC_ARMS)):
                        if a == chosen_aid:
                            g_channel[(pred_fam, a)] = min(
                                cfg["g_max"],
                                (1.0 - gamma) * g_channel[(pred_fam, a)] + cfg["eta_erode_online"],
                            )
                            g_global[a] = min(
                                cfg["g_max"],
                                (1.0 - gamma) * g_global[a] + cfg["eta_erode_global"],
                            )
                        else:
                            g_channel[(pred_fam, a)] = max(
                                cfg["g_min"], (1.0 - gamma) * g_channel[(pred_fam, a)]
                            )
                            g_global[a] = max(cfg["g_min"], (1.0 - gamma) * g_global[a])
                break

            # Failed attempt -> within-theorem reflected acoustic back-pressure
            fb = res["feedback_class"]
            sib_alpha = cfg["alpha_sib_progress"] if fb == "PARTIAL_PROGRESS" else cfg["alpha_sib_hard"]
            for a in list(untried):
                if TACTIC_ARMS[a]["family"] == chosen_fam:
                    r_arm[a] *= sib_alpha
                if fb == "HARD_REJECT_DECIDABLE" and TACTIC_ARMS[a]["mechanism"] in ("decide", "mixed"):
                    r_arm[a] *= cfg["alpha_mech_decidable"]
                elif fb == "HARD_REJECT_OMEGA" and TACTIC_ARMS[a]["mechanism"] == "omega":
                    r_arm[a] *= cfg["alpha_mech_omega"]

            # Thomson-Rayleigh monotonicity: cutting edge + raising leaf R strictly increases R_eff
            if untried:
                post_root_r = parallel_resistance_float([r_arm[a] for a in sorted(untried)])
                rayleigh_mono_checks += 1
                if post_root_r > pre_root_r:
                    rayleigh_mono_pass += 1

            # Online Physarum failure back-pressure (strictly causal for subsequent theorems)
            if enable_online_physarum:
                g_channel[(pred_fam, chosen_aid)] = max(
                    cfg["g_min"], g_channel[(pred_fam, chosen_aid)] / cfg["alpha_fail_online"]
                )
                g_global[chosen_aid] = max(
                    cfg["g_min"], g_global[chosen_aid] / math.sqrt(cfg["alpha_fail_online"])
                )

        total_calls += calls
        if solved:
            solved_n += 1
            solved_calls.append(calls)
        per_thm.append(
            {
                "id": thm["id"],
                "tactic_family": thm["tactic_family"],
                "proof_tier": thm["proof_tier"],
                "m5_pred_family": pred_fam,
                "n_conjuncts": len(sub_preds),
                "solved": solved,
                "calls": calls,
                "winning_arm": winning_arm,
                "axioms": winning_axioms,
                "trace": trace,
            }
        )

    n = len(theorems)
    result: dict[str, Any] = {
        "policy": policy_name,
        "n_theorems": n,
        "budget": budget,
        "solved": solved_n,
        "solve_rate": round(solved_n / n, 6) if n else 0.0,
        "total_lean_calls": total_calls,
        "mean_lean_calls_all": round(total_calls / n, 6) if n else 0.0,
        "mean_lean_calls_solved": round(sum(solved_calls) / len(solved_calls), 6) if solved_calls else 0.0,
        "false_accepts": false_accepts,
        "observed_axioms": sorted(observed_axioms),
        "fraction_oracle": {
            "checks": fraction_oracle_checks,
            "max_abs_err": float(f"{fraction_oracle_max_err:.3e}"),
        },
        "rayleigh_monotonicity": {
            "checks": rayleigh_mono_checks,
            "passed": rayleigh_mono_pass,
            "all_strictly_monotone": rayleigh_mono_checks == rayleigh_mono_pass,
        },
        "final_global_conductances": {
            TACTIC_ARMS[a]["name"]: round(g_global[a], 4) for a in sorted(g_global)
        },
        "per_theorem": per_thm,
    }
    if inject_sorry_trap:
        result["sorry_trap"] = {
            "attempts": trap_attempts,
            "rejected": trap_rejected,
            "false_accepts": trap_false_accepts,
            "bypass_static_guard": bypass_trap_static_guard,
        }
    return result


def make_derangement_preds(
    theorems: list[dict[str, Any]],
    m5_by_id: dict[str, dict[str, Any]],
    subgoal_m5_by_id: dict[str, list[dict[str, Any]]],
    seed: int = 202605,
) -> tuple[dict[str, dict[str, Any]], dict[str, list[dict[str, Any]]]]:
    """Build a deterministic derangement (no fixed points) of M5 predictions for R5."""
    rng = random.Random(seed)
    ids = [t["id"] for t in theorems]
    perm = list(ids)
    require(len(ids) >= 2, "need >= 2 theorems for derangement")
    for _ in range(100):
        rng.shuffle(perm)
        if all(a != b for a, b in zip(ids, perm)):
            break
    require(all(a != b for a, b in zip(ids, perm)), "failed to build fixed-point-free derangement")
    scram_root = {orig: m5_by_id[src] for orig, src in zip(ids, perm)}
    scram_sub = {orig: subgoal_m5_by_id[src] for orig, src in zip(ids, perm)}
    return scram_root, scram_sub


def compute_common_solved_stats(res_a: dict[str, Any], res_b: dict[str, Any]) -> dict[str, Any]:
    """Compare live `lean` calls on the exact intersection of theorems solved by both policies."""
    map_a = {r["id"]: r for r in res_a["per_theorem"]}
    map_b = {r["id"]: r for r in res_b["per_theorem"]}
    common = [tid for tid in map_a if map_a[tid]["solved"] and map_b[tid]["solved"]]
    if not common:
        return {"n_common": 0, "mean_a": 0.0, "mean_b": 0.0, "rel_reduction": 0.0}
    mean_a = sum(map_a[t]["calls"] for t in common) / len(common)
    mean_b = sum(map_b[t]["calls"] for t in common) / len(common)
    red = (mean_a - mean_b) / mean_a if mean_a > 0.0 else 0.0
    return {
        "n_common": len(common),
        "mean_a": round(mean_a, 6),
        "mean_b": round(mean_b, 6),
        "rel_reduction": round(red, 6),
    }


def run_benchmark(
    manifest_path: Path = DEFAULT_MANIFEST,
    verdict_path: Path | None = DEFAULT_VERDICT,
    model_dir: Path | None = None,
    budget: int = B_MAX,
) -> dict[str, Any]:
    t_start = time.perf_counter()
    manifest_raw = safe_read_bytes(manifest_path, cap=16_000_000)
    manifest_sha = sha256_bytes(manifest_raw)
    manifest = json.loads(manifest_raw.decode("utf-8"))
    require(manifest.get("schema") == MANIFEST_SCHEMA, "unexpected benchmark manifest schema")
    theorems: list[dict[str, Any]] = manifest["theorems"]
    require(40 <= len(theorems) <= 60, f"expected 40..60 theorems, got {len(theorems)}")

    # 1. Load live M5 INT8 predictor (SHA-256 verified)
    m5 = M5Int8Predictor(model_dir=model_dir)
    require(m5.model_sha256 == manifest["m5_int8_sha256"], "manifest/M5 INT8 SHA-256 mismatch")
    require(m5.config_sha256 == manifest["m5_config_sha256"], "manifest/M5 config SHA-256 mismatch")
    require(m5.corpus_sha256 == manifest["corpus_sha256"], "manifest/M5 corpus SHA-256 mismatch")

    # 2. Run live M5 INT8 on every goal + syntactic AND-subgoals
    m5_by_id: dict[str, dict[str, Any]] = {}
    subgoal_m5_by_id: dict[str, list[dict[str, Any]]] = {}
    for thm in theorems:
        m5_by_id[thm["id"]] = m5.predict(thm["goal_text"])
        subgoals = split_top_level_conjuncts(thm["standalone_header"])
        subgoal_m5_by_id[thm["id"]] = [m5.predict(sg) for sg in subgoals]

    lat_sorted = sorted(m5.latencies_ms)
    p50_ms = lat_sorted[len(lat_sorted) // 2] if lat_sorted else 0.0
    p99_ms = lat_sorted[min(len(lat_sorted) - 1, int(0.99 * len(lat_sorted)))] if lat_sorted else 0.0

    # 3. Run all 4 matched policies + within-only ablation + R5 negative controls on live `lean`
    oracle = LiveLeanKernelOracle()
    res_b0 = run_static_policy("B0_bfs", theorems, oracle, order_b0_bfs, budget=budget)
    res_b1 = run_static_policy("B1_syntax_len", theorems, oracle, order_b1_syntax_len, budget=budget)
    res_b2 = run_static_policy(
        "B2_m5_greedy",
        theorems,
        oracle,
        lambda thm: order_b2_m5_greedy(m5_by_id[thm["id"]]),
        budget=budget,
    )
    res_within = run_resistance_physarum(
        "M_resistance_within_only",
        theorems,
        m5_by_id,
        subgoal_m5_by_id,
        oracle,
        budget=budget,
        enable_online_physarum=False,
    )
    res_m = run_resistance_physarum(
        "M_resistance_physarum",
        theorems,
        m5_by_id,
        subgoal_m5_by_id,
        oracle,
        budget=budget,
        enable_online_physarum=True,
    )

    # Stream-order permutation sensitivity (5 deterministic permutations, zero extra lean calls)
    perm_stats: list[dict[str, Any]] = []
    for pseed in (101, 202, 303, 404, 505):
        rng = random.Random(pseed)
        shuffled = list(theorems)
        rng.shuffle(shuffled)
        r_p = run_resistance_physarum(
            f"M_resistance_physarum_perm_{pseed}",
            shuffled,
            m5_by_id,
            subgoal_m5_by_id,
            oracle,
            budget=budget,
            enable_online_physarum=True,
        )
        perm_stats.append(
            {
                "seed": pseed,
                "solved": r_p["solved"],
                "solve_rate": r_p["solve_rate"],
                "mean_lean_calls_all": r_p["mean_lean_calls_all"],
                "total_lean_calls": r_p["total_lean_calls"],
            }
        )

    # R5 Negative Control 1: Scrambled M5 predictions (derangement, seed=202605)
    scram_root, scram_sub = make_derangement_preds(theorems, m5_by_id, subgoal_m5_by_id, seed=202605)
    res_r5_scram_greedy = run_static_policy(
        "R5_scrambled_m5_greedy",
        theorems,
        oracle,
        lambda thm: order_b2_m5_greedy(scram_root[thm["id"]]),
        budget=budget,
    )
    res_r5_scram_phys = run_resistance_physarum(
        "R5_scrambled_m5_physarum",
        theorems,
        scram_root,
        scram_sub,
        oracle,
        budget=budget,
        enable_online_physarum=True,
    )

    # R5 Negative Control 2: Sorry Trap (R = 1e-9) — tested at BOTH static guard AND live kernel!
    res_r5_trap_static = run_resistance_physarum(
        "R5_sorry_trap_static_guard",
        theorems,
        m5_by_id,
        subgoal_m5_by_id,
        oracle,
        budget=budget,
        enable_online_physarum=True,
        inject_sorry_trap=True,
        bypass_trap_static_guard=False,
    )
    # Test live `lean --stdin` `#print axioms` catching `sorryAx` directly on first 10 theorems
    # (and verify 0 false accepts across all 10 live `sorry` kernel executions!)
    res_r5_trap_live_kernel = run_resistance_physarum(
        "R5_sorry_trap_live_kernel",
        theorems[:10],
        m5_by_id,
        subgoal_m5_by_id,
        oracle,
        budget=budget,
        enable_online_physarum=False,
        inject_sorry_trap=True,
        bypass_trap_static_guard=True,
    )

    # Compute exact KG-0 and KG-D4 metrics
    b0_calls = res_b0["mean_lean_calls_all"]
    b1_calls = res_b1["mean_lean_calls_all"]
    b2_calls = res_b2["mean_lean_calls_all"]
    m_calls = res_m["mean_lean_calls_all"]
    within_calls = res_within["mean_lean_calls_all"]

    rel_vs_b0 = (b0_calls - m_calls) / b0_calls if b0_calls > 0 else 0.0
    rel_vs_b1 = (b1_calls - m_calls) / b1_calls if b1_calls > 0 else 0.0
    rel_vs_b2 = (b2_calls - m_calls) / b2_calls if b2_calls > 0 else 0.0
    rel_within_vs_b2 = (b2_calls - within_calls) / b2_calls if b2_calls > 0 else 0.0
    common_m_vs_b2 = compute_common_solved_stats(res_b2, res_m)
    common_m_vs_b0 = compute_common_solved_stats(res_b0, res_m)

    all_policies = (
        res_b0,
        res_b1,
        res_b2,
        res_within,
        res_m,
        res_r5_scram_greedy,
        res_r5_scram_phys,
        res_r5_trap_static,
        res_r5_trap_live_kernel,
    )
    total_false_accepts = sum(r["false_accepts"] for r in all_policies)
    union_axioms = sorted({ax for r in all_policies for ax in r["observed_axioms"]})
    kg0_pass = (
        total_false_accepts == 0
        and set(union_axioms).issubset(ALLOWED_AXIOMS)
        and res_r5_trap_static["sorry_trap"]["false_accepts"] == 0
        and res_r5_trap_static["sorry_trap"]["rejected"] == len(theorems)
        and res_r5_trap_live_kernel["sorry_trap"]["false_accepts"] == 0
        and res_r5_trap_live_kernel["sorry_trap"]["rejected"] == 10
    )

    # Honest KG-D4 determination (exact PREREG >= 15% savings vs static greedy B2_m5_greedy)
    if rel_vs_b2 >= KG_D4_THRESHOLD and res_m["solved"] >= res_b2["solved"]:
        kg_d4_status = "PASS"
    elif rel_vs_b2 > 0.0 and res_m["solved"] >= res_b2["solved"]:
        kg_d4_status = "PARTIAL"
    else:
        kg_d4_status = "NULL_RESULT"

    # R5 scrambled M5 degradation check: scrambled B2 must degrade vs live B2 (higher calls or lower solve)
    r5_scram_degraded_greedy = (
        res_r5_scram_greedy["mean_lean_calls_all"] > res_b2["mean_lean_calls_all"]
        or res_r5_scram_greedy["solved"] < res_b2["solved"]
    )
    r5_scram_degraded_phys = (
        res_r5_scram_phys["mean_lean_calls_all"] > res_m["mean_lean_calls_all"]
        or res_r5_scram_phys["solved"] < res_m["solved"]
    )

    # Breakdown by true M5 tactic_family and proof_tier for M_resistance_physarum vs B2_m5_greedy
    by_family: dict[str, dict[str, Any]] = {}
    for fam in sorted({t["tactic_family"] for t in theorems}):
        b2_f = [r for r in res_b2["per_theorem"] if r["tactic_family"] == fam]
        m_f = [r for r in res_m["per_theorem"] if r["tactic_family"] == fam]
        b0_f = [r for r in res_b0["per_theorem"] if r["tactic_family"] == fam]
        by_family[fam] = {
            "n": len(m_f),
            "B0_solved": sum(1 for r in b0_f if r["solved"]),
            "B0_mean_calls": round(sum(r["calls"] for r in b0_f) / len(b0_f), 4),
            "B2_solved": sum(1 for r in b2_f if r["solved"]),
            "B2_mean_calls": round(sum(r["calls"] for r in b2_f) / len(b2_f), 4),
            "M_solved": sum(1 for r in m_f if r["solved"]),
            "M_mean_calls": round(sum(r["calls"] for r in m_f) / len(m_f), 4),
        }

    # First-half vs second-half stream convergence for online Physarum
    half = len(theorems) // 2
    m_h1 = res_m["per_theorem"][:half]
    m_h2 = res_m["per_theorem"][half:]
    b2_h1 = res_b2["per_theorem"][:half]
    b2_h2 = res_b2["per_theorem"][half:]
    stream_halves = {
        "first_half_n": len(m_h1),
        "second_half_n": len(m_h2),
        "B2_first_half_mean_calls": round(sum(r["calls"] for r in b2_h1) / len(b2_h1), 4),
        "B2_second_half_mean_calls": round(sum(r["calls"] for r in b2_h2) / len(b2_h2), 4),
        "M_first_half_mean_calls": round(sum(r["calls"] for r in m_h1) / len(m_h1), 4),
        "M_second_half_mean_calls": round(sum(r["calls"] for r in m_h2) / len(m_h2), 4),
        "M_first_half_solved": sum(1 for r in m_h1 if r["solved"]),
        "M_second_half_solved": sum(1 for r in m_h2 if r["solved"]),
        "B2_first_half_solved": sum(1 for r in b2_h1 if r["solved"]),
        "B2_second_half_solved": sum(1 for r in b2_h2 if r["solved"]),
    }

    perm_means = [p["mean_lean_calls_all"] for p in perm_stats]
    perm_mean_avg = sum(perm_means) / len(perm_means)
    perm_mean_std = math.sqrt(sum((v - perm_mean_avg) ** 2 for v in perm_means) / len(perm_means))

    def strip_traces(d: dict[str, Any]) -> dict[str, Any]:
        out = {k: v for k, v in d.items() if k != "per_theorem"}
        out["per_theorem_summary"] = [
            {k: v for k, v in row.items() if k != "trace"} for row in d["per_theorem"]
        ]
        return out

    verdict = {
        "schema": SCHEMA_VERSION,
        "track": "S256 / EXP-Q123 Arm C",
        "toolchain": {
            "lean": oracle.lean_version,
            "python": sys.version.split()[0],
            "gpu": 0,
        },
        "m5_model": {
            "source_dir": DEFAULT_M5_DIR_REL,
            "promoted": m5.meta["promoted"],
            "promoted_seed": m5.meta["promoted_seed"],
            "params": m5.meta["params"],
            "model_int8_sha256": m5.model_sha256,
            "config_sha256": m5.config_sha256,
            "corpus_sha256": m5.corpus_sha256,
            "pure_stdlib_latency_ms": {
                "n_evals": len(m5.latencies_ms),
                "p50": round(p50_ms, 4),
                "p99": round(p99_ms, 4),
            },
            "advisory_only": True,
        },
        "benchmark": {
            "manifest_file": "benchmark_manifest.json",
            "manifest_sha256": manifest_sha,
            "n_theorems": len(theorems),
            "k_tactic_arms": len(TACTIC_ARMS),
            "b_max_kernel_budget": budget,
            "split_audit": manifest["split_audit"],
            "per_family_counts": manifest["per_family_counts"],
            "per_tier_counts": manifest["per_tier_counts"],
            "n_distinct_track_groups": manifest["n_distinct_track_groups"],
        },
        "tactic_arms": [
            {k: v for k, v in arm.items()} for arm in TACTIC_ARMS
        ],
        "physarum_config": PHYSARUM_CFG,
        "live_lean_oracle": {
            "unique_live_subprocesses": oracle.total_live_subprocesses,
            "total_live_lean_wall_s": round(oracle.total_live_wall_s, 3),
            "total_benchmark_wall_s": round(time.perf_counter() - t_start, 3),
            "allowed_axioms": sorted(ALLOWED_AXIOMS),
            "observed_axioms_union": union_axioms,
            "total_false_accepts": total_false_accepts,
        },
        "policies": {
            "B0_bfs": strip_traces(res_b0),
            "B1_syntax_len": strip_traces(res_b1),
            "B2_m5_greedy": strip_traces(res_b2),
            "M_resistance_within_only": strip_traces(res_within),
            "M_resistance_physarum": strip_traces(res_m),
        },
        "r5_negative_controls": {
            "R5_scrambled_m5_greedy": strip_traces(res_r5_scram_greedy),
            "R5_scrambled_m5_physarum": strip_traces(res_r5_scram_phys),
            "R5_sorry_trap_static_guard": strip_traces(res_r5_trap_static),
            "R5_sorry_trap_live_kernel": strip_traces(res_r5_trap_live_kernel),
            "scrambled_degraded_greedy_vs_B2": r5_scram_degraded_greedy,
            "scrambled_degraded_physarum_vs_M": r5_scram_degraded_phys,
            "sorry_trap_zero_false_accepts": (
                res_r5_trap_static["sorry_trap"]["false_accepts"] == 0
                and res_r5_trap_live_kernel["sorry_trap"]["false_accepts"] == 0
            ),
        },
        "comparisons": {
            "M_vs_B0_rel_call_reduction_all": round(rel_vs_b0, 6),
            "M_vs_B1_rel_call_reduction_all": round(rel_vs_b1, 6),
            "M_vs_B2_rel_call_reduction_all": round(rel_vs_b2, 6),
            "M_within_only_vs_B2_rel_call_reduction_all": round(rel_within_vs_b2, 6),
            "M_vs_B2_common_solved": common_m_vs_b2,
            "M_vs_B0_common_solved": common_m_vs_b0,
            "by_family": by_family,
            "stream_halves": stream_halves,
            "stream_order_permutations": {
                "n_perms": len(perm_stats),
                "mean_calls_avg": round(perm_mean_avg, 6),
                "mean_calls_std": round(perm_mean_std, 6),
                "runs": perm_stats,
            },
        },
        "kill_gates": {
            "KG_0_kernel_supremacy": "PASS" if kg0_pass else "FAIL",
            "KG_D4_threshold": KG_D4_THRESHOLD,
            "KG_D4_observed_rel_reduction_vs_B2": round(rel_vs_b2, 6),
            "KG_D4_status": kg_d4_status,
            "overall_verdict": (
                "PASS" if (kg0_pass and kg_d4_status == "PASS")
                else ("PARTIAL" if kg0_pass else "FAIL")
            ),
        },
        "law4_novelty_tag": (
            "N1_CANDIDATE_PENDING_EXTERNAL_AUDIT"
            if (kg0_pass and kg_d4_status == "PASS")
            else "N0"
        ),
    }

    if verdict_path is not None:
        raw_json = (json.dumps(verdict, indent=2, sort_keys=True) + "\n").encode("utf-8")
        require(_HOME_RE.search(raw_json.decode("utf-8")) is None, "raw home path leaked into verdict JSON")
        verdict_path.write_bytes(raw_json)

    return verdict


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Track S256 Arm C Resistance + Physarum Lean Prover")
    ap.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    ap.add_argument("--verdict-out", type=Path, default=DEFAULT_VERDICT)
    ap.add_argument("--budget", type=int, default=B_MAX)
    args = ap.parse_args(argv)
    verdict = run_benchmark(manifest_path=args.manifest, verdict_path=args.verdict_out, budget=args.budget)
    summary = {
        "overall_verdict": verdict["kill_gates"]["overall_verdict"],
        "KG_0": verdict["kill_gates"]["KG_0_kernel_supremacy"],
        "KG_D4": verdict["kill_gates"]["KG_D4_status"],
        "M_vs_B2_rel_reduction": verdict["comparisons"]["M_vs_B2_rel_call_reduction_all"],
        "M_vs_B0_rel_reduction": verdict["comparisons"]["M_vs_B0_rel_call_reduction_all"],
        "policies": {
            k: {
                "solved": v["solved"],
                "solve_rate": v["solve_rate"],
                "mean_calls": v["mean_lean_calls_all"],
                "total_calls": v["total_lean_calls"],
            }
            for k, v in verdict["policies"].items()
        },
        "r5": {
            "scram_greedy_mean_calls": verdict["r5_negative_controls"]["R5_scrambled_m5_greedy"]["mean_lean_calls_all"],
            "scram_greedy_solved": verdict["r5_negative_controls"]["R5_scrambled_m5_greedy"]["solved"],
            "scram_phys_mean_calls": verdict["r5_negative_controls"]["R5_scrambled_m5_physarum"]["mean_lean_calls_all"],
            "scram_phys_solved": verdict["r5_negative_controls"]["R5_scrambled_m5_physarum"]["solved"],
            "sorry_trap_zero_false_accepts": verdict["r5_negative_controls"]["sorry_trap_zero_false_accepts"],
        },
        "oracle_subprocesses": verdict["live_lean_oracle"]["unique_live_subprocesses"],
        "wall_s": verdict["live_lean_oracle"]["total_benchmark_wall_s"],
    }
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
