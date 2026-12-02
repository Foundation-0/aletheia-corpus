#!/usr/bin/env python3
"""M1 aletheia-homing-cx pure-stdlib CPU inference CLI (Track S254 / EXP-Q122).

ZERO PyTorch / NumPy / site-packages: runs under `python3 -I -S -B`. Loads the
INT8 weight-only JSON checkpoint with O_NOFOLLOW + SHA-256 verification, runs the
SO(2) ring-phase path integrator (or GRU fallback) on CPU, and emits strict JSON:
An optional C11 kernel (libhoming_cx.so, SHA-pinned in SHA256SUMS, O_NOFOLLOW) is
loaded via stdlib ctypes for <0.3 ms inference; if absent/unverified the identical
pure-Python forward below is used bit-for-bit (<=1e-6), so the CLI never depends on
the binary. Advisory only; Tier-0 timeout/turn guards remain authoritative.
p_fail_or_stall, homing_score, homing_state, confidence, n_steps, latency_ms,
model_sha256. Inputs: --log <path> (live 19 causal prefix features, terminal
footers stripped exactly as the frozen builder) | --features-json <path>.
Advisory only; Tier-0 timeout/turn guards remain authoritative. Zero bare asserts,
zero raw home paths emitted.
"""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import math
import os
import re
import sys
import time
from operator import mul

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from homing_core import (  # noqa: E402
    FEATURE_NAMES, FI, T_BINS, N_FEATURES, HIDDEN, N_PAIRS, READOUT, CLIP_Z,
    HOMING_STATES, check, sigmoid,
)

MAX_INPUT_BYTES = 8_000_000
MAX_CKPT_BYTES = 4_000_000
MAX_KERNEL_BYTES = 8_000_000
KERNEL_NAME = "libhoming_cx.so"
_cos, _sin, _tanh, _exp = math.cos, math.sin, math.tanh, math.exp
_DP = ctypes.c_double
_PDP = ctypes.POINTER(ctypes.c_double)


def model_dir() -> str:
    return os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels",
                        "m1-homing-cx")


def safe_read_bytes(path: str, cap: int = MAX_INPUT_BYTES) -> bytes:
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as fh:
        raw = fh.read(cap + 1)
    check(len(raw) <= cap, "input too large")
    return raw


# --- live feature extraction (verbatim math from the frozen builder) ---------
ERROR_TOKEN_RE = re.compile(
    r"timeout|timed out|retry|retrying|traceback|429|error|oom|out of memory|aborted|failed|exception",
    re.IGNORECASE,
)
EXT_FOOTER_RE = re.compile(r"^\[ext_worker_run\] cli=\S+ rc=(-?\d+) elapsed=")
CMD_EXITED_RE = re.compile(r"^Command exited with code[:\s]+(-?\d+)\s*$")
RC_ASSIGN_RE = re.compile(r"^(?:QWEN_RC|RC|EXIT_CODE|exit_code|WORKER_RC)=(-?\d+)\s*$")
EXC_LINE_RE = re.compile(
    r"^[\w.]*(?:Error|Exception|KeyboardInterrupt|SystemExit|TimeoutExpired|CalledProcessError|FALSIFIED)\b"
)
VERDICT_RE = re.compile(r"^VERDICT:\s*(PASS|FAIL)\b")
RESULT_EQ_RE = re.compile(r"^RESULT=(GREEN|RED)\b")
TIMEOUT_LINE_RE = re.compile(r"^TIMEOUT\(\d+s?\)")
HEADER_KEYS = ("Created At:", "Command:", "Directory:", "Timeout:")
STALL_RCS = frozenset({53, 55, 124, 137, 143})


def _rc_to_outcome(rc: int) -> str:
    if rc == 0:
        return "OK"
    if rc in STALL_RCS:
        return "STALL_TIMEOUT"
    return "FAIL_NONZERO"


def terminal_outcome(last_line: str):
    line = last_line.strip()
    if not line:
        return None
    if line.startswith("Run aborted"):
        return "STALL_TIMEOUT"
    if "Reached max" in line and "turns" in line:
        return "STALL_TIMEOUT"
    if TIMEOUT_LINE_RE.match(line):
        return "STALL_TIMEOUT"
    m = EXT_FOOTER_RE.match(line)
    if m:
        return _rc_to_outcome(int(m.group(1)))
    m = CMD_EXITED_RE.match(line)
    if m:
        return _rc_to_outcome(int(m.group(1)))
    m = RC_ASSIGN_RE.match(line)
    if m:
        return _rc_to_outcome(int(m.group(1)))
    m = VERDICT_RE.match(line)
    if m:
        return "OK" if m.group(1) == "PASS" else "FAIL_NONZERO"
    m = RESULT_EQ_RE.match(line)
    if m:
        return "OK" if m.group(1) == "GREEN" else "FAIL_NONZERO"
    if EXC_LINE_RE.match(line):
        return "FAIL_NONZERO"
    if line.startswith("{"):
        try:
            obj = json.loads(line)
        except (ValueError, TypeError):
            return None
        if isinstance(obj, dict):
            if obj.get("type") == "result":
                sub = str(obj.get("subtype", ""))
                if sub == "error_max_turns":
                    return "STALL_TIMEOUT"
                if sub == "success" and not obj.get("is_error", False):
                    return "OK"
                return "FAIL_NONZERO"
            pt = str(obj.get("payload_type", ""))
            if pt.startswith("run.terminal"):
                payload = obj.get("payload") or {}
                terminal = str(payload.get("terminal", ""))
                reason = str(payload.get("reason") or "")
                if terminal == "completed" and not reason:
                    return "OK"
                if "timeout" in reason.lower() or "wall" in reason.lower() or "aborted" in terminal:
                    return "STALL_TIMEOUT"
                if "turn" in reason.lower():
                    return "STALL_TIMEOUT"
                return "FAIL_NONZERO"
    return None


def is_wrapper_line(line: str) -> bool:
    s = line.strip()
    if s.startswith(("[ext_worker_run]", "Warning: running headless", "Run aborted",
                     "Reached max session turns", "Reached max turns", "Error: Reached max turns",
                     "Command exited with code", "Completed At:", "Encountered error in step execution:",
                     "VERDICT:", "RESULT=")):
        return True
    if TIMEOUT_LINE_RE.match(s) or CMD_EXITED_RE.match(s) or RC_ASSIGN_RE.match(s) or EXT_FOOTER_RE.match(s):
        return True
    if s.startswith('{"type":"result"') or s.startswith('{"payload_type":"run.terminal'):
        return True
    return False


def strip_body(raw: bytes) -> list:
    lines = raw.decode("utf-8", "replace").splitlines()
    while lines and not lines[-1].strip():
        lines.pop()
    if not lines:
        return []
    if terminal_outcome(lines[-1]) is not None:
        lines = lines[:-1]
    body = []
    for i, ln in enumerate(lines):
        if is_wrapper_line(ln):
            continue
        if i < 6 and ln.strip().startswith(HEADER_KEYS):
            continue
        body.append(ln)
    return body


def line_events(line: str) -> tuple:
    tool = 1 if ('"tool_use"' in line or '"tool_call"' in line or '"name":"run_shell_command"' in line) else 0
    write = 1 if ('"name":"write_file"' in line or '"name":"edit"' in line or '"name":"notebook_edit"' in line) else 0
    read = 1 if ('"name":"read_file"' in line or '"name":"grep_search"' in line or '"name":"glob"' in line) else 0
    shell = 1 if ('"name":"run_shell_command"' in line or '"name":"Bash"' in line) else 0
    return tool, write, read, shell


def window_features(window: list, state: dict) -> dict:
    n = len(window)
    joined = "\n".join(window)
    wb = joined.encode("utf-8", "replace")
    nbytes = len(wb)
    state["cum_bytes"] += nbytes
    state["cum_lines"] += n
    state["win_bytes"].append(nbytes)
    tool = write = read = shell = 0
    for ln in window:
        t, w, r, s = line_events(ln)
        tool += t
        write += w
        read += r
        shell += s
    state["tool_cum"] += tool
    lens = [len(ln) for ln in window]
    mean_len = sum(lens) / n
    var_len = sum((x - mean_len) ** 2 for x in lens) / n
    uniq = len(set(window))
    repeats = sum(1 for a, b in zip(window, window[1:]) if a == b)
    hist = [0] * 256
    for byte in wb:
        hist[byte] += 1
    entropy = 0.0
    if nbytes > 0:
        for c in hist:
            if c:
                p = c / nbytes
                entropy -= p * math.log2(p)
    err = len(ERROR_TOKEN_RE.findall(joined))
    jsonish = sum(1 for ln in window if ln.lstrip().startswith(("{", "[")))
    mean_win = sum(state["win_bytes"]) / len(state["win_bytes"])
    velocity = nbytes / mean_win if mean_win > 0 else 0.0
    if len(state["win_bytes"]) >= 2 and mean_win > 0:
        wvar = sum((x - mean_win) ** 2 for x in state["win_bytes"]) / len(state["win_bytes"])
        burst = math.sqrt(wvar) / mean_win
    else:
        burst = 0.0
    feats = {
        "cum_bytes_log1p": math.log1p(state["cum_bytes"]),
        "delta_bytes_log1p": math.log1p(nbytes),
        "cum_lines_log1p": math.log1p(state["cum_lines"]),
        "delta_lines_log1p": math.log1p(n),
        "tool_call_delta": float(tool),
        "tool_call_cum_log1p": math.log1p(state["tool_cum"]),
        "write_event_delta": float(write),
        "read_event_delta": float(read),
        "shell_event_delta": float(shell),
        "unique_line_ratio": uniq / n,
        "bigram_repeat_ratio": repeats / max(1, n - 1),
        "char_entropy": entropy,
        "line_len_mean_log1p": math.log1p(mean_len),
        "line_len_std_log1p": math.log1p(math.sqrt(var_len)),
        "error_token_delta": float(err),
        "json_struct_ratio": jsonish / n,
        "bytes_per_line_ratio": nbytes / n,
        "velocity_ratio": velocity,
        "burstiness": burst,
    }
    return {k: round(float(v), 6) for k, v in feats.items()}


def extract_features(raw: bytes) -> list:
    """Return T_BINS rows of 19 features (builder-identical causal prefix bins)."""
    body = strip_body(raw)
    check(len(body) >= 1, "empty log body after footer strip")
    n = len(body)
    state = {"cum_bytes": 0, "cum_lines": 0, "tool_cum": 0, "win_bytes": []}
    rows = []
    prev = 0
    for t in range(1, T_BINS + 1):
        end = (n * t) // T_BINS
        window = body[prev:end]
        prev = end
        if not window:
            window = body[max(0, end - 1):end] or [body[-1]]
        f = window_features(window, state)
        rows.append([f[name] for name in FEATURE_NAMES])
    return rows


# --- checkpoint load + dequantization ---------------------------------------
def dequantize(qstate: dict) -> dict:
    out: dict = {}
    for k, entry in qstate.items():
        if "q" in entry:
            out[k] = [[int(qi) * sc for qi in row]
                      for row, sc in zip(entry["q"], entry["scale"])]
        else:
            out[k] = list(entry["f"])
    return out


def build_model(ckpt: dict) -> dict:
    return {
        "arch": ckpt["arch"],
        "W": dequantize(ckpt["qstate"]),
        "mean": ckpt["mean"],
        "std": ckpt["std"],
        "cal": ckpt["calibration"],
    }


def load_model(mdir: str | None = None) -> tuple:
    mdir = mdir or model_dir()
    man = json.loads(safe_read_bytes(os.path.join(mdir, "model_manifest.json"),
                                     cap=MAX_CKPT_BYTES).decode("utf-8"))
    raw = safe_read_bytes(os.path.join(mdir, man["int8_file"]), cap=MAX_CKPT_BYTES)
    sha = hashlib.sha256(raw).hexdigest()
    check(sha == man["int8_sha256"], "checkpoint SHA-256 mismatch (fail-closed)")
    ckpt = json.loads(raw.decode("utf-8"))
    model = build_model(ckpt)
    model["_kernel"] = _prepare_kernel(mdir, model)
    return model, sha


# --- pure-stdlib forward passes ---------------------------------------------
def _standardize(feats: list, k: int, mean: list, std: list) -> list:
    out = []
    for row in feats[:k]:
        r = []
        for j in range(N_FEATURES):
            z = (row[j] - mean[j]) / std[j]
            r.append(CLIP_Z if z > CLIP_Z else (-CLIP_Z if z < -CLIP_Z else z))
        out.append(r)
    return out


def _readout(W: dict, feat: list) -> tuple:
    Wr, br = W["W_r.weight"], W["W_r.bias"]
    e = [_tanh(sum(map(mul, Wr[r], feat)) + br[r]) for r in range(READOUT)]
    logit = sum(map(mul, W["w_f.weight"][0], e)) + W["w_f.bias"][0]
    return e, logit


def forward_cx(model: dict, feats: list, k: int) -> tuple:
    W, mean, std = model["W"], model["mean"], model["std"]
    xs = _standardize(feats, k, mean, std)
    Wth, bth = W["W_theta.weight"], W["W_theta.bias"]
    Wu, bu = W["W_u.weight"], W["W_u.bias"]
    gz, bz, gv, bv = W["g_z"], W["b_z"], W["g_v"], W["b_v"]
    h = [0.0] * HIDDEN
    acc = [0.0] * HIDDEN
    for xt in xs:
        th = [sum(map(mul, Wth[j], xt)) + bth[j] for j in range(N_PAIRS)]
        u = [sum(map(mul, Wu[i], xt)) + bu[i] for i in range(HIDDEN)]
        hr = [0.0] * HIDDEN
        for j in range(N_PAIRS):
            c, s = _cos(th[j]), _sin(th[j])
            a, b = h[2 * j], h[2 * j + 1]
            hr[2 * j] = a * c - b * s
            hr[2 * j + 1] = a * s + b * c
        for i in range(HIDDEN):
            ui = u[i]
            z = sigmoid(gz[i] * ui + bz[i])
            v = _tanh(gv[i] * ui + bv[i])
            h[i] = (1.0 - z) * hr[i] + z * v
            acc[i] += h[i]
    feat = [acc[i] / k for i in range(HIDDEN)] + h
    e, logit = _readout(W, feat)
    score = _tanh(sum(map(mul, W["w_s.weight"][0], e)) + W["w_s.bias"][0])
    return sigmoid(logit), score


def forward_gru(model: dict, feats: list, k: int) -> tuple:
    W, mean, std = model["W"], model["mean"], model["std"]
    xs = _standardize(feats, k, mean, std)
    Wih, bih = W["gru.weight_ih_l0"], W["gru.bias_ih_l0"]
    Whh, bhh = W["gru.weight_hh_l0"], W["gru.bias_hh_l0"]
    h = [0.0] * HIDDEN
    acc = [0.0] * HIDDEN
    for xt in xs:
        gi = [sum(map(mul, Wih[i], xt)) + bih[i] for i in range(3 * HIDDEN)]
        gh = [sum(map(mul, Whh[i], h)) for i in range(3 * HIDDEN)]
        nh = [0.0] * HIDDEN
        for i in range(HIDDEN):
            r = sigmoid(gi[i] + gh[i] + bhh[i])
            z = sigmoid(gi[HIDDEN + i] + gh[HIDDEN + i] + bhh[HIDDEN + i])
            n = _tanh(gi[2 * HIDDEN + i] + r * (gh[2 * HIDDEN + i] + bhh[2 * HIDDEN + i]))
            nh[i] = (1.0 - z) * n + z * h[i]
            acc[i] += nh[i]
        h = nh
    feat = [acc[i] / k for i in range(HIDDEN)] + h
    _, logit = _readout(W, feat)
    p = sigmoid(logit)
    return p, 1.0 - 2.0 * p


# --- optional C11 kernel (stdlib ctypes; fail-closed to pure Python) ---------
def _verified_kernel_path(mdir: str):
    """Return the .so path only if SHA256SUMS pins it and O_NOFOLLOW read matches."""
    so_path = os.path.join(mdir, KERNEL_NAME)
    sums_path = os.path.join(mdir, "SHA256SUMS")
    if not (os.path.isfile(so_path) and os.path.isfile(sums_path)):
        return None
    try:
        sums = safe_read_bytes(sums_path, cap=MAX_CKPT_BYTES).decode("utf-8")
        raw = safe_read_bytes(so_path, cap=MAX_KERNEL_BYTES)
    except (OSError, RuntimeError, UnicodeDecodeError):
        return None
    want = None
    for line in sums.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[1] == KERNEL_NAME:
            want = parts[0]
            break
    if want is None or hashlib.sha256(raw).hexdigest() != want:
        return None
    return so_path


def _prepare_kernel(mdir: str, model: dict):
    so_path = _verified_kernel_path(mdir)
    if so_path is None:
        return None
    try:
        lib = ctypes.CDLL(so_path)
        gru = lib.homing_gru_forward
        gru.argtypes = [_PDP] * 11 + [ctypes.c_int, _PDP, _PDP]
        gru.restype = None
        cx = lib.homing_cx_forward
        cx.argtypes = [_PDP] * 17 + [ctypes.c_int, _PDP, _PDP]
        cx.restype = None
    except (OSError, AttributeError):
        return None
    W = model["W"]

    def arr(flat):
        return (_DP * len(flat))(*flat)

    def flat2(key):
        return [v for row in W[key] for v in row]

    a = {"mean": arr(model["mean"]), "std": arr(model["std"]),
         "Wr": arr(flat2("W_r.weight")), "br": arr(W["W_r.bias"]),
         "wf": arr(W["w_f.weight"][0]), "bf": arr(W["w_f.bias"])}
    if model["arch"] == "gru":
        a.update({"Wih": arr(flat2("gru.weight_ih_l0")), "bih": arr(W["gru.bias_ih_l0"]),
                  "Whh": arr(flat2("gru.weight_hh_l0")), "bhh": arr(W["gru.bias_hh_l0"])})
        fns = {"gru": gru}
    else:
        a.update({"Wth": arr(flat2("W_theta.weight")), "bth": arr(W["W_theta.bias"]),
                  "Wu": arr(flat2("W_u.weight")), "bu": arr(W["W_u.bias"]),
                  "gz": arr(W["g_z"]), "bz": arr(W["b_z"]),
                  "gv": arr(W["g_v"]), "bv": arr(W["b_v"]),
                  "ws": arr(W["w_s.weight"][0]), "bs": arr(W["w_s.bias"])})
        fns = {"cx": cx}
    return {"fns": fns, "a": a}


def _kernel_forward(kern: dict, arch: str, feats: list, k: int) -> tuple:
    a = kern["a"]
    fa = (_DP * (k * N_FEATURES))(*[v for row in feats[:k] for v in row])
    p, s = _DP(), _DP()
    if arch == "gru":
        kern["fns"]["gru"](a["Wih"], a["bih"], a["Whh"], a["bhh"],
                           a["Wr"], a["br"], a["wf"], a["bf"],
                           a["mean"], a["std"], fa, k, ctypes.byref(p), ctypes.byref(s))
    else:
        kern["fns"]["cx"](a["Wth"], a["bth"], a["Wu"], a["bu"],
                          a["gz"], a["bz"], a["gv"], a["bv"],
                          a["Wr"], a["br"], a["wf"], a["bf"],
                          a["ws"], a["bs"], a["mean"], a["std"], fa, k,
                          ctypes.byref(p), ctypes.byref(s))
    return p.value, s.value


def forward(model: dict, feats: list, k: int) -> tuple:
    check(1 <= k <= T_BINS, "prefix k out of range")
    check(len(feats) >= k, "feature rows shorter than prefix")
    kern = model.get("_kernel")
    if kern is not None:
        return _kernel_forward(kern, model["arch"], feats, k)
    if model["arch"] == "cx":
        return forward_cx(model, feats, k)
    if model["arch"] == "gru":
        return forward_gru(model, feats, k)
    raise RuntimeError("unsupported arch: " + str(model["arch"]))


def homing_state(p: float, score: float, cal: dict) -> str:
    if cal["p_lo"] <= p <= cal["p_hi"]:
        return "UNCERTAIN"
    if score >= cal["s_hi"]:
        return "CONVERGING"
    if score <= cal["s_lo"]:
        return "DRIFTING"
    return "ORBITING"


def run_inference(model: dict, sha: str, feats: list, k: int) -> dict:
    t0 = time.perf_counter()
    p, score = forward(model, feats, k)
    latency = (time.perf_counter() - t0) * 1000.0
    state = homing_state(p, score, model["cal"])
    return {
        "p_fail_or_stall": round(p, 6),
        "homing_score": round(score, 6),
        "homing_state": state,
        "confidence": round(max(p, 1.0 - p), 6),
        "n_steps": k,
        "latency_ms": round(latency, 4),
        "model_sha256": sha,
        "advisory_only": True,
        "tier0_veto": "Tier-0 timeout/turn guards remain authoritative",
    }


def _load_features_json(path: str) -> list:
    obj = json.loads(safe_read_bytes(path).decode("utf-8"))
    if isinstance(obj, dict) and "features" in obj:
        obj = obj["features"]
    check(isinstance(obj, list), "features-json must be a list of rows")
    rows = []
    for row in obj:
        if isinstance(row, dict):
            rows.append([float(row[name]) for name in FEATURE_NAMES])
        else:
            check(len(row) == N_FEATURES, "feature row width != 19")
            rows.append([float(v) for v in row])
    check(len(rows) >= 1, "no feature rows")
    return rows


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="aletheia-homing-cx pure-stdlib CPU inference (advisory)")
    g = ap.add_mutually_exclusive_group(required=False)
    g.add_argument("--log", type=str, help="worker/harness log to featurize live")
    g.add_argument("--features-json", type=str, help="JSON list of 19-feature prefix rows")
    ap.add_argument("--t", type=int, default=T_BINS, help="causal prefix length (1..20)")
    ap.add_argument("--model-dir", type=str, default=None)
    ap.add_argument("--self-test", action="store_true", help="load model and emit a readiness probe")
    args = ap.parse_args(argv)
    check(args.self_test or args.log or args.features_json,
          "one of --log / --features-json / --self-test is required")
    check(1 <= args.t <= T_BINS, "t must be in [1,20]")
    model, sha = load_model(args.model_dir)
    if args.self_test:
        print(json.dumps({"status": "ready", "arch": model["arch"], "model_sha256": sha},
                         sort_keys=True))
        return 0
    if args.log:
        feats = extract_features(safe_read_bytes(args.log))
    else:
        feats = _load_features_json(args.features_json)
    k = min(args.t, len(feats))
    result = run_inference(model, sha, feats, k)
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
