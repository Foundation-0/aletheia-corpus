#!/usr/bin/env python3
"""M2-v2 aletheia-vacuity-radar clean CPU inference CLI (Track S254 / EXP-Q122).

Loads the INT8 weight-only checkpoint with SHA-256 + O_NOFOLLOW verification,
cross-checking the checkpoint hash against BOTH model_manifest.json and SHA256SUMS
and the embedded meta against the manifest (a joint manifest+checkpoint swap fails
closed). Runs the v2 hybrid dilated-conv + line-attention tagger on CPU
(CUDA_VISIBLE_DEVICES=""), emits strict JSON: verdict (CLEAN/SUSPECT/UNCERTAIN),
top_class, p_vacuous, confidence, suspect_lines, latency_ms, model_sha256.
Inputs: --file <path> | --diff <git-diff-file> | --stdin [--lang python|lean].
--self-test runs a real forward-pass probe. --diff scans per file (dominant added
language, deterministic). Zero bare asserts, zero raw home paths emitted, advisory
only (Tier-0 vetoes).
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import sys
import time

os.environ["CUDA_VISIBLE_DEVICES"] = ""
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
import torch

import train_vacuity_v2 as tvv

torch.set_num_threads(4)
MAX_INPUT_BYTES = 1_000_000


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def model_dir() -> str:
    return os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels",
                        "m2-vacuity-radar")


def safe_read_bytes(path: str, cap: int = MAX_INPUT_BYTES) -> bytes:
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as fh:
        raw = fh.read(cap + 1)
    check(len(raw) <= cap, f"input too large: {path}")
    return raw


def _sha256sums(mdir: str) -> dict:
    raw = safe_read_bytes(os.path.join(mdir, "SHA256SUMS"), cap=4_000_000).decode("utf-8")
    entries = {}
    for line in raw.splitlines():
        line = line.strip()
        if not line:
            continue
        digest, name = line.split(None, 1)
        entries[name.lstrip("*")] = digest
    return entries


def load_model(mdir: str | None = None):
    mdir = mdir or model_dir()
    man = json.loads(safe_read_bytes(os.path.join(mdir, "model_manifest.json")).decode("utf-8"))
    sums = _sha256sums(mdir)
    raw = safe_read_bytes(os.path.join(mdir, man["int8_file"]), cap=64_000_000)
    sha = hashlib.sha256(raw).hexdigest()
    check(sha == man["int8_sha256"], f"checkpoint SHA-256 mismatch vs manifest: {sha} != {man['int8_sha256']}")
    check(man["int8_file"] in sums, f"SHA256SUMS missing entry for {man['int8_file']}")
    check(sha == sums[man["int8_file"]], f"checkpoint SHA-256 mismatch vs SHA256SUMS: {sha}")
    payload = torch.load(io.BytesIO(raw), map_location="cpu", weights_only=True)
    meta = payload["meta"]
    for key in ("params", "classes", "calibration", "promoted_seed", "schema_version", "corpus_sha256"):
        check(meta.get(key) == man.get(key), f"checkpoint meta/manifest mismatch on {key} (joint swap?)")
    model = tvv.Radar()
    model.load_state_dict(tvv.dequantize(payload))
    model.eval()
    return model, meta, sha


def infer_language(path: str | None, text: str, lang: str | None) -> str:
    if lang in ("python", "lean"):
        return lang
    if path and path.endswith(".lean"):
        return "lean"
    if text.lstrip().startswith(("import ", "theorem ", "namespace ", "/-", "def ")) and \
            (":=" in text or "theorem" in text or "namespace" in text):
        return "lean"
    return "python"


def parse_diff(diff_text: str) -> tuple:
    files = []
    cur_lang, cur_added = "python", []
    for line in diff_text.splitlines():
        if line.startswith("+++ "):
            if cur_added:
                files.append((cur_lang, cur_added))
            cur_added = []
            cur_lang = "lean" if line[4:].strip().endswith(".lean") else "python"
        elif line.startswith("+") and not line.startswith("+++"):
            cur_added.append(line[1:])
    if cur_added:
        files.append((cur_lang, cur_added))
    if not files:
        return "", "python"
    counts = {}
    for lang, lines in files:
        counts[lang] = counts.get(lang, 0) + len(lines)
    lang = max(sorted(counts), key=lambda k: counts[k])
    text = "\n".join(ln for _, lines in files for ln in lines)
    return text, lang


def suspect_lines(p_line: np.ndarray, nlines: int, k: int) -> list:
    order = np.argsort(-p_line[:nlines], kind="mergesort")[:k]
    return [{"line": int(i) + 1, "score": round(float(p_line[i]), 4)} for i in order]


def run_snippet(model, meta, sha, text: str, language: str, topk: int) -> dict:
    t0 = time.perf_counter()
    batch = tvv.single_batch(text, language)
    with torch.no_grad():
        logits, pl = model(batch)
    probs = torch.softmax(logits, 1)[0].numpy()
    p_line = pl[0].numpy()
    cal = meta["calibration"]
    pv = float(1.0 - probs[0])
    conf = float(probs.max())
    if conf < cal.get("min_conf", 0.40):
        verdict = "UNCERTAIN"
    elif pv <= cal["t_clean"]:
        verdict = "CLEAN"
    elif pv >= cal["t_suspect"]:
        verdict = "SUSPECT"
    else:
        verdict = "UNCERTAIN"
    latency = (time.perf_counter() - t0) * 1000.0
    nlines = min(len(text.split("\n")), meta["max_lines"])
    return {"verdict": verdict, "top_class": meta["classes"][int(probs.argmax())],
            "p_vacuous": round(pv, 4), "confidence": round(conf, 4), "language": language,
            "suspect_lines": suspect_lines(p_line, nlines, topk),
            "latency_ms": round(latency, 3), "model_sha256": sha,
            "advisory_only": True, "tier0_veto": "aletheia audit-check remains authoritative"}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="aletheia-vacuity-radar CPU inference (advisory)")
    g = ap.add_mutually_exclusive_group(required=False)
    g.add_argument("--file", type=str, help="source file to scan")
    g.add_argument("--diff", type=str, help="git diff file to scan (added lines)")
    g.add_argument("--stdin", action="store_true", help="read snippet from stdin")
    ap.add_argument("--lang", choices=("python", "lean"), default=None)
    ap.add_argument("--topk", type=int, default=3)
    ap.add_argument("--model-dir", type=str, default=None)
    ap.add_argument("--self-test", action="store_true", help="load model and run a forward-pass readiness probe")
    args = ap.parse_args(argv)
    check(args.self_test or args.file or args.diff or args.stdin,
          "one of --file / --diff / --stdin is required (or --self-test)")
    check(1 <= args.topk <= 10, "topk must be in [1,10]")
    model, meta, sha = load_model(args.model_dir)
    if args.self_test:
        probe = "def check(x):\n    return x == x\n"
        out = run_snippet(model, meta, sha, probe, "python", args.topk)
        check(out["verdict"] in ("CLEAN", "SUSPECT", "UNCERTAIN"), "self-test probe forward pass failed")
        print(json.dumps({"status": "ready", "model_sha256": sha, "params": meta["params"],
                          "classes": meta["classes"], "self_test_probe": out}, sort_keys=True))
        return 0
    if args.file:
        text = safe_read_bytes(args.file).decode("utf-8", errors="replace")
        language = infer_language(args.file, text, args.lang)
    elif args.diff:
        text, dlang = parse_diff(safe_read_bytes(args.diff).decode("utf-8", errors="replace"))
        language = args.lang or dlang
    else:
        text = sys.stdin.read()
        check(len(text.encode("utf-8")) <= MAX_INPUT_BYTES, "stdin too large")
        language = infer_language(None, text, args.lang)
    print(json.dumps(run_snippet(model, meta, sha, text, language, args.topk), sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
