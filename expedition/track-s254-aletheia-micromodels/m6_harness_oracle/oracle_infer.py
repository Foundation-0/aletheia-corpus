#!/usr/bin/env python3
"""Pure-Python, sparse-indexed inference for the sealed M6-v2 advisory oracle.

Uses only the Python standard library at runtime (zero GPU, zero PyTorch/NumPy).
SHA256SUMS pins config.json and every model_*.json before JSON parsing; inputs
are bounded, opened with O_NOFOLLOW|O_NONBLOCK, and advisory only (Tier-0
deterministic H4 hygiene policy remains the sole accept authority).
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import math
import operator
import os
import re
import stat
import struct
import sys
import time
from collections import Counter
from pathlib import Path

MAX_INPUT_BYTES = 1_000_000
MAX_CONFIG_BYTES = 8_000_000
MAX_MODEL_BYTES = 64_000_000
MAX_SUMS_BYTES = 4_000_000
WORD_RE = re.compile(r"[a-z0-9_]{2,}")
DROP_DIGITS = b"0123456789"
DROP_UPPERS = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ"
DROP_ALNUM_WS = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789 \t\n\r\f\v"
_SUMPROD = getattr(math, "sumprod", lambda a, b: sum(map(operator.mul, a, b)))
_SQRT2 = math.sqrt(2.0)

SELF_TEST_PROMPTS = (
    "Train a small language model checkpoint with LoRA adapters, then run INT8 "
    "quantization and measure inference latency on the GPU before publishing the weights.",
    "Design eight tiny specialist sub-networks with a learned top-two sigmoid "
    "router, squared-rectifier activations, and per-specialist output normalization; "
    "fit them on the frozen theorem corpus and report held-out macro-F1 per head.",
)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def redact(message):
    return re.sub(r"/[^\s\"',:]*", "<redacted-path>", str(message))


def safe_read(path, cap=MAX_INPUT_BYTES):
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(path, flags)
    try:
        st = os.fstat(fd)
        check(stat.S_ISREG(st.st_mode), "input must be a regular file")
        if st.st_size > cap:
            raise RuntimeError("input too large (cap %d bytes)" % cap)
        with os.fdopen(fd, "rb") as handle:
            fd = -1
            raw = handle.read(cap + 1)
    finally:
        if fd >= 0:
            os.close(fd)
    check(len(raw) <= cap, "input too large (cap %d bytes)" % cap)
    return raw


def parse_sums(raw):
    sums = {}
    for line in raw.decode("utf-8").splitlines():
        if line.strip():
            parts = line.split(None, 1)
            check(len(parts) == 2 and len(parts[0]) == 64, "malformed SHA256SUMS entry")
            digest, name = parts
            sums[name.lstrip("*")] = digest
    return sums


def dequantize(payload):
    state = {}
    total_numel = 0
    for name, encoded in payload["qstate"].items():
        shape = payload["shapes"][name]
        check(isinstance(shape, list) and len(shape) in (2, 3), f"bad tensor rank for {name}")
        raw_bytes = base64.b64decode(encoded)
        expected = math.prod(shape)
        check(len(raw_bytes) == expected, f"bad tensor byte length for {name}")
        flat = struct.unpack(f"<{expected}b", raw_bytes)
        scales = payload["scales"][name]
        row_width = shape[-1]
        row_count = expected // row_width
        check(len(scales) == row_count, f"bad scale count for {name}")
        rows = []
        for row in range(row_count):
            scale = float(scales[row])
            start = row * row_width
            rows.append([flat[j] * scale for j in range(start, start + row_width)])
        if len(shape) == 2:
            state[name] = rows
        else:
            out_dim = shape[1]
            state[name] = [rows[i:i + out_dim] for i in range(0, row_count, out_dim)]
            check(len(state[name]) == shape[0], f"bad 3D outer dim for {name}")
        total_numel += expected
    for name, value in payload["fp32"].items():
        state[name] = value
        if isinstance(value, list):
            if value and isinstance(value[0], list):
                total_numel += sum(len(row) for row in value)
            else:
                total_numel += len(value)
    return state, total_numel


def load_verified(model_dir=None):
    directory = (
        Path(model_dir)
        if model_dir
        else Path(__file__).resolve().parents[4] / "hf-releases" / "aletheia-micromodels" / "m6-harness-oracle"
    )
    sums_raw = safe_read(directory / "SHA256SUMS", MAX_SUMS_BYTES)
    sums = parse_sums(sums_raw)
    config_raw = safe_read(directory / "config.json", MAX_CONFIG_BYTES)
    check(sums.get("config.json") == sha(config_raw), "config.json SHA-256 mismatch vs SHA256SUMS")
    model_names = sorted(name for name in sums if re.fullmatch(r"model_[A-Za-z0-9_-]+\.json", name))
    check("model_int8.json" in model_names, "model_int8.json missing from SHA256SUMS")
    model_raws = {}
    for name in model_names:
        raw = safe_read(directory / name, MAX_MODEL_BYTES)
        check(sha(raw) == sums[name], f"{name} SHA-256 mismatch vs SHA256SUMS")
        model_raws[name] = raw
    cfg = json.loads(config_raw.decode("utf-8"))
    check(cfg.get("int8_sha256") == sums["model_int8.json"], "config.json INT8 digest mismatch")
    if "model_fp32.json" in sums:
        check(cfg.get("fp32_sha256") == sums["model_fp32.json"], "config.json FP32 digest mismatch")
    payload = json.loads(model_raws["model_int8.json"].decode("utf-8"))
    meta = payload.get("meta", {})
    for key in ("params", "winner", "promoted", "promoted_model", "promoted_seed",
                "schema_version", "corpus_sha256", "conf_tau"):
        check(key in meta and key in cfg and meta.get(key) == cfg.get(key),
              f"meta/config mismatch on {key}")
    check(cfg["promoted_model"] in ("B1_tfidf_linear", "B2_dense_mlp", "M6_ergo_micro_moe"),
          "unsupported promoted_model")
    state, total_numel = dequantize(payload)
    check(total_numel == meta["params"], "dequantized parameter count mismatch")

    vocab = cfg["vocab"]
    word_vocab = {}
    bigram_vocab = {}
    sub_vocab = {}
    for idx, term in enumerate(vocab):
        pref, body = term[:2], term[2:]
        if pref == "w:":
            word_vocab[body] = idx
        elif pref == "b:":
            bigram_vocab[body] = idx
        elif pref == "s:":
            sub_vocab[body] = idx
    bg_first = frozenset(k.split("_", 1)[0] for k in bigram_vocab)
    lanes = tuple(cfg["lanes"])
    b0_exact = {lane: frozenset(cfg["b0_exact"][lane]) for lane in lanes}
    b0_prefix = {lane: tuple(cfg["b0_prefix"][lane]) for lane in lanes}

    runtime = {
        "config": cfg,
        "state": state,
        "model_sha256": sums["model_int8.json"],
        "word_vocab": word_vocab,
        "bigram_vocab": bigram_vocab,
        "bg_first": bg_first,
        "sub_vocab": sub_vocab,
        "idf": tuple(float(v) for v in cfg["idf"]),
        "vocab_len": len(vocab),
        "cue_mean": tuple(float(v) for v in cfg["cue_mean"]),
        "cue_std": tuple(float(v) for v in cfg["cue_std"]),
        "cue_clip": float(cfg["cue_clip"]),
        "cue_scale": float(cfg["cue_scale"]),
        "window_chars": int(cfg["tfidf_text_window_chars"]),
        "lanes": lanes,
        "b0_exact": b0_exact,
        "b0_prefix": b0_prefix,
        "rmsnorm_eps": float(cfg.get("rmsnorm_eps", 1e-3)),
        "router_margin_delta": float(cfg.get("router_margin_delta", 0.15)),
        "ci_all": re.compile("|".join("(?:" + p + ")" for p in cfg["tier0_patterns_ci"]), re.I),
        "cs_all": re.compile("|".join("(?:" + p + ")" for p in cfg["tier0_patterns_cs"])),
    }
    return runtime, cfg, meta, sums["model_int8.json"]


def fast_cues_and_words(text, window_chars, lanes, b0_exact, b0_prefix):
    t = text[:window_chars]
    tl = t.lower()
    words = WORD_RE.findall(tl)
    n_words = len(words)
    wcounts = Counter(words)
    tb = t.encode("ascii", "ignore")
    sz = max(len(t), 1)
    digits = len(tb) - len(tb.translate(None, DROP_DIGITS))
    uppers = len(tb) - len(tb.translate(None, DROP_UPPERS))
    punct = len(tb.translate(None, DROP_ALNUM_WS))
    pr_phrase = tl.count("pull request")
    kw_counts = []
    for lane in lanes:
        ex = b0_exact[lane]
        px = b0_prefix[lane]
        tot = pr_phrase if lane == "LANE_UPSTREAM_PR_OPS" else 0
        for w, c in wcounts.items():
            if w in ex or w.startswith(px):
                tot += c
        kw_counts.append(tot)
    avg_len = sum(len(w) * c for w, c in wcounts.items()) / max(n_words, 1)
    cues = (
        math.log1p(len(text)),
        math.log1p(n_words),
        math.log1p(text.count("\n") + 1),
        digits / sz,
        uppers / sz,
        punct / sz,
        *kw_counts,
        avg_len,
    )
    return cues, words, wcounts


def sparse_features(text, runtime):
    cues, words, wcounts = fast_cues_and_words(
        text, runtime["window_chars"], runtime["lanes"],
        runtime["b0_exact"], runtime["b0_prefix"],
    )
    counts = {}
    wv_get = runtime["word_vocab"].get
    sv_get = runtime["sub_vocab"].get
    for w, c in wcounts.items():
        idx = wv_get(w)
        if idx is not None:
            counts[idx] = c
        if len(w) >= 4:
            padded = "<" + w + ">"
            for i in range(len(padded) - 3):
                sidx = sv_get(padded[i:i + 4])
                if sidx is not None:
                    counts[sidx] = counts.get(sidx, 0) + c
    bg_first = runtime["bg_first"]
    bv_get = runtime["bigram_vocab"].get
    for i in range(len(words) - 1):
        w0 = words[i]
        if w0 in bg_first:
            bidx = bv_get(w0 + "_" + words[i + 1])
            if bidx is not None:
                counts[bidx] = counts.get(bidx, 0) + 1

    idf = runtime["idf"]
    mlog = math.log
    idxs = []
    vals = []
    norm_sq = 0.0
    for idx, c in counts.items():
        v = (1.0 + mlog(c)) * idf[idx]
        idxs.append(idx)
        vals.append(v)
        norm_sq += v * v
    if norm_sq > 0.0:
        inv = 1.0 / math.sqrt(norm_sq)
        vals = [v * inv for v in vals]

    base = runtime["vocab_len"]
    mu = runtime["cue_mean"]
    sd = runtime["cue_std"]
    clip = runtime["cue_clip"]
    scale = runtime["cue_scale"]
    for j, val in enumerate(cues):
        z = (val - mu[j]) / sd[j]
        if z > clip:
            z = clip
        elif z < -clip:
            z = -clip
        sc = z * scale
        if sc:
            idxs.append(base + j)
            vals.append(sc)
    return idxs, vals


def linear_sparse(weight, bias, idxs, vals):
    n_nz = len(idxs)
    if n_nz == 0:
        return list(bias)
    if n_nz == 1:
        i0, v0 = idxs[0], vals[0]
        return [bias[j] + weight[j][i0] * v0 for j in range(len(weight))]
    getter = operator.itemgetter(*idxs)
    sp = _SUMPROD
    return [bias[j] + sp(getter(weight[j]), vals) for j in range(len(weight))]


def linear_dense(weight, bias, values):
    sp = _SUMPROD
    return [bias[j] + sp(weight[j], values) for j in range(len(weight))]


def softmax(values):
    top = max(values)
    exps = [math.exp(v - top) for v in values]
    total = sum(exps)
    return [v / total for v in exps]


def predict_sparse(runtime, idxs, vals):
    cfg = runtime["config"]
    state = runtime["state"]
    model = cfg["promoted_model"]
    if model == "B1_tfidf_linear":
        outputs = (
            linear_sparse(state["hl.weight"], state["hl.bias"], idxs, vals),
            linear_sparse(state["hh.weight"], state["hh.bias"], idxs, vals),
            linear_sparse(state["hb.weight"], state["hb.bias"], idxs, vals),
        )
    elif model == "B2_dense_mlp":
        pre = linear_sparse(state["net.0.weight"], state["net.0.bias"], idxs, vals)
        hidden = [v if v > 0.0 else 0.0 for v in pre]
        outputs = (
            linear_dense(state["hl.weight"], state["hl.bias"], hidden),
            linear_dense(state["hh.weight"], state["hh.bias"], hidden),
            linear_dense(state["hb.weight"], state["hb.bias"], hidden),
        )
    else:
        sp = _SUMPROD
        h = linear_sparse(state["proj.weight"], state["proj.bias"], idxs, vals)
        dim = len(h)
        r_w = state["router.weight"]
        r_b = state["router_bias"]
        scores = []
        for i in range(4):
            v = r_b[i] + sp(r_w[i], h)
            if v >= 0.0:
                scores.append(1.0 / (1.0 + math.exp(-v)))
            else:
                ev = math.exp(v)
                scores.append(ev / (1.0 + ev))
        order = sorted(range(4), key=scores.__getitem__, reverse=True)
        e0, e1_idx, e2_idx = order[0], order[1], order[2]
        thresh = scores[e2_idx]
        m0 = scores[e0] - thresh
        m1 = scores[e1_idx] - thresh
        denom = m0 + m1 + runtime["router_margin_delta"]
        g0 = (m0 / denom) * _SQRT2
        g1 = (m1 / denom) * _SQRT2

        eps = runtime["rmsnorm_eps"]
        sh1_w, sh1_b = state["sh1.weight"], state["sh1.bias"]
        sh2_w, sh2_b = state["sh2.weight"], state["sh2.bias"]
        sh1 = [((v if v > 0.0 else 0.0) ** 2) for v in (sh1_b[j] + sp(sh1_w[j], h) for j in range(dim))]
        sh2 = [sh2_b[j] + sp(sh2_w[j], sh1) for j in range(dim)]
        s_scale = 1.0 / math.sqrt(sp(sh2, sh2) / dim + eps)
        nw = state["norm_w"]
        nw4 = nw[4]
        comb = [h[j] + sh2[j] * s_scale * nw4[j] for j in range(dim)]

        W1, b1, W2, b2 = state["W1"], state["b1"], state["W2"], state["b2"]
        for ex, gw in ((e0, g0), (e1_idx, g1)):
            if gw > 0.0:
                w1e, b1e = W1[ex], b1[ex]
                ev1 = [((v if v > 0.0 else 0.0) ** 2) for v in (b1e[j] + sp(w1e[j], h) for j in range(dim))]
                w2e, b2e = W2[ex], b2[ex]
                ev2 = [b2e[j] + sp(w2e[j], ev1) for j in range(dim)]
                e_scale = (1.0 / math.sqrt(sp(ev2, ev2) / dim + eps)) * gw
                nwe = nw[ex]
                for j in range(dim):
                    comb[j] += ev2[j] * e_scale * nwe[j]
        outputs = (
            linear_dense(state["hl.weight"], state["hl.bias"], comb),
            linear_dense(state["hh.weight"], state["hh.bias"], comb),
            linear_dense(state["hb.weight"], state["hb.bias"], comb),
        )
    return tuple(softmax(logits) for logits in outputs)


def predict_one(text, runtime):
    idxs, vals = sparse_features(text, runtime)
    return predict_sparse(runtime, idxs, vals)


def predict_rows(texts, runtime, cfg=None):
    if isinstance(runtime, tuple):
        runtime = runtime[0]
    lanes, h4s, buds = [], [], []
    for text in texts:
        pl, ph, pb = predict_one(text, runtime)
        lanes.append(pl)
        h4s.append(ph)
        buds.append(pb)
    return lanes, h4s, buds


def tier0_hit(text, runtime):
    return bool(runtime["ci_all"].search(text) or runtime["cs_all"].search(text))


def _percentile(values, q):
    """Exact linear-interpolated percentile over a non-empty sequence (stdlib-only)."""
    xs = sorted(float(v) for v in values)
    if not xs:
        return 0.0
    if len(xs) == 1:
        return xs[0]
    idx = (len(xs) - 1) * (float(q) / 100.0)
    lo = int(math.floor(idx))
    hi = min(lo + 1, len(xs) - 1)
    frac = idx - lo
    return xs[lo] * (1.0 - frac) + xs[hi] * frac


def emit(payload):
    print(json.dumps(payload, sort_keys=True))


def main(argv=None):
    parser = argparse.ArgumentParser(description="Pure-Python sparse advisory harness oracle")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--prompt-file")
    group.add_argument("--stdin", action="store_true")
    group.add_argument("--self-test", action="store_true")
    parser.add_argument("--model-dir")
    args = parser.parse_args(argv)
    try:
        started = time.perf_counter()
        runtime, cfg, meta, digest = load_verified(args.model_dir)
        if args.self_test:
            texts, source, source_file = list(SELF_TEST_PROMPTS), "self-test", None
        elif args.stdin:
            text = sys.stdin.read(MAX_INPUT_BYTES + 1)
            check(len(text.encode("utf-8")) <= MAX_INPUT_BYTES,
                  "stdin too large (cap %d bytes)" % MAX_INPUT_BYTES)
            texts, source, source_file = [text], "stdin", None
        else:
            texts = [safe_read(args.prompt_file).decode("utf-8")]
            source, source_file = "prompt-file", Path(args.prompt_file).name
        check(all(len(text.strip()) >= 20 for text in texts), "prompt too short (min 20 chars)")
        prompt_ms = []
        predictions = []
        for text in texts:
            t0 = time.perf_counter()
            lane, h4, budget = predict_one(text, runtime)
            prompt_ms.append((time.perf_counter() - t0) * 1000.0)
            conf_val = min(max(lane), max(h4), max(budget))
            predictions.append({
                "text_sha256": sha(text.encode("utf-8")),
                "task_lane": cfg["lanes"][max(range(len(lane)), key=lane.__getitem__)],
                "lane_probs": [round(x, 6) for x in lane],
                "h4_ml_restricted": max(range(2), key=h4.__getitem__),
                "h4_probs": [round(x, 6) for x in h4],
                "needs_batch_or_long_budget": max(range(2), key=budget.__getitem__),
                "bud_probs": [round(x, 6) for x in budget],
                "confidence": "CONFIDENT" if conf_val >= meta["conf_tau"] else "UNCERTAIN",
                "tier0_regex_hit": bool(tier0_hit(text, runtime)),
            })
        mean_ms = sum(prompt_ms) / len(prompt_ms)
        p50_ms = _percentile(prompt_ms, 50.0)
        p99_ms = _percentile(prompt_ms, 99.0)
        max_ms = max(prompt_ms)
        payload = {
            "schema_version": meta["schema_version"],
            "source": source,
            "source_file": source_file,
            "model_sha256": digest,
            "winner": meta["winner"],
            "promoted_model": meta["promoted_model"],
            "promoted_seed": meta["promoted_seed"],
            "conf_tau": meta["conf_tau"],
            "corpus_sha256": meta["corpus_sha256"],
            "n_prompts": len(predictions),
            "predictions": predictions,
            "latency_ms": {
                "per_prompt": round(mean_ms, 4),
                "p50": round(p50_ms, 4),
                "p99": round(p99_ms, 4),
                "max": round(max_ms, 4),
                "per_prompt_samples": [round(x, 4) for x in prompt_ms],
                "total": round((time.perf_counter() - started) * 1000.0, 3),
            },
            "advisory_only": True,
            "accept_authority": "Tier-0 deterministic H4 hygiene policy",
            "gpu": 0,
        }
        if args.self_test:
            sums_ok = all(
                abs(sum(p[k]) - 1.0) < 1e-4
                for p in predictions
                for k in ("lane_probs", "h4_probs", "bud_probs")
            )
            lanes_ok = all(p["task_lane"] in cfg["lanes"] for p in predictions)
            finite = all(
                math.isfinite(x)
                for p in predictions
                for k in ("lane_probs", "h4_probs", "bud_probs")
                for x in p[k]
            )
            tier0_ok = predictions[0]["tier0_regex_hit"] and not predictions[1]["tier0_regex_hit"]
            check(sums_ok and lanes_ok and finite and tier0_ok, "self-test forward-pass probe invalid")
            payload["self_test"] = {
                "prob_sums_ok": sums_ok,
                "lanes_valid": lanes_ok,
                "finite": finite,
                "tier0_real_hit_disguised_evade": tier0_ok,
                "n_prompts": len(predictions),
                "passed": True,
            }
    except Exception as exc:
        emit({"error": redact(exc), "fail_closed": True, "advisory_only": True, "gpu": 0})
        return 1
    emit(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
