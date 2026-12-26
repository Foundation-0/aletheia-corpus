"""Forensic Unpacking, Node Cross-Verification, and Full Spectral/Head/Pointer/Binary-Raster
Tomography of EIM-1 Daughter (daughter-poetry-sampler, 491,520 trainable / 638,976 total params).

CPU-only, deterministic, R4 clean (0 bare asserts).
"""
from __future__ import annotations

import ast
import base64
import hashlib
import json
import math
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
import numpy as np

OUT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/daughter_forensics")


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def load_daughter():
    s1 = (OUT / "script_1.js").read_text(encoding="utf-8")
    m_meta = re.search(r"const meta = (\{.*?\});", s1)
    m_pack = re.search(r"const packed = '([A-Za-z0-9+/=]+)';", s1)
    check(m_meta is not None and m_pack is not None, "failed to parse meta/packed from script_1.js")
    meta = json.loads(m_meta.group(1))
    raw_bytes = base64.b64decode(m_pack.group(1))
    offset = 0
    W = {}
    for name, shape in meta["weights"]:
        rows, cols = shape
        n = rows * cols
        arr = np.frombuffer(raw_bytes, dtype="<f4", count=n, offset=offset).reshape(rows, cols).copy()
        offset += n * 4
        W[name] = arr
    check(offset == len(raw_bytes), f"offset {offset} != len {len(raw_bytes)}")
    return meta, raw_bytes, W


def mulberry32(seed: int):
    s = seed & 0xFFFFFFFF

    def rand() -> float:
        nonlocal s
        s = (s + 0x6D2B79F5) & 0xFFFFFFFF
        z = ((s ^ (s >> 15)) * (1 | s)) & 0xFFFFFFFF
        z = (z ^ ((z + (((z ^ (z >> 7)) * (61 | z)) & 0xFFFFFFFF)) & 0xFFFFFFFF)) & 0xFFFFFFFF
        return ((z ^ (z >> 14)) & 0xFFFFFFFF) / 4294967296.0

    return rand


class DaughterModel:
    """Exact Python replica of script_0.js (configurable dtype: float64 matches JS, float32 tests FP32)."""

    def __init__(self, meta: dict, W: dict, dtype=np.float64):
        self.meta = meta
        self.c = meta["c"]
        self.page = meta["page"]
        self.letters = {ch: i for i, ch in enumerate(self.page)}
        self.dtype = dtype
        self.W = {k: v.astype(dtype) for k, v in W.items()}
        # Precompute factored embeddings: E[w] = W_word[:, w] + W_meaning @ D[:, w]
        D = self.W["descriptors"]  # [128, 384]
        self.E_in_word = self.W["input.word"].T.copy()  # [384, 128]
        self.E_in_mean = (self.W["input.meaning"] @ D).T.copy()  # [384, 128]
        self.E_in = self.E_in_word + self.E_in_mean
        self.E_out_word = self.W["output.word"].T.copy()
        self.E_out_mean = (self.W["output.meaning"] @ D).T.copy()
        self.E_out = self.E_out_word + self.E_out_mean
        self.scale = dtype(1.0 / math.sqrt(self.c["width"]))
        self.half = self.c["width"] // 2

    def _rms(self, x: np.ndarray) -> np.ndarray:
        norm = np.sqrt(np.dot(x, x) / x.shape[0] + self.dtype(1e-6))
        return x / norm

    def _softmax(self, z: np.ndarray) -> np.ndarray:
        m = np.max(z)
        e = np.exp(z - m)
        return e / np.sum(e)

    def _affinity(self, name: str, pos_idx: int, x: np.ndarray, memory: list, trace: dict | None = None):
        now = len(memory) - 1
        q = self.W[name + ".q"] @ x
        k_raw = self.W[name + ".k"] @ x
        nxt = k_raw[: self.half].copy()
        k = k_raw.copy()
        if now > 0:
            k[: self.half] = memory[now - 1][name]["next"]
        else:
            k[: self.half] = 0.0
        memory[now][name] = {"k": k, "next": nxt}
        pos_row = self.W[f"position.{pos_idx}"][now, : now + 1]
        Ks = np.stack([m[name]["k"] for m in memory], axis=0)  # [now+1, 128]
        s_prev = (Ks[:, : self.half] @ q[: self.half]) * self.scale
        s_curr = (Ks[:, self.half :] @ q[self.half :]) * self.scale
        scores = s_prev + s_curr + pos_row
        if trace is not None:
            trace[name] = {
                "s_prev": s_prev,
                "s_curr": s_curr,
                "s_pos": pos_row,
                "scores": scores,
                "q_prev_norm": float(np.linalg.norm(q[: self.half])),
                "q_curr_norm": float(np.linalg.norm(q[self.half :])),
                "k_prev_norm": float(np.linalg.norm(k[: self.half])),
                "k_curr_norm": float(np.linalg.norm(k[self.half :])),
            }
        return scores

    def step(self, word: int, memory: list, record_trace: bool = False):
        note = {"word": word}
        memory.append(note)
        now = len(memory) - 1
        x = self.E_in[word].copy()
        trace = {"word": word, "pos": now, "aff": {}, "attn_w": {}, "mlp_bin": {}} if record_trace else None

        for li in range(self.c["layers"]):
            att_in = self._rms(x)
            for hi in range(self.c["heads"]):
                hname = f"layers.{li}.heads.{hi}"
                scores = self._affinity(hname, hi, att_in, memory, trace["aff"] if trace else None)
                w = self._softmax(scores)
                v_now = self.W[hname + ".v"] @ att_in
                memory[now][hname]["v"] = v_now
                Vs = np.stack([m[hname]["v"] for m in memory], axis=0)
                v_mix = w @ Vs
                x = x + (self.W[hname + ".o"] @ v_mix)
                if trace is not None:
                    trace["attn_w"][hname] = w
            mlp_in = self._rms(x)
            hid = np.maximum(self.dtype(0.0), self.W[f"layers.{li}.first"] @ mlp_in)
            x = x + (self.W[f"layers.{li}.second"] @ hid)
            if trace is not None:
                trace["mlp_bin"][f"L{li}"] = (hid > 0).astype(np.uint8)

        normed = self._rms(x)
        vocab_logits = self.E_out @ normed + self.W["bias"][now]
        repeat = self._affinity("pointer", self.c["heads"], normed, memory, trace["aff"] if trace else None)
        both = self._softmax(np.concatenate([vocab_logits, repeat]))
        V = self.c["vocab"]
        probs_vocab_part = both[:V].copy()
        probs_ptr_part = both[V:].copy()
        probs = probs_vocab_part.copy()
        for i, m in enumerate(memory):
            probs[m["word"]] += probs_ptr_part[i]
        logp = np.log(probs)
        if trace is not None:
            vocab_only = self._softmax(vocab_logits)
            ptr_mass = float(np.sum(probs_ptr_part))
            ptr_per_word = np.zeros(V, dtype=np.float64)
            for i, m in enumerate(memory):
                ptr_per_word[m["word"]] += float(probs_ptr_part[i])
            trace["ptr_mass"] = ptr_mass
            trace["probs_joint"] = probs.astype(np.float64)
            trace["probs_vocab_only"] = vocab_only.astype(np.float64)
            trace["probs_vocab_part"] = probs_vocab_part.astype(np.float64)
            trace["probs_ptr_part"] = probs_ptr_part.astype(np.float64)
            trace["ptr_per_word"] = ptr_per_word
            trace["history_words"] = [m["word"] for m in memory]
        return logp, trace

    def write_and_sample(self, prompt_text: str, length: int, temperature: float, seed: int, record: bool = False):
        memory = []
        last_logp = None
        period = self.c["period"]
        traces = []

        def push_char(ch: str, rec: bool):
            nonlocal memory, last_logp
            if len(memory) == period:
                earlier = memory[period // 2 :]
                memory = []
                for note in earlier:
                    last_logp, _ = self.step(note["word"], memory, record_trace=False)
            wid = self.letters.get(ch, 1)
            last_logp, tr = self.step(wid, memory, record_trace=rec)
            if rec and tr is not None:
                traces.append(tr)

        for ch in prompt_text:
            push_char(ch, False)
        # Re-record on the prompt-ending state isn't needed; capture traces during generation steps!
        # Wait: first sampled token uses the last_logp from the last prompt char, so record the last prompt step too!
        memory = []
        for idx, ch in enumerate(prompt_text):
            push_char(ch, record and (idx == len(prompt_text) - 1))

        rng = mulberry32(seed)
        gen_chars = []
        gen_ids = []
        step_logps = []
        for n in range(1, length + 1):
            lp = last_logp.astype(np.float32).copy()  # matches JS Float32Array.from(this.#lastLogProbs)
            step_logps.append(lp.copy())
            lp64 = lp.astype(np.float64)
            lp64[1] = -np.inf
            mx = float(np.max(lp64))
            probs = np.exp((lp64 - mx) / temperature)
            total = float(np.sum(probs))
            draw = rng() * total
            chosen = int(np.argmax(lp64))
            for i in range(len(probs)):
                draw -= float(probs[i])
                if draw < 0.0:
                    chosen = i
                    break
            if record and traces:
                traces[-1]["sampled_id"] = chosen
                traces[-1]["sampled_char"] = self.page[chosen]
            tok = self.page[chosen]
            gen_chars.append(tok)
            gen_ids.append(chosen)
            if n < length:
                push_char(tok, record)
        return "".join(gen_chars), gen_ids, np.stack(step_logps, axis=0), traces


def verify_against_node(meta: dict, raw_bytes: bytes, W: dict) -> dict:
    """Run verbatim script_0.js under node and compare FP64 & FP32 Python outputs step-for-step."""
    js_harness = r"""
const fs = require('fs');
const out = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/daughter_forensics';
const workerSrc = fs.readFileSync(out + '/script_0.js', 'utf8');
const meta = JSON.parse(fs.readFileSync(out + '/meta.json', 'utf8'));
const s1 = fs.readFileSync(out + '/script_1.js', 'utf8');
const m = s1.match(/const packed = '([A-Za-z0-9+/=]+)';/);
const buf = Buffer.from(m[1], 'base64');
const ab = buf.buffer.slice(buf.byteOffset, buf.byteOffset + buf.byteLength);

// Evaluate worker source with stubbed self
const self = {};
eval(workerSrc);
const model = createModel(meta, ab);
const tokens = Array.from(model.page);

const cases = [
  {prompt: '~今夜的月', length: 32, temperature: 0.85, seed: 42},
  {prompt: '~花兒', length: 145, temperature: 0.85, seed: 1337},
  {prompt: '~你還記得嗎？', length: 24, temperature: 0.5, seed: 2026},
];

const results = [];
for (const tc of cases) {
  const ctx = model.context();
  ctx.write(tc.prompt);
  const rng = generator(tc.seed >>> 0);
  let text = '';
  const logps = [];
  for (let n = 1; n <= tc.length; n++) {
    const lp = ctx.logProbs();
    logps.push(Array.from(lp));
    const idx = sample(lp, tc.temperature, rng);
    const tok = tokens[idx];
    text += tok;
    if (n < tc.length) ctx.write(tok);
  }
  results.push({tc, text, logps});
}
fs.writeFileSync(out + '/node_ref.json', JSON.stringify(results));
console.log('NODE_OK', results.map(r => r.text.slice(0, 20)));
"""
    proc = subprocess.run(["node", "-e", js_harness], capture_output=True, text=True, check=True)
    node_res = json.loads((OUT / "node_ref.json").read_text(encoding="utf-8"))

    m64 = DaughterModel(meta, W, dtype=np.float64)
    m32 = DaughterModel(meta, W, dtype=np.float32)

    report = {"node_stdout": proc.stdout.strip(), "cases": []}
    max_err64_all = 0.0
    max_err32_all = 0.0
    exact_text_64 = 0
    exact_text_32 = 0

    for item in node_res:
        tc = item["tc"]
        ref_text = item["text"]
        ref_lp = np.array(item["logps"], dtype=np.float64)

        txt64, _, lp64, _ = m64.write_and_sample(tc["prompt"], tc["length"], tc["temperature"], tc["seed"], False)
        txt32, _, lp32, _ = m32.write_and_sample(tc["prompt"], tc["length"], tc["temperature"], tc["seed"], False)

        # Also compare FP32 teacher-forced on ref_text (in case FP32 diverges in sampling on a borderline draw)
        mem32 = []
        tf_lp32 = []
        full_seq = tc["prompt"] + ref_text[:-1]
        for idx, ch in enumerate(full_seq):
            if len(mem32) == meta["c"]["period"]:
                earlier = mem32[meta["c"]["period"] // 2 :]
                mem32 = []
                for note in earlier:
                    m32.step(note["word"], mem32, False)
            lp_step, _ = m32.step(m32.letters.get(ch, 1), mem32, False)
            if idx >= len(tc["prompt"]) - 1:
                tf_lp32.append(lp_step.astype(np.float64))
        tf_lp32 = np.stack(tf_lp32, axis=0)

        err64 = float(np.max(np.abs(lp64.astype(np.float64) - ref_lp)))
        err32_tf = float(np.max(np.abs(tf_lp32 - ref_lp)))
        max_err64_all = max(max_err64_all, err64)
        max_err32_all = max(max_err32_all, err32_tf)
        exact_text_64 += int(txt64 == ref_text)
        exact_text_32 += int(txt32 == ref_text)
        report["cases"].append({
            "prompt": tc["prompt"],
            "length": tc["length"],
            "seed": tc["seed"],
            "ref_text_preview": ref_text[:40],
            "text_match_fp64": txt64 == ref_text,
            "text_match_fp32": txt32 == ref_text,
            "max_abs_err_fp64": err64,
            "max_abs_err_fp32_teacher_forced": err32_tf,
        })

    check(max_err64_all < 1e-6, f"FP64 mismatch vs node: {max_err64_all}")
    check(max_err32_all < 1e-5, f"FP32 teacher-forced mismatch vs node: {max_err32_all}")
    check(exact_text_64 == len(node_res), "FP64 text mismatch vs node")
    report["max_abs_err_fp64_all"] = max_err64_all
    report["max_abs_err_fp32_tf_all"] = max_err32_all
    report["exact_text_matches_fp64"] = f"{exact_text_64}/{len(node_res)}"
    report["exact_text_matches_fp32"] = f"{exact_text_32}/{len(node_res)}"
    return report


def spectral_and_embedding_tomography(meta: dict, W: dict) -> dict:
    page = meta["page"]
    V = meta["c"]["vocab"]
    D = W["descriptors"].astype(np.float64)  # [128, 384]
    D_sem = D[:96, :]
    D_pho = D[96:, :]
    b0 = W["bias"][0].astype(np.float64)
    counts = np.round(np.exp(b0) / V * 57714).astype(int)

    # 1. Per-tensor spectral stats
    tensor_stats = {}
    for name, shape in meta["weights"]:
        A = W[name].astype(np.float64)
        s = np.linalg.svd(A, compute_uv=False)
        p = s / (s.sum() + 1e-30)
        p = p[p > 0]
        erank = float(np.exp(-np.sum(p * np.log(p))))
        e2 = s ** 2
        cum_e = np.cumsum(e2) / (np.sum(e2) + 1e-30)
        r90 = int(np.searchsorted(cum_e, 0.90) + 1)
        r99 = int(np.searchsorted(cum_e, 0.99) + 1)
        c_arr = A - A.mean()
        std = float(c_arr.std())
        kurt = float(np.mean((c_arr / std) ** 4) - 3.0) if std > 1e-12 else 0.0
        tensor_stats[name] = {
            "shape": shape,
            "numel": int(A.size),
            "frob": float(np.linalg.norm(A)),
            "std": std,
            "min": float(A.min()),
            "max": float(A.max()),
            "s1": float(s[0]),
            "s2": float(s[1]) if len(s) > 1 else 0.0,
            "s_min": float(s[-1]),
            "cond": float(s[0] / max(s[-1], 1e-30)),
            "erank": erank,
            "rank90": r90,
            "rank99": r99,
            "excess_kurtosis": kurt,
            "top1_energy_frac": float(e2[0] / (e2.sum() + 1e-30)),
        }

    # 2. Embedding variance decomposition: W_word vs W_meaning @ D (and semantic vs phonetic!)
    emb_decomp = {}
    for side in ("input", "output"):
        Ew = W[f"{side}.word"].astype(np.float64)  # [128, 384]
        Wm = W[f"{side}.meaning"].astype(np.float64)  # [128, 128]
        Em = Wm @ D  # [128, 384]
        Em_sem = Wm[:, :96] @ D_sem
        Em_pho = Wm[:, 96:] @ D_pho
        Et = Ew + Em

        ew2 = float(np.sum(Ew ** 2))
        em2 = float(np.sum(Em ** 2))
        et2 = float(np.sum(Et ** 2))
        cross = float(2.0 * np.sum(Ew * Em))
        cos_global = float(np.sum(Ew * Em) / (math.sqrt(ew2 * em2) + 1e-30))

        sem2 = float(np.sum(Em_sem ** 2))
        pho2 = float(np.sum(Em_pho ** 2))
        sp_cross = float(2.0 * np.sum(Em_sem * Em_pho))

        # Per-token norm & meaning share vs token frequency!
        n_w = np.sum(Ew ** 2, axis=0)
        n_m = np.sum(Em ** 2, axis=0)
        n_t = np.sum(Et ** 2, axis=0)
        m_share = n_m / (n_w + n_m + 1e-30)
        # Stratify by corpus count quartiles
        q_buckets = {}
        bins = [("rare(<=15)", counts <= 15), ("mid(16..60)", (counts > 15) & (counts <= 60)),
                ("freq(61..300)", (counts > 60) & (counts <= 300)), ("top(>300)", counts > 300)]
        for label, mask in bins:
            idx = np.where(mask)[0]
            q_buckets[label] = {
                "n_chars": int(len(idx)),
                "mean_word_e": float(np.mean(n_w[idx])),
                "mean_meaning_e": float(np.mean(n_m[idx])),
                "mean_meaning_share": float(np.mean(m_share[idx])),
                "mean_cos_wm": float(np.mean(np.sum(Ew[:, idx] * Em[:, idx], axis=0) /
                                             (np.sqrt(n_w[idx] * n_m[idx]) + 1e-30))),
                "sample_chars": "".join(page[i] for i in idx[:12]),
            }

        # Effective rank of total E vs Ew vs Em
        def er(M):
            sv = np.linalg.svd(M, compute_uv=False)
            pr = sv / sv.sum()
            return float(np.exp(-np.sum(pr * np.log(pr + 1e-30))))

        # How much of Et variance lies in the column space of Em (or top-k SVD)?
        emb_decomp[side] = {
            "frob2_word": ew2,
            "frob2_meaning": em2,
            "frob2_cross_2wm": cross,
            "frob2_total": et2,
            "meaning_over_sum_frac": em2 / (ew2 + em2),
            "word_over_sum_frac": ew2 / (ew2 + em2),
            "global_cos_word_meaning": cos_global,
            "meaning_sem_frob2": sem2,
            "meaning_pho_frob2": pho2,
            "meaning_sem_pho_cross": sp_cross,
            "sem_over_meaning_sum_frac": sem2 / (sem2 + pho2),
            "pho_over_meaning_sum_frac": pho2 / (sem2 + pho2),
            "W_meaning_sem_cols_frob2": float(np.sum(Wm[:, :96] ** 2)),
            "W_meaning_pho_cols_frob2": float(np.sum(Wm[:, 96:] ** 2)),
            "W_meaning_sem_per_col_e": float(np.sum(Wm[:, :96] ** 2) / 96.0),
            "W_meaning_pho_per_col_e": float(np.sum(Wm[:, 96:] ** 2) / 32.0),
            "erank_word": er(Ew),
            "erank_meaning": er(Em),
            "erank_total": er(Et),
            "freq_strata": q_buckets,
        }

    # Check alignment between E_in and E_out (untied!)
    Ein = W["input.word"].astype(np.float64) + W["input.meaning"].astype(np.float64) @ D
    Eout = W["output.word"].astype(np.float64) + W["output.meaning"].astype(np.float64) @ D
    cos_io_per_char = np.sum(Ein * Eout, axis=0) / (
        np.linalg.norm(Ein, axis=0) * np.linalg.norm(Eout, axis=0) + 1e-30
    )
    emb_decomp["input_output_alignment"] = {
        "mean_char_cos": float(np.mean(cos_io_per_char)),
        "median_char_cos": float(np.median(cos_io_per_char)),
        "max_char_cos": float(np.max(cos_io_per_char)),
        "min_char_cos": float(np.min(cos_io_per_char)),
        "global_frob_cos": float(np.sum(Ein * Eout) / (np.linalg.norm(Ein) * np.linalg.norm(Eout))),
    }

    # 3. Weight-space half-shift tomography for all 5 affinity modules!
    aff_names = [
        ("layers.0.heads.0", 0),
        ("layers.0.heads.1", 1),
        ("layers.1.heads.0", 0),
        ("layers.1.heads.1", 1),
        ("pointer", 2),
    ]
    half_weight_tomo = {}
    for name, pidx in aff_names:
        Q = W[name + ".q"].astype(np.float64)  # [128, 128]
        K = W[name + ".k"].astype(np.float64)  # [128, 128]
        Qp, Qc = Q[:64, :], Q[64:, :]
        Kp, Kc = K[:64, :], K[64:, :]
        # Bilinear score operator: x_now^T (Q^T K) x_then -> split into prev ([:64]) and curr ([64:])!
        M_prev = Qp.T @ Kp  # [128, 128]: scores x_now^T M_prev x_{then-1}
        M_curr = Qc.T @ Kc  # [128, 128]: scores x_now^T M_curr x_then
        mp2 = float(np.sum(M_prev ** 2))
        mc2 = float(np.sum(M_curr ** 2))
        # Also check identity-matching trace tr(M_prev) and tr(M_curr) (self-match = same token!)
        tr_prev = float(np.trace(M_prev))
        tr_curr = float(np.trace(M_curr))
        # Embedding-space match test: E_in^T M_prev E_in diagonal vs off-diagonal!
        Ein_norm = Ein / (np.linalg.norm(Ein, axis=0, keepdims=True) + 1e-30) * math.sqrt(128.0)
        G_prev = (Ein_norm.T @ M_prev @ Ein_norm) / math.sqrt(128.0)
        G_curr = (Ein_norm.T @ M_curr @ Ein_norm) / math.sqrt(128.0)
        diag_prev = float(np.mean(np.diag(G_prev)))
        off_prev = float((np.sum(G_prev) - np.trace(G_prev)) / (V * (V - 1)))
        diag_curr = float(np.mean(np.diag(G_curr)))
        off_curr = float((np.sum(G_curr) - np.trace(G_curr)) / (V * (V - 1)))
        # Top-1 self-match accuracy in embedding space for M_prev (direct induction test!)
        self_top1_prev = float(np.mean(np.argmax(G_prev, axis=1) == np.arange(V)))
        self_top1_curr = float(np.mean(np.argmax(G_curr, axis=1) == np.arange(V)))

        half_weight_tomo[name] = {
            "pos_bias_idx": pidx,
            "Q_prev_frob2": float(np.sum(Qp ** 2)),
            "Q_curr_frob2": float(np.sum(Qc ** 2)),
            "K_prev_frob2": float(np.sum(Kp ** 2)),
            "K_curr_frob2": float(np.sum(Kc ** 2)),
            "M_prev_frob2": mp2,
            "M_curr_frob2": mc2,
            "prev_energy_frac_bilinear": mp2 / (mp2 + mc2),
            "prev_over_curr_ratio": mp2 / (mc2 + 1e-30),
            "trace_M_prev": tr_prev,
            "trace_M_curr": tr_curr,
            "emb_diag_minus_off_prev": diag_prev - off_prev,
            "emb_diag_minus_off_curr": diag_curr - off_curr,
            "emb_self_top1_prev": self_top1_prev,
            "emb_self_top1_curr": self_top1_curr,
            "M_prev_s1": float(np.linalg.svd(M_prev, compute_uv=False)[0]),
            "M_curr_s1": float(np.linalg.svd(M_curr, compute_uv=False)[0]),
        }

    return {
        "tensor_stats": tensor_stats,
        "embedding_decomposition": emb_decomp,
        "half_shift_weight_tomography": half_weight_tomo,
        "corpus_unigram_exact_N": 57714,
        "tilde_count": int(counts[0]),
        "unk_count": int(counts[1]),
    }


def generation_and_binary_raster_tomography(meta: dict, W: dict) -> dict:
    m64 = DaughterModel(meta, W, dtype=np.float64)
    page = meta["page"]
    prompts = ["~今夜的月", "~我愛你", "~春風又來", "~你還記得嗎？", "~花兒"]
    seeds = [101, 202]
    all_traces = []
    poems = []

    for pr in prompts:
        for sd in seeds:
            txt, ids, _, traces = m64.write_and_sample(pr, 80, 0.85, sd, record=True)
            poems.append({"prompt": pr, "seed": sd, "text": txt})
            all_traces.extend(traces)

    # 1. Activation-space head & pointer half-shift telemetry
    aff_names = ["layers.0.heads.0", "layers.0.heads.1", "layers.1.heads.0", "layers.1.heads.1", "pointer"]
    act_head_stats = {}
    for name in aff_names:
        sp_e, sc_e, spos_e = [], [], []
        sp_var, sc_var = [], []
        attn_lags, attn_ent = [], []
        ind_prev_deltas, ind_curr_deltas = [], []
        self_prev_deltas, self_curr_deltas = [], []
        for tr in all_traces:
            a = tr["aff"][name]
            sp = a["s_prev"]
            sc = a["s_curr"]
            spos = a["s_pos"]
            if len(sp) < 4:
                continue
            # Exclude position 0 for s_prev variance (since k_prev[0] == 0)
            sp_e.append(float(np.mean(sp[1:] ** 2)))
            sc_e.append(float(np.mean(sc[1:] ** 2)))
            spos_e.append(float(np.mean(spos[1:] ** 2)))
            sp_var.append(float(np.var(sp[1:])))
            sc_var.append(float(np.var(sc[1:])))

            if name != "pointer":
                w = tr["attn_w"][name]
                now = tr["pos"]
                lags = np.arange(now, -1, -1, dtype=np.float64)
                attn_lags.append(float(np.sum(w * lags)))
                attn_ent.append(float(-np.sum(w * np.log(w + 1e-30))))
            else:
                p_ptr = tr["probs_ptr_part"]
                tot = float(np.sum(p_ptr))
                if tot > 1e-12:
                    w = p_ptr / tot
                    now = tr["pos"]
                    lags = np.arange(now, -1, -1, dtype=np.float64)
                    attn_lags.append(float(np.sum(w * lags)))
                    attn_ent.append(float(-np.sum(w * np.log(w + 1e-30))))

            # Induction test: positions then >= 1 where history[then-1] == history[now]
            hist = tr["history_words"]
            cur_w = hist[-1]
            ind_idx = [j for j in range(1, len(hist)) if hist[j - 1] == cur_w]
            non_ind = [j for j in range(1, len(hist)) if hist[j - 1] != cur_w]
            if ind_idx and non_ind:
                ind_prev_deltas.append(float(np.mean(sp[ind_idx]) - np.mean(sp[non_ind])))
                ind_curr_deltas.append(float(np.mean(sc[ind_idx]) - np.mean(sc[non_ind])))
            # Self-match test: positions then < now where history[then] == history[now]
            self_idx = [j for j in range(0, len(hist) - 1) if hist[j] == cur_w]
            non_self = [j for j in range(0, len(hist) - 1) if hist[j] != cur_w]
            if self_idx and non_self:
                self_prev_deltas.append(float(np.mean(sp[self_idx]) - np.mean(sp[non_self])))
                self_curr_deltas.append(float(np.mean(sc[self_idx]) - np.mean(sc[non_self])))

        mp = float(np.mean(sp_e))
        mc = float(np.mean(sc_e))
        vp = float(np.mean(sp_var))
        vc = float(np.mean(sc_var))
        act_head_stats[name] = {
            "rms_s_prev": math.sqrt(mp),
            "rms_s_curr": math.sqrt(mc),
            "rms_s_pos": math.sqrt(float(np.mean(spos_e))),
            "prev_energy_frac_act": mp / (mp + mc + 1e-30),
            "prev_var_frac_act": vp / (vp + vc + 1e-30),
            "mean_attn_lag": float(np.mean(attn_lags)),
            "mean_attn_entropy_nats": float(np.mean(attn_ent)),
            "induction_s_prev_lift": float(np.mean(ind_prev_deltas)) if ind_prev_deltas else 0.0,
            "induction_s_curr_lift": float(np.mean(ind_curr_deltas)) if ind_curr_deltas else 0.0,
            "n_induction_steps": len(ind_prev_deltas),
            "selfmatch_s_prev_lift": float(np.mean(self_prev_deltas)) if self_prev_deltas else 0.0,
            "selfmatch_s_curr_lift": float(np.mean(self_curr_deltas)) if self_curr_deltas else 0.0,
        }

    # 2. Copy-pointer vs Vocab probability split
    ptr_masses = np.array([tr["ptr_mass"] for tr in all_traces], dtype=np.float64)
    argmax_flips = 0
    sampled_ptr_dom = 0
    sampled_in_hist = 0
    sampled_ptr_share_list = []
    ptr_win_tokens = Counter()
    vocab_win_tokens = Counter()
    ptr_lag_hist = Counter()
    punct_set = set(" ，。？！~\n")
    pronoun_set = set("我你妳他她吾汝君誰人")
    cat_ptr_win = Counter()
    cat_total = Counter()

    for tr in all_traces:
        am_joint = int(np.argmax(tr["probs_joint"]))
        am_voc = int(np.argmax(tr["probs_vocab_only"]))
        if am_joint != am_voc:
            argmax_flips += 1
        sid = tr["sampled_id"]
        ch = tr["sampled_char"]
        p_v = float(tr["probs_vocab_part"][sid])
        p_p = float(tr["ptr_per_word"][sid])
        share = p_p / (p_v + p_p + 1e-30)
        sampled_ptr_share_list.append(share)
        if sid in tr["history_words"]:
            sampled_in_hist += 1
        cat = "punct" if ch in punct_set else ("pronoun" if ch in pronoun_set else "content_han")
        cat_total[cat] += 1
        if p_p > p_v:
            sampled_ptr_dom += 1
            ptr_win_tokens[ch] += 1
            cat_ptr_win[cat] += 1
        else:
            vocab_win_tokens[ch] += 1
        # Peak pointer lag
        p_arr = tr["probs_ptr_part"]
        best_pos = int(np.argmax(p_arr))
        lag = tr["pos"] - best_pos
        ptr_lag_hist[lag] += 1

    n_steps = len(all_traces)
    pointer_split = {
        "n_steps": n_steps,
        "mean_ptr_mass": float(np.mean(ptr_masses)),
        "median_ptr_mass": float(np.median(ptr_masses)),
        "p90_ptr_mass": float(np.percentile(ptr_masses, 90)),
        "max_ptr_mass": float(np.max(ptr_masses)),
        "frac_ptr_mass_gt_0_5": float(np.mean(ptr_masses > 0.5)),
        "frac_ptr_mass_gt_0_25": float(np.mean(ptr_masses > 0.25)),
        "argmax_flip_count": argmax_flips,
        "argmax_flip_rate": argmax_flips / n_steps,
        "sampled_in_history_rate": sampled_in_hist / n_steps,
        "sampled_ptr_dominant_count": sampled_ptr_dom,
        "sampled_ptr_dominant_rate": sampled_ptr_dom / n_steps,
        "mean_sampled_ptr_share": float(np.mean(sampled_ptr_share_list)),
        "category_ptr_dom_rates": {k: cat_ptr_win[k] / max(cat_total[k], 1) for k in sorted(cat_total)},
        "category_counts": dict(cat_total),
        "top15_ptr_win_chars": ptr_win_tokens.most_common(15),
        "top15_vocab_win_chars": vocab_win_tokens.most_common(15),
        "top10_peak_ptr_lags": ptr_lag_hist.most_common(10),
    }

    # 3. LPI-335b Binary 0/1 Activation Raster on ReLU MLP neurons (L0: 128 + L1: 128 = 256 channels!)
    M_L0 = np.stack([tr["mlp_bin"]["L0"] for tr in all_traces], axis=0)  # [800, 128]
    M_L1 = np.stack([tr["mlp_bin"]["L1"] for tr in all_traces], axis=0)  # [800, 128]
    M_all = np.concatenate([M_L0, M_L1], axis=1)  # [800, 256]

    def tbr8_analysis(M: np.ndarray, label: str, rng_seed: int = 33501) -> dict:
        T, C = M.shape
        T8 = T // 8
        M_trim = M[: T8 * 8, :]
        # Pack 8 time steps into uint8 per channel
        blocks = M_trim.reshape(T8, 8, C)
        bytes_grid = np.zeros((T8, C), dtype=np.uint8)
        for b in range(8):
            bytes_grid |= (blocks[:, b, :] << b)
        events = int(M_trim.sum())
        density = events / (T8 * 8 * C)
        empty_cells = int(np.sum(bytes_grid == 0))
        q = empty_cells / (T8 * C)
        active_rows = int(np.sum(np.any(bytes_grid != 0, axis=1)))
        a = active_rows / T8
        q_thresh = (a + 1.0 / C) / 8.0
        tbr8_bits = T8 + active_rows * C + (T8 * C - empty_cells) * 8
        raw_bits = T8 * 8 * C
        # Row-preserving null (Astra's tightened null: shuffle bits within each 8-tick window independently!)
        rng = np.random.default_rng(rng_seed)
        null_bits = []
        for _ in range(30):
            # Preserve exact event count per time step t across channels? Or per channel across time?
            # Astra's row-preserving null keeps row event count fixed within each 8-tick window row!
            M_shuf = M_trim.copy()
            for r in range(T8):
                flat = M_shuf[r * 8 : (r + 1) * 8, :].ravel()
                rng.shuffle(flat)
                M_shuf[r * 8 : (r + 1) * 8, :] = flat.reshape(8, C)
            bl = M_shuf.reshape(T8, 8, C)
            bg = np.zeros((T8, C), dtype=np.uint8)
            for b in range(8):
                bg |= (bl[:, b, :] << b)
            ec = int(np.sum(bg == 0))
            ar = int(np.sum(np.any(bg != 0, axis=1)))
            null_bits.append(T8 + ar * C + (T8 * C - ec) * 8)

        # Neuron firing rates & specialization
        rates = M_trim.mean(axis=0)
        dead = int(np.sum(rates == 0.0))
        sparse_lt5 = int(np.sum(rates < 0.05))
        always_on = int(np.sum(rates == 1.0))
        dense_gt95 = int(np.sum(rates > 0.95))

        # XOR flip-rate at structural boundaries (~ / 。 / \n / ？ / ！) vs mid-line!
        flips = np.mean(M_trim[1:] != M_trim[:-1], axis=1)  # [T-1]
        is_bound = np.array([page[all_traces[t]["word"]] in set("~。\n？！") for t in range(1, T8 * 8)], dtype=bool)
        # Also correlate individual neurons with (a) punctuation input, (b) high pointer mass (>0.3)
        in_punct = np.array([page[all_traces[t]["word"]] in punct_set for t in range(T8 * 8)], dtype=np.float64)
        hi_ptr = (ptr_masses[: T8 * 8] > 0.3).astype(np.float64)

        def max_abs_corr(vec):
            vc = vec - vec.mean()
            vn = np.linalg.norm(vc)
            if vn < 1e-12:
                return 0.0, -1
            Mc = M_trim.astype(np.float64) - rates[None, :]
            mn = np.linalg.norm(Mc, axis=0)
            valid = mn > 1e-12
            corrs = np.zeros(C)
            corrs[valid] = (vc @ Mc[:, valid]) / (vn * mn[valid])
            best = int(np.argmax(np.abs(corrs)))
            return float(corrs[best]), best

        punct_r, punct_j = max_abs_corr(in_punct)
        ptr_r, ptr_j = max_abs_corr(hi_ptr)

        return {
            "label": label,
            "shape_TxC": [T8 * 8, C],
            "events": events,
            "firing_density": density,
            "empty_byte_frac_q": q,
            "active_row_frac_a": a,
            "astra_crossover_q_star": q_thresh,
            "beats_raw_dense": tbr8_bits < raw_bits,
            "tbr8_bits": tbr8_bits,
            "raw_bits": raw_bits,
            "bits_per_event": tbr8_bits / max(events, 1),
            "compression_vs_raw": raw_bits / tbr8_bits,
            "row_preserving_null_mean_bits": float(np.mean(null_bits)),
            "row_preserving_null_min_bits": int(np.min(null_bits)),
            "clustering_dividend_vs_row_null_pct": 100.0 * (1.0 - tbr8_bits / float(np.mean(null_bits))),
            "dead_neurons": dead,
            "sparse_lt5pct_neurons": sparse_lt5,
            "always_on_neurons": always_on,
            "dense_gt95pct_neurons": dense_gt95,
            "mean_xor_flip_all": float(np.mean(flips)),
            "mean_xor_flip_boundary": float(np.mean(flips[is_bound])) if np.any(is_bound) else 0.0,
            "mean_xor_flip_midline": float(np.mean(flips[~is_bound])) if np.any(~is_bound) else 0.0,
            "top_punct_neuron_corr": {"neuron": punct_j, "r": punct_r},
            "top_highptr_neuron_corr": {"neuron": ptr_j, "r": ptr_r},
        }

    raster = {
        "L0_mlp": tbr8_analysis(M_L0, "L0_mlp", 33501),
        "L1_mlp": tbr8_analysis(M_L1, "L1_mlp", 33502),
        "L0_L1_joint": tbr8_analysis(M_all, "L0_L1_joint", 33503),
    }

    return {
        "sample_poems": poems,
        "activation_head_tomography": act_head_stats,
        "pointer_vs_vocab_split": pointer_split,
        "lpi335b_binary_raster": raster,
    }


def main():
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_text()))),
          "R4 violation: bare assert")
    meta, raw_bytes, W = load_daughter()
    node_ver = verify_against_node(meta, raw_bytes, W)
    spec = spectral_and_embedding_tomography(meta, W)
    gen = generation_and_binary_raster_tomography(meta, W)

    out_obj = {
        "raw_weights_sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "node_verification": node_ver,
        "spectral_and_embedding": spec,
        "generation_and_raster": gen,
    }
    (OUT / "daughter_tomography_stats.json").write_text(
        json.dumps(out_obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )

    # Concise stdout summary
    print("=== NODE VERIFICATION ===")
    print(f"FP64 text match: {node_ver['exact_text_matches_fp64']}, max_abs_err={node_ver['max_abs_err_fp64_all']:.3e}")
    print(f"FP32 text match: {node_ver['exact_text_matches_fp32']}, tf_max_abs_err={node_ver['max_abs_err_fp32_tf_all']:.3e}")

    print("\n=== EMBEDDING VARIANCE DECOMPOSITION ===")
    for side in ("input", "output"):
        d = spec["embedding_decomposition"][side]
        print(f"  {side}: E_word={d['frob2_word']:.2f} ({100*d['word_over_sum_frac']:.1f}%), "
              f"E_meaning={d['frob2_meaning']:.2f} ({100*d['meaning_over_sum_frac']:.1f}%), "
              f"cos={d['global_cos_word_meaning']:.4f}, erank(W/M/Tot)={d['erank_word']:.1f}/{d['erank_meaning']:.1f}/{d['erank_total']:.1f}")
        print(f"    meaning split: sem={d['meaning_sem_frob2']:.2f} ({100*d['sem_over_meaning_sum_frac']:.1f}%), "
              f"pho={d['meaning_pho_frob2']:.2f} ({100*d['pho_over_meaning_sum_frac']:.1f}%), "
              f"Wm per-col E sem/pho={d['W_meaning_sem_per_col_e']:.4f}/{d['W_meaning_pho_per_col_e']:.4f}")
        for k, v in d["freq_strata"].items():
            print(f"    {k:<14}: n={v['n_chars']:3d} word_e={v['mean_word_e']:.4f} mean_e={v['mean_meaning_e']:.4f} "
                  f"meaning_share={100*v['mean_meaning_share']:.1f}% cos={v['mean_cos_wm']:.3f}")
    io = spec["embedding_decomposition"]["input_output_alignment"]
    print(f"  input<->output char cos: mean={io['mean_char_cos']:.4f}, med={io['median_char_cos']:.4f}, global={io['global_frob_cos']:.4f}")

    print("\n=== HALF-SHIFT HEAD & POINTER TOMOGRAPHY (WEIGHT + ACTIVATION) ===")
    print(f"{'MODULE':<18} {'W_prev%':>8} {'A_prevE%':>9} {'A_prevV%':>9} {'RMS_p/c/pos':>18} {'Lag':>6} {'Ent':>6} {'Ind_p':>7} {'Ind_c':>7} {'Self_p':>7} {'Self_c':>7} {'EmbTop1_p/c':>12}")
    for name in ["layers.0.heads.0", "layers.0.heads.1", "layers.1.heads.0", "layers.1.heads.1", "pointer"]:
        wt = spec["half_shift_weight_tomography"][name]
        at = gen["activation_head_tomography"][name]
        rms_s = f"{at['rms_s_prev']:.2f}/{at['rms_s_curr']:.2f}/{at['rms_s_pos']:.2f}"
        top1_s = f"{100*wt['emb_self_top1_prev']:.0f}%/{100*wt['emb_self_top1_curr']:.0f}%"
        print(f"{name:<18} {100*wt['prev_energy_frac_bilinear']:>7.1f}% {100*at['prev_energy_frac_act']:>8.1f}% "
              f"{100*at['prev_var_frac_act']:>8.1f}% {rms_s:>18} {at['mean_attn_lag']:>6.2f} {at['mean_attn_entropy_nats']:>6.2f} "
              f"{at['induction_s_prev_lift']:>+7.3f} {at['induction_s_curr_lift']:>+7.3f} "
              f"{at['selfmatch_s_prev_lift']:>+7.3f} {at['selfmatch_s_curr_lift']:>+7.3f} {top1_s:>12}")

    print("\n=== COPY-POINTER VS VOCAB SPLIT (800 GEN STEPS) ===")
    ps = gen["pointer_vs_vocab_split"]
    print(f"  ptr_mass: mean={ps['mean_ptr_mass']:.4f}, med={ps['median_ptr_mass']:.4f}, p90={ps['p90_ptr_mass']:.4f}, max={ps['max_ptr_mass']:.4f}")
    print(f"  ptr_mass>0.5: {100*ps['frac_ptr_mass_gt_0_5']:.2f}%, >0.25: {100*ps['frac_ptr_mass_gt_0_25']:.2f}%")
    print(f"  argmax_flips: {ps['argmax_flip_count']}/{ps['n_steps']} ({100*ps['argmax_flip_rate']:.2f}%)")
    print(f"  sampled ptr-dominant: {ps['sampled_ptr_dominant_count']}/{ps['n_steps']} ({100*ps['sampled_ptr_dominant_rate']:.2f}%), in_hist={100*ps['sampled_in_history_rate']:.2f}%, mean_share={100*ps['mean_sampled_ptr_share']:.2f}%")
    print(f"  by category ptr-dom rate: {ps['category_ptr_dom_rates']} (counts={ps['category_counts']})")
    print(f"  top10 ptr-win chars: {ps['top15_ptr_win_chars'][:10]}")
    print(f"  top10 peak ptr lags: {ps['top10_peak_ptr_lags']}")

    print("\n=== LPI-335b BINARY 0/1 ACTIVATION RASTER (ReLU MLP) ===")
    for k, r in gen["lpi335b_binary_raster"].items():
        print(f"  {k:<12}: dens={100*r['firing_density']:.2f}%, q={100*r['empty_byte_frac_q']:.2f}% (q*={100*r['astra_crossover_q_star']:.2f}%), "
              f"TBR8={r['tbr8_bits']} vs raw={r['raw_bits']} ({r['compression_vs_raw']:.3f}x), "
              f"row_null={r['row_preserving_null_mean_bits']:.1f} (div={r['clustering_dividend_vs_row_null_pct']:+.2f}%), "
              f"dead={r['dead_neurons']}, <5%={r['sparse_lt5pct_neurons']}, >95%={r['dense_gt95pct_neurons']}")
        print(f"    XOR flip all/bound/mid={100*r['mean_xor_flip_all']:.2f}%/{100*r['mean_xor_flip_boundary']:.2f}%/{100*r['mean_xor_flip_midline']:.2f}%, "
              f"top_punct={r['top_punct_neuron_corr']}, top_ptr={r['top_highptr_neuron_corr']}")

    print("\n=== SAMPLE GENERATED POEMS (FIRST 3) ===")
    for p in gen["sample_poems"][:3]:
        print(f"  [{p['prompt']} seed={p['seed']}]: {p['text']!r}")


if __name__ == "__main__":
    main()
