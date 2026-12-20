#!/usr/bin/env python3
"""LPI-207 Wave-2 Core Strike W2-C — Universal Two-Gate Cathedral Tomography.

Cross-architecture test of the Track-3 "Two-Gate Cathedral" finding (LPI-206 T3:
near-isometric angular mid-stack rotation bundle + radial entry/exit singular
gates on Qwen2.5) on FOUR cached CPU-runnable models from THREE distinct
lineages/optimizers:

  qwen05   Qwen2.5-0.5B              (Alibaba; GQA+SwiGLU+RoPE; AdamW; 24L d=896)
  qwen15   Qwen2.5-1.5B              (same family, 2.7x scale; 28L d=1536)
  smollm2  SmolLM2-360M              (HuggingFaceTB; Llama-style GQA; 32L d=960)
  hone     Hone-0-v2-600Cell-Muon-125M (custom LOOPED 6-core x k_steps=2,
                                         600-cell+8 S^3 2.00bpw quantized weights,
                                         product-key memory, Muon optimizer;
                                         16 captured states d=1024)

Experiments (all operators exact, FP64, matched permutation nulls, zero bare
`assert` — every gate routes through check() -> RuntimeError, surviving -O):

  E1  Cross-architecture universality of the Two-Gate Cathedral:
      per-transition bi-Lipschitz kappa (Yang-Poggio) + mismatched-pairing
      null; radial-vs-angular residual update fraction on S^{d-1}
      (HasFullNorm); dyadic singular-value filtration entropy H with
      column-shuffle / matched-Frobenius-Gaussian nulls + left-orthogonal
      invariance exactness proof. Two lenses per model: token-level cloud
      (n=320 states) and prompt mean-pooled cloud (n=64). Statistical tests:
      hypergeometric gate-concentration of kappa>10 transitions in
      entry/exit depth zones; Spearman(kappa, radial) and Spearman(kappa, -H)
      co-localization vs 500-draw label-permutation nulls; cross-model
      profile correlation at matched relative depth vs permutation nulls;
      Hone loop-reuse test (pass-1 vs pass-2 shared-block profiles).
  E2  Cross-family NeDO SO(k) chirality vs Gram-CKA / PRH:
      independently trained models aligned on the SAME prompt corpus
      (mean-pooled states, n=64) at 16 matched relative depths, in per-model
      top-k PCA subspaces (k = 8, 16, 32), unit-Frobenius normalized (raw
      cross-model activation scales differ up to ~100x and confound raw
      residuals; det(Q) is scale-invariant): O(k) Procrustes residual,
      SO(k) Kabsch residual, det(Q_opt) in {+1,-1} with sv_min/sv_max
      identifiability ratio, sign(det M), linear CKA (full Gram,
      cross-dimension exact) + CKA_k, subspace canonical correlations with
      row-permutation nulls (full-space CCA at n=64 << d is degenerate);
      nulls: row-permutation (sign/flip-count/residual distributions),
      random-O(k) CKA blindspot, injected-reflection detection.
      Tests: do cross-family alignments land in opposite chiral components
      (det=-1 with res_SO > res_O) invisibly to CKA? Does the chiral sign
      flip across depth or lock in coherently?
  E3  Fixed muat quotient-section rerun (n=320 token states >= 256, strict
      prompt-disjoint train/test folds) + layer-by-layer curvature:
      (E_obs, E_rep, E_sel(r)) with r in {4,8,16,32}, ridge alpha ladder
      {1e-2, 1e-1}, scrambled-target / scrambled-row nulls, exact effective
      behavioral rank; 4-point Gromov delta-hyperbolicity and Ptolemy
      (CAT(0)) excess under Euclidean (raw) and spherical S^{d-1} geodesic
      metrics on 256 sampled 4-tuples, with sign-flip and shuffled-distance
      matched nulls; curvature-phase vs kappa-gate co-localization test.
  E4  Exact feedback to architecture & quantization, computed from E1-E3
      measurements: per-transition precision tiers from kappa, adapter
      leverage ranking, loop-stability depth for the looped Hone core,
      universal-vs-family-specific rule separation.

R4 constraints: deterministic (crc32-keyed RNG streams, fixed seed 207), no
network (HF_HUB_OFFLINE=1, local paths only), CPU-only FP32 forward
(CUDA_VISIBLE_DEVICES=""), runs cleanly under python3 -I -B / -I -O -B /
-I -B -W error. All timing fields use the suffix "_seconds" (stripped for
R4 metric-identity comparison) plus meta.debug_flag.
"""

import os
import sys

# --- offline / determinism environment (set before any hub import) -----------
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["TRANSFORMERS_OFFLINE"] = "1"
os.environ["HF_DATASETS_OFFLINE"] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["TOKENIZERS_PARALLELISM"] = "false"

import glob
import json
import math
import time
import warnings

import numpy as np
import torch

SEED = 207
HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS_PATH = os.path.join(HERE, "w2c_results.json")
SNAP_ROOT = os.path.expanduser("~/.cache/huggingface/hub")
HONE_PATH = os.path.expanduser("~/hf-releases/Hone-0-v2-600Cell-Muon-125M")

N_PROMPTS = 64
TOK_POSITIONS = 5          # sampled token positions per prompt -> n_states=320
K_LIST = [8, 16, 32]       # E2 PCA subspace dimensions
RANK_LIST = [4, 8, 16, 32]  # E3 behavioral rank ladder
ALPHA_LIST = [1e-2, 1e-1]  # E3 ridge alpha ladder (relative)
N_PERM_NULL = 500          # label-permutation null draws
N_KAPPA_NULL = 8           # mismatched-pairing null repeats
N_CURV_TUPLES = 256        # sampled 4-tuples for curvature battery
N_CURV_SHUFFLE_NULL = 200  # shuffled-distance null draws
N_CANON_NULL = 50            # E2 subspace-CCA row-permutation null draws
N_E2_PERM = 8                # E2 row-permutation null repeats per grid point
GRID_DEPTHS = 16           # E2 matched relative-depth grid points
PCA_CACHE_K = 32           # cached top-k PCA basis width for E2
BATCH_SIZE = 8


def check(cond, msg):
    """R4: no bare asserts anywhere; every failure raises with a message."""
    if not cond:
        raise RuntimeError("CHECK FAILED: " + str(msg))


def rng_for(tag):
    """Deterministic independent RNG stream per diagnostic tag (crc32-keyed;
    builtin hash() is salted per process and would break -I determinism)."""
    import zlib
    key = zlib.crc32(repr((SEED, tag)).encode("utf-8")) % (2**32)
    return np.random.default_rng(key)


# ---------------------------------------------------------------------------
# Prompt battery: 4 families x 16 prompts, 32 yes / 32 no, all ending
# "Answer yes or no:" so the behavioral margin uses identical answer tokens.
# ---------------------------------------------------------------------------
def build_battery():
    bat = []

    def add(family, text, target):
        bat.append({"family": family, "text": text, "target": int(target)})

    parity_odd = [(13, 24), (7, 8), (100, 23), (31, 14),
                  (3, 4), (17, 22), (8, 15), (5, 30)]
    parity_even = [(10, 20), (44, 12), (9, 9), (50, 50),
                   (6, 6), (21, 21), (11, 11), (40, 40)]
    for a, b in parity_odd:
        add("parity", f"Compute {a} + {b}. Is the result odd? Answer yes or no:", 1)
    for a, b in parity_even:
        add("parity", f"Compute {a} + {b}. Is the result odd? Answer yes or no:", -1)

    neg_pos = ["The sky is not blue.", "Dogs are not loyal animals.",
               "The meeting does not start at noon.",
               "She does not own a red car.", "The train is not late.",
               "He did not finish the race.", "The shop is not open.",
               "They are not coming tomorrow."]
    neg_neg = ["The sky is blue.", "Dogs are loyal animals.",
               "The meeting starts at noon.", "She owns a red car.",
               "The train is late.", "He finished the race.",
               "The shop is open.", "They are coming tomorrow."]
    for s in neg_pos:
        add("negation", f"Sentence: '{s}' Does the sentence contain the word "
                        f"'not'? Answer yes or no:", 1)
    for s in neg_neg:
        add("negation", f"Sentence: '{s}' Does the sentence contain the word "
                        f"'not'? Answer yes or no:", -1)

    syn_subj = [("The cat chased the mouse.", "cat"), ("The chef cooked the meal.", "chef"),
                ("The dog bit the man.", "dog"), ("Sara read the book.", "Sara"),
                ("The bird ate the seed.", "bird"), ("The teacher praised the student.", "teacher"),
                ("The wave hit the boat.", "wave"), ("The child drew the house.", "child")]
    syn_obj = [("The cat chased the mouse.", "mouse"), ("The chef cooked the meal.", "meal"),
               ("The dog bit the man.", "man"), ("Sara read the book.", "book"),
               ("The bird ate the seed.", "seed"), ("The teacher praised the student.", "student"),
               ("The wave hit the boat.", "boat"), ("The child drew the house.", "house")]
    for s, w in syn_subj:
        add("syntactic", f"In the sentence '{s}' is the word '{w}' the subject of "
                         f"the sentence? Answer yes or no:", 1)
    for s, w in syn_obj:
        add("syntactic", f"In the sentence '{s}' is the word '{w}' the subject of "
                         f"the sentence? Answer yes or no:", -1)

    fac_pos = [("Paris", "France"), ("Tokyo", "Japan"), ("Berlin", "Germany"),
               ("Madrid", "Spain"), ("Rome", "Italy"), ("Cairo", "Egypt"),
               ("Lima", "Peru"), ("Oslo", "Norway")]
    fac_neg = [("Lyon", "France"), ("Osaka", "Japan"), ("Munich", "Germany"),
               ("Barcelona", "Spain"), ("Milan", "Italy"), ("Alexandria", "Egypt"),
               ("Cusco", "Peru"), ("Bergen", "Norway")]
    for c, k in fac_pos:
        add("factual", f"Is {c} the capital of {k}? Answer yes or no:", 1)
    for c, k in fac_neg:
        add("factual", f"Is {c} the capital of {k}? Answer yes or no:", -1)

    n_pos = sum(1 for e in bat if e["target"] == 1)
    check(len(bat) == N_PROMPTS, f"battery size {len(bat)} != {N_PROMPTS}")
    check(n_pos == N_PROMPTS // 2, f"battery balance {n_pos} != {N_PROMPTS//2}")
    return bat


# ---------------------------------------------------------------------------
# Model loading + hidden-state extraction (CPU, FP32 forward, offline)
# ---------------------------------------------------------------------------
def snapshot_path(repo_id):
    pat = os.path.join(SNAP_ROOT, "models--" + repo_id.replace("/", "--"),
                       "snapshots", "*/")
    hits = sorted(glob.glob(pat))
    check(len(hits) >= 1, f"no cached snapshot for {repo_id}")
    return hits[-1]


def load_hf(path, trust_remote):
    from transformers import AutoModelForCausalLM, AutoTokenizer
    from transformers.utils import logging as tf_logging
    tf_logging.disable_progress_bar()
    tf_logging.set_verbosity_error()
    tok = AutoTokenizer.from_pretrained(path, local_files_only=True,
                                        trust_remote_code=trust_remote)
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token
    tok.padding_side = "right"
    mdl = AutoModelForCausalLM.from_pretrained(
        path, local_files_only=True, trust_remote_code=trust_remote,
        dtype=torch.float32, attn_implementation="eager")
    mdl.eval()
    return tok, mdl


def sample_positions(t):
    """Deterministic diverse token positions within a real (unpadded) sequence."""
    cand = {1, t // 4, t // 2, (3 * t) // 4, t - 1}
    pos = sorted(p for p in cand if 0 <= p < t)
    check(len(pos) >= 3, f"too few sample positions for length {t}")
    return pos


def margin_token_ids(tok):
    """First token of ' yes' / ' no' (uniform rule; equals the classic margin
    when both are single tokens)."""
    yes_ids = tok.encode(" yes", add_special_tokens=False)
    no_ids = tok.encode(" no", add_special_tokens=False)
    check(len(yes_ids) >= 1 and len(no_ids) >= 1, "empty answer tokenization")
    return yes_ids[0], no_ids[0], len(yes_ids), len(no_ids)


def extract_hf(tok, mdl, texts):
    """HF models: per-layer hidden states -> token-sampled cloud + mean pool."""
    yes_id, no_id, ny, nn = margin_token_ids(tok)
    n = len(texts)
    mean_arr = None
    tok_arr = None
    state_prompt = []
    margins = np.zeros(n, dtype=np.float64)
    n_states_seq = None
    with torch.no_grad():
        for s in range(0, n, BATCH_SIZE):
            chunk = texts[s:s + BATCH_SIZE]
            enc = tok(chunk, return_tensors="pt", padding=True)
            out = mdl(**enc, output_hidden_states=True)
            hs = torch.stack(out.hidden_states, dim=1)  # (B, S, T, d)
            b = hs.shape[0]
            if n_states_seq is None:
                n_states_seq = hs.shape[1]
                d = hs.shape[3]
                mean_arr = np.zeros((n, n_states_seq, d), dtype=np.float64)
                tok_arr = np.zeros((n * TOK_POSITIONS, n_states_seq, d),
                                   dtype=np.float64)
            logits = out.logits
            for j in range(b):
                t_real = int(enc["attention_mask"][j].sum())
                li = t_real - 1
                margins[s + j] = float(logits[j, li, yes_id] -
                                       logits[j, li, no_id])
                # pool/gather in FP32, convert only the small results to FP64
                # (all downstream operators remain exact FP64)
                h_j = hs[j, :, :t_real, :]                    # (S,T,d) FP32
                mean_arr[s + j] = h_j.mean(dim=1).to(torch.float64).numpy()
                pos = sample_positions(t_real)
                check(len(pos) == TOK_POSITIONS,
                      f"prompt {s+j} gives {len(pos)} positions != {TOK_POSITIONS}")
                gathered = h_j[:, pos, :].to(torch.float64).numpy()  # (S,P,d)
                for pi in range(TOK_POSITIONS):
                    tok_arr[(s + j) * TOK_POSITIONS + pi] = gathered[:, pi, :]
                    state_prompt.append(s + j)
    check(np.isfinite(mean_arr).all() and np.isfinite(tok_arr).all(),
          "non-finite hidden states")
    check(np.isfinite(margins).all(), "non-finite margins")
    obs = {"answer_token_counts": {"yes": ny, "no": nn},
           "margin_rule": "logit(first token of ' yes') - logit(first token of ' no') at last position",
           "pool_dtype": "float32 mean/gather, FP64 conversion after (operators FP64)"}
    return {"mean": mean_arr, "tok": tok_arr,
            "state_prompt": np.array(state_prompt, dtype=np.int64),
            "margins": margins, "n_states_seq": n_states_seq, "observations": obs}


def extract_hone(tok, mdl, texts):
    """Hone-0-v2: custom looped model without output_hidden_states support.
    Capture the residual stream with forward hooks: tok_emb -> in_norm ->
    6 blocks x k_steps=2 (12 calls, shared weights) -> product-key memory mix
    -> out_norm. States: [emb, in_norm, blk_out x12, post_mix, out_norm].
    Prompts are grouped by exact tokenized length and run as batched
    forwards (causal attention is batch- and padding-independent at real
    positions), amortizing the per-forward 600-cell dequantization."""
    yes_id, no_id, ny, nn = margin_token_ids(tok)
    n = len(texts)
    k_steps = int(mdl.config.k_steps)
    n_blocks = len(mdl.blocks)
    n_states_seq = 2 + k_steps * n_blocks + 2
    d = int(mdl.config.d_model)
    mean_arr = np.zeros((n, n_states_seq, d), dtype=np.float64)
    tok_arr = np.zeros((n * TOK_POSITIONS, n_states_seq, d), dtype=np.float64)
    state_prompt = []
    margins = np.zeros(n, dtype=np.float64)
    rw_t = torch.softmax(mdl.route_logits.float(), dim=0).detach()
    rw = rw_t.to(torch.float64).numpy()
    step_mod = mdl.step_mod.detach().to(torch.float64).numpy().reshape(k_steps, d)
    all_ids = [tok.encode(t, add_special_tokens=True) for t in texts]
    for i, ids in enumerate(all_ids):
        check(len(ids) <= int(mdl.config.max_seq_len),
              f"hone prompt {i} too long: {len(ids)}")
    groups = {}
    for i, ids in enumerate(all_ids):
        groups.setdefault(len(ids), []).append(i)
    for t_len in sorted(groups):
        idxs = groups[t_len]
        rec = {"emb": None, "in_norm": None, "blk_out": [],
               "mem_in": None, "mem_out": None, "out_norm": None}
        handles = []
        handles.append(mdl.tok_emb.register_forward_hook(
            lambda m, inp, o: rec.__setitem__("emb", o.detach())))
        handles.append(mdl.in_norm.register_forward_hook(
            lambda m, inp, o: rec.__setitem__("in_norm", o.detach())))
        for blk in mdl.blocks:
            handles.append(blk.register_forward_hook(
                lambda m, inp, o: rec["blk_out"].append(o.detach())))
        handles.append(mdl.mem.register_forward_pre_hook(
            lambda m, inp: rec.__setitem__("mem_in", inp[0].detach())))
        handles.append(mdl.mem.register_forward_hook(
            lambda m, inp, o: rec.__setitem__("mem_out", o.detach())))
        handles.append(mdl.out_norm.register_forward_hook(
            lambda m, inp, o: rec.__setitem__("out_norm", o.detach())))
        batch = torch.tensor([all_ids[i] for i in idxs], dtype=torch.long)
        with torch.no_grad():
            out = mdl(input_ids=batch)
        for h in handles:
            h.remove()
        check(rec["emb"] is not None and rec["in_norm"] is not None,
              "hone hook capture failed (emb/in_norm)")
        check(len(rec["blk_out"]) == k_steps * n_blocks,
              f"hone block calls {len(rec['blk_out'])} != {k_steps*n_blocks}")
        check(rec["mem_in"] is not None and rec["mem_out"] is not None
              and rec["out_norm"] is not None, "hone hook capture failed (mem/out)")
        logits = out.logits
        for j, i in enumerate(idxs):
            t_real = t_len
            li = t_real - 1
            margins[i] = float(logits[j, li, yes_id] - logits[j, li, no_id])
            states = [rec["emb"][j], rec["in_norm"][j]]
            states += [o[j] for o in rec["blk_out"]]
            post_mix = rw_t[0] * rec["mem_in"][j] + rw_t[1] * rec["mem_out"][j]
            states.append(post_mix)
            states.append(rec["out_norm"][j])
            arr = torch.stack(states, dim=0)          # (S,T,d) FP32
            check(arr.shape[0] == n_states_seq, "hone state count mismatch")
            mean_arr[i] = arr.mean(dim=1).to(torch.float64).numpy()
            pos = sample_positions(t_real)
            check(len(pos) == TOK_POSITIONS,
                  f"hone prompt {i} gives {len(pos)} positions != {TOK_POSITIONS}")
            gathered = arr[:, pos, :].to(torch.float64).numpy()  # (S,P,d)
            for pi in range(TOK_POSITIONS):
                tok_arr[i * TOK_POSITIONS + pi] = gathered[:, pi, :]
                state_prompt.append(i)
    check(np.isfinite(mean_arr).all() and np.isfinite(tok_arr).all(),
          "non-finite hone states")
    check(np.isfinite(margins).all(), "non-finite hone margins")
    obs = {"answer_token_counts": {"yes": ny, "no": nn},
           "margin_rule": "logit(first token of ' yes') - logit(first token of ' no') at last position",
           "pool_dtype": "float32 mean/gather, FP64 conversion after (operators FP64)",
           "looped_core": {"n_core_layers": n_blocks, "k_steps": k_steps,
                           "effective_block_calls": k_steps * n_blocks},
           "route_logits_softmax": [float(x) for x in rw],
           "step_mod_norms": [float(np.linalg.norm(step_mod[k])) for k in range(k_steps)],
           "state_layout": ["tok_emb", "in_norm"] +
                           [f"block_call_{c+1}" for c in range(k_steps * n_blocks)] +
                           ["post_memory_mix", "out_norm"],
           "batched_forward_groups": {str(k): len(v) for k, v in
                                       sorted(groups.items())}}
    return {"mean": mean_arr, "tok": tok_arr,
            "state_prompt": np.array(state_prompt, dtype=np.int64),
            "margins": margins, "n_states_seq": n_states_seq, "observations": obs}


# ---------------------------------------------------------------------------
# Shared numeric helpers (exact operators, FP64)
# ---------------------------------------------------------------------------
def center_rows(A):
    return A - A.mean(axis=0, keepdims=True)


def linear_cka(X, Y):
    """Linear CKA via cross-Gram; exact for different feature dimensions."""
    Xc, Yc = center_rows(X), center_rows(Y)
    num = float(np.sum((Yc.T @ Xc) ** 2))
    den = float(np.linalg.norm(Xc.T @ Xc) * np.linalg.norm(Yc.T @ Yc))
    check(den > 0, "CKA denominator zero")
    return num / den


def top_k_basis(Xc, k):
    """Top-k right singular vectors of centered X (d x k)."""
    _, _, Vt = np.linalg.svd(Xc, full_matrices=False)
    return Vt[:k].T


def procrustes_O(Xp, Yp):
    """Q* = argmin_{Q in O(k)} ||Xp Q - Yp||_F ; returns Q, rel residual."""
    M = Xp.T @ Yp
    U, _, Vt = np.linalg.svd(M)
    Q = U @ Vt
    res = float(np.sum((Xp @ Q - Yp) ** 2) / max(np.sum(Yp ** 2), 1e-300))
    return Q, res


def procrustes_SO(Xp, Yp):
    """Best proper-rotation alignment (det Q = +1 constraint, Kabsch)."""
    M = Xp.T @ Yp
    U, S, Vt = np.linalg.svd(M)
    dd = np.ones(M.shape[0])
    dd[-1] = np.linalg.det(U @ Vt)
    Q = U @ np.diag(dd) @ Vt
    res = float(np.sum((Xp @ Q - Yp) ** 2) / max(np.sum(Yp ** 2), 1e-300))
    return Q, res


def random_orthogonal(k, rng):
    G = rng.standard_normal((k, k))
    Q, R = np.linalg.qr(G)
    Q = Q @ np.diag(np.sign(np.diag(R)))
    return Q


def sign_det(M, rel_tol=1e-10):
    """Robust sign of det(M); returns (0, 0.0) if numerically singular."""
    sv = np.linalg.svd(M, compute_uv=False)
    if sv[-1] <= rel_tol * max(sv[0], 1e-300):
        return 0, 0.0
    det = float(np.linalg.det(M))
    return (1 if det > 0 else -1), det


def dual_ridge_fit_predict(Xtr, ytr, Xte, alpha_rel):
    """Kernel-dual ridge (linear kernel); exact same solution as primal."""
    Xtr_c = Xtr - Xtr.mean(axis=0, keepdims=True)
    mu_y = float(ytr.mean())
    ytr_c = ytr - mu_y
    Xte_c = Xte - Xtr.mean(axis=0, keepdims=True)
    K = Xtr_c @ Xtr_c.T
    alpha = alpha_rel * float(np.trace(K)) / max(K.shape[0], 1)
    check(alpha > 0, "ridge alpha non-positive")
    A = K + alpha * np.eye(K.shape[0])
    dual = np.linalg.solve(A, ytr_c)
    pred = Xte_c @ Xtr_c.T @ dual + mu_y
    return pred


def rmse(a, b):
    return float(np.sqrt(np.mean((np.asarray(a) - np.asarray(b)) ** 2)))


def r2_score(y, pred):
    sst = float(np.sum((y - y.mean()) ** 2))
    if sst <= 0:
        return 0.0
    return 1.0 - float(np.sum((y - pred) ** 2)) / sst


def _avg_ranks(v):
    v = np.asarray(v, dtype=np.float64)
    order = np.argsort(v, kind="mergesort")
    r = np.empty(len(v), dtype=np.float64)
    sv = v[order]
    i = 0
    while i < len(v):
        j = i
        while j + 1 < len(v) and sv[j + 1] == sv[i]:
            j += 1
        r[order[i:j + 1]] = 0.5 * (i + j) + 1.0
        i = j + 1
    return r


def spearman(x, y):
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    rx, ry = _avg_ranks(x), _avg_ranks(y)
    rx = rx - rx.mean()
    ry = ry - ry.mean()
    den = math.sqrt(float(rx @ rx) * float(ry @ ry))
    if den <= 0:
        return 0.0
    return float(rx @ ry) / den


def perm_null_p_one_sided(obs, null_vals, alternative="greater"):
    """Empirical one-sided p-value with +1 correction."""
    null_vals = np.asarray(null_vals, dtype=np.float64)
    if alternative == "greater":
        return (1.0 + float(np.sum(null_vals >= obs))) / (1.0 + len(null_vals))
    return (1.0 + float(np.sum(null_vals <= obs))) / (1.0 + len(null_vals))


def spearman_with_null(x, y, rng, n_perm=N_PERM_NULL, alternative="greater"):
    """Spearman rho + matched label-permutation null p-value."""
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    rho = spearman(x, y)
    nulls = np.array([spearman(x, y[rng.permutation(len(y))])
                      for _ in range(n_perm)])
    p = perm_null_p_one_sided(rho, nulls, alternative)
    return {"rho": rho, "null_mean": float(nulls.mean()),
            "null_p95": float(np.quantile(nulls, 0.95)),
            "empirical_p_one_sided": p}


def pairwise_dists(X):
    G = X @ X.T
    D2 = np.maximum(np.diag(G)[:, None] + np.diag(G)[None, :] - 2.0 * G, 0.0)
    return np.sqrt(D2)


def dyadic_entropy(A):
    """Dyadic singular-value filtration entropy of matrix A (FP64).
    Returns (entropy, bin profile, RAW unfiltered singular spectrum)."""
    sv = np.linalg.svd(A, compute_uv=False)
    e = sv ** 2
    # drop singular values whose energy underflows to exactly 0.0 in FP64
    # (sv < ~1e-154): a zero-energy bin would give p=0 -> log(0). The raw
    # spectrum is returned unchanged for exact invariance comparisons.
    mask = e > 0
    svp = sv[mask]
    ep = e[mask]
    check(len(svp) > 0, "empty singular spectrum")
    total = float(ep.sum())
    bins = np.floor(np.log2(svp)).astype(np.int64)
    prof = {}
    for k in np.unique(bins):
        prof[int(k)] = float(ep[bins == k].sum() / total)
    ps = np.array(list(prof.values()))
    ent = float(-np.sum(ps * np.log(ps)))
    return ent, prof, sv


def hypergeom_tail_pmf(N, K, n, k_obs):
    """P(X >= k_obs) for X ~ Hypergeometric(N total, K success, n draws)."""
    k_obs = int(max(k_obs, 0))
    total = 0.0
    denom = math.comb(N, n)
    check(denom > 0, "hypergeom denominator zero")
    for i in range(k_obs, min(K, n) + 1):
        total += math.comb(K, i) * math.comb(N - K, n - i) / denom
    return float(min(total, 1.0))


# ---------------------------------------------------------------------------
# E1 — per-model geometry: kappa / radial-angular / dyadic entropy + tests
# ---------------------------------------------------------------------------
def exp1_geometry(H, tag, full_nulls):
    """H: (N, S, d) state cloud. Returns per-transition operators + tests."""
    n, S, d = H.shape
    rng = rng_for(("e1", tag))
    iu = np.triu_indices(n, k=1)
    # per-layer pairwise distance matrices, computed once and shared across
    # adjacent transitions (D1 of transition l IS D0 of transition l+1)
    D_layers = [pairwise_dists(H[:, l, :]) for l in range(S)]
    trans = []
    invariance_max_diff = 0.0
    for l in range(S - 1):
        h0 = H[:, l, :]
        h1 = H[:, l + 1, :]
        D0 = D_layers[l]
        D1 = D_layers[l + 1]
        d0 = D0[iu]
        d1 = D1[iu]
        med = float(np.median(d0))
        base = d0 > 1e-9 * max(med, 1e-300)
        # pairs that fully collapse (d1 == 0 while d0 > 0) are excluded from
        # the ratio set (kappa would be infinite) but counted and reported as
        # an independent maximal-distortion signal
        n_collapsed = int(np.sum(base & (d1 <= 0)))
        keep = base & (d1 > 0)
        check(int(keep.sum()) > 10, f"too few valid pairs at transition {l}")
        r = d1[keep] / d0[keep]
        kappa = float(r.max() / r.min())
        kappas_null = []
        for _ in range(N_KAPPA_NULL):
            p = rng.permutation(n)
            # mismatched-pairing null: permuting the points permutes both
            # axes of the distance matrix exactly (indexing reuses the
            # already-computed D1 entries, no matmul re-rounding)
            d1n = D1[np.ix_(p, p)][iu]
            keepn = keep & (d1n > 0)
            rn = d1n[keepn] / d0[keepn]
            kappas_null.append(float(rn.max() / rn.min()))
        # radial vs angular decomposition of the residual update on S^{d-1}
        Dh = h1 - h0
        norms = np.linalg.norm(h0, axis=1)
        check(float(norms.min()) > 0, f"zero-norm state at layer {l}")
        u = h0 / norms[:, None]
        rad_coeff = np.sum(Dh * u, axis=1)
        rad_energy = float(np.sum(rad_coeff ** 2))
        tot_energy = float(np.sum(Dh ** 2))
        check(tot_energy > 0, f"zero residual update at transition {l}")
        rho_radial = rad_energy / tot_energy
        rel_update = float(np.mean(np.linalg.norm(Dh, axis=1)) /
                           np.mean(norms))
        ent, prof, sv = dyadic_entropy(Dh)
        rec = {
            "transition": l,
            "kappa": kappa,
            "max_expansion": float(r.max()),
            "max_contraction": float(r.min()),
            "n_pairs": int(keep.sum()),
            "n_collapsed_pairs": n_collapsed,
            "null_mismatched_kappa_mean": float(np.mean(kappas_null)),
            "kappa_over_null": kappa / float(np.mean(kappas_null)),
            "radial_energy_fraction": rho_radial,
            "angular_energy_fraction": 1.0 - rho_radial,
            "rel_update_norm": rel_update,
            "dyadic_entropy_nats": ent,
            "dyadic_n_bins": len(prof),
            "top_singular_value": float(sv[0]),
        }
        if full_nulls:
            # column-shuffle null, vectorized: an independent uniform random
            # permutation per column (argsort of iid normals)
            perms = np.argsort(rng.standard_normal((Dh.shape[1], n)), axis=1)
            Dcs = Dh[perms.T, np.arange(Dh.shape[1])[None, :]].copy()
            ent_cs, _, _ = dyadic_entropy(Dcs)
            G = rng.standard_normal(Dh.shape)
            G *= math.sqrt(tot_energy / float(np.sum(G ** 2)))
            ent_g, _, _ = dyadic_entropy(G)
            Ql = random_orthogonal(n, rng)
            ent_inv, _, sv_inv = dyadic_entropy(Ql @ Dh)
            invariance_max_diff = max(invariance_max_diff,
                                      abs(ent_inv - ent),
                                      float(np.max(np.abs(sv_inv - sv))))
            rec["null_colshuffle_entropy"] = ent_cs
            rec["null_gaussian_entropy"] = ent_g
        trans.append(rec)
    kappas = np.array([t["kappa"] for t in trans])
    rads = np.array([t["radial_energy_fraction"] for t in trans])
    ents = np.array([t["dyadic_entropy_nats"] for t in trans])
    n_tr = len(trans)
    n_zone = max(2, int(round(0.15 * n_tr)))
    zone_mask = np.zeros(n_tr, dtype=bool)
    zone_mask[:n_zone] = True
    zone_mask[n_tr - n_zone:] = True
    mid_mask = ~zone_mask
    # gate concentration: hypergeometric test for kappa>10 in entry/exit zones
    high = kappas > 10.0
    n_high = int(high.sum())
    n_high_zone = int((high & zone_mask).sum())
    p_gate = hypergeom_tail_pmf(n_tr, int(zone_mask.sum()), n_high, n_high_zone)
    # co-localization tests vs matched permutation nulls
    loc_rad = spearman_with_null(kappas, rads, rng)
    loc_ent = spearman_with_null(kappas, -ents, rng)
    summary = {
        "n_transitions": n_tr,
        "mean_kappa": float(kappas.mean()),
        "max_kappa": float(kappas.max()),
        "argmax_kappa_transition": int(np.argmax(kappas)),
        "median_midstack_kappa": float(np.median(kappas[mid_mask])),
        "max_midstack_kappa": float(kappas[mid_mask].max()),
        "mean_kappa_over_null": float(np.mean([t["kappa_over_null"]
                                               for t in trans])),
        "n_breakdown_transitions_kappa_gt_10": n_high,
        "n_zone_transitions": int(zone_mask.sum()),
        "n_high_kappa_in_zones": n_high_zone,
        "gate_concentration_hypergeom_p": p_gate,
        "mean_radial_fraction": float(rads.mean()),
        "max_radial_fraction": float(rads.max()),
        "argmax_radial_transition": int(np.argmax(rads)),
        "mean_angular_fraction": float(1.0 - rads.mean()),
        "n_transitions_radial_gt_angular": int(np.sum(rads > 0.5)),
        "mean_dyadic_entropy": float(ents.mean()),
        "min_dyadic_entropy": float(ents.min()),
        "argmin_entropy_transition": int(np.argmin(ents)),
        "kappa_vs_radial_spearman": loc_rad,
        "kappa_vs_neg_entropy_spearman": loc_ent,
        "sv_invariance_max_abs_diff": invariance_max_diff,
    }
    if full_nulls:
        summary["mean_null_colshuffle_entropy"] = float(np.mean(
            [t["null_colshuffle_entropy"] for t in trans]))
        summary["mean_null_gaussian_entropy"] = float(np.mean(
            [t["null_gaussian_entropy"] for t in trans]))
    return {"summary": summary, "transitions": trans,
            "zone_mask": [bool(x) for x in zone_mask]}


def exp1_hone_loop_reuse(trans, n_blocks, k_steps, tag):
    """Looped-core test: does pass 2 reuse pass-1 shared-block geometry?"""
    rng = rng_for(("e1loop", tag))
    check(len(trans) >= 2 + k_steps * n_blocks, "hone transition layout mismatch")
    # block call c (1-indexed) == transition l=c (state c -> state c+1)
    kap_p1 = np.array([trans[1 + j]["kappa"] for j in range(n_blocks)])
    kap_p2 = np.array([trans[1 + n_blocks + j]["kappa"] for j in range(n_blocks)])
    rad_p1 = np.array([trans[1 + j]["radial_energy_fraction"] for j in range(n_blocks)])
    rad_p2 = np.array([trans[1 + n_blocks + j]["radial_energy_fraction"]
                       for j in range(n_blocks)])
    ent_p1 = np.array([trans[1 + j]["dyadic_entropy_nats"] for j in range(n_blocks)])
    ent_p2 = np.array([trans[1 + n_blocks + j]["dyadic_entropy_nats"]
                       for j in range(n_blocks)])
    out = {"kappa_pass1": [float(x) for x in kap_p1],
           "kappa_pass2": [float(x) for x in kap_p2],
           "radial_pass1": [float(x) for x in rad_p1],
           "radial_pass2": [float(x) for x in rad_p2],
           "entropy_pass1": [float(x) for x in ent_p1],
           "entropy_pass2": [float(x) for x in ent_p2]}
    for name, a, b in [("kappa", kap_p1, kap_p2), ("radial", rad_p1, rad_p2),
                       ("entropy", ent_p1, ent_p2)]:
        res = spearman_with_null(a, b, rng)
        out[f"pass1_vs_pass2_{name}_spearman"] = res
    return out


# ---------------------------------------------------------------------------
# E2 — cross-family chirality / Procrustes / CKA at matched relative depth
# ---------------------------------------------------------------------------
def build_pca_cache(mean_arr, tag):
    """Per-layer top-PCA_CACHE_K right-singular basis of mean-pooled states."""
    n, S, d = mean_arr.shape
    cache = []
    for l in range(S):
        Xc = center_rows(mean_arr[:, l, :])
        _, _, Vt = np.linalg.svd(Xc, full_matrices=False)
        k = int(min(PCA_CACHE_K, Vt.shape[0]))
        cache.append(Vt[:k].T.copy())
    return cache


def canonical_correlations(Xc, Yc, k_report=8):
    """Top canonical correlations between two centered data matrices."""
    Qx, _ = np.linalg.qr(Xc)
    Qy, _ = np.linalg.qr(Yc)
    s = np.linalg.svd(Qx.T @ Qy, compute_uv=False)
    s = np.clip(s, 0.0, 1.0)
    return [float(x) for x in s[:k_report]]


def exp2_pair(recA, recB, cacheA, cacheB, tag):
    """Align two independently trained models on the same prompt corpus.

    All Procrustes/chirality operators run on unit-Frobenius-normalized
    top-k PCA projections (cross-model activation scales differ by up to
    ~100x, which confounds raw residuals; det(Q) is invariant to positive
    scaling so chirality signs are unaffected). Canonical correlations are
    computed inside the k-dim subspace (full-space CCA with n=64 << d is
    degenerate) with a matched row-permutation null."""
    MA, MB = recA["mean"], recB["mean"]
    n = MA.shape[0]
    check(MB.shape[0] == n, "pair prompt count mismatch")
    SA, SB = MA.shape[1], MB.shape[1]
    rng = rng_for(("e2", tag))
    grid = [j / (GRID_DEPTHS - 1) for j in range(GRID_DEPTHS)]
    # k-independent per-grid quantities (full-state linear CKA)
    shared = []
    for g in grid:
        lA = int(round(g * (SA - 1)))
        lB = int(round(g * (SB - 1)))
        shared.append({
            "grid_depth": g, "layer_a": lA, "layer_b": lB,
            "cka_full": linear_cka(MA[:, lA, :], MB[:, lB, :]),
        })
    per_k = {}
    for k in K_LIST:
        rows = []
        for sh in shared:
            g, lA, lB = sh["grid_depth"], sh["layer_a"], sh["layer_b"]
            X = MA[:, lA, :]
            Y = MB[:, lB, :]
            Xc, Yc = center_rows(X), center_rows(Y)
            VA = cacheA[lA][:, :k]
            VB = cacheB[lB][:, :k]
            check(VA.shape[1] == k and VB.shape[1] == k,
                  f"PCA cache narrower than k={k}")
            Xp, Yp = Xc @ VA, Yc @ VB
            nx = float(np.linalg.norm(Xp))
            ny = float(np.linalg.norm(Yp))
            check(nx > 0 and ny > 0, "zero-norm PCA projection")
            Xn, Yn = Xp / nx, Yp / ny      # unit Frobenius (shape only)
            M = (Xn.T @ Yn) / n
            sM, detM = sign_det(M)
            svM = np.linalg.svd(M, compute_uv=False)
            sv_min_ratio = float(svM[-1] / max(svM[0], 1e-300))
            Q, res_O = procrustes_O(Xn, Yn)
            sQ, _ = sign_det(Q)
            _Qso, res_SO = procrustes_SO(Xn, Yn)
            _Qraw, res_O_raw = procrustes_O(Xp, Yp)  # scale-confounded diagnostic
            cka_full = sh["cka_full"]
            cka_k = linear_cka(Xn, Yn)
            # subspace canonical correlations + matched row-permutation null
            canon = canonical_correlations(Xn, Yn, k_report=min(8, k))
            canon_null_top1 = []
            for _ in range(N_CANON_NULL):
                Yperm = Yn[rng.permutation(n)]
                cn = canonical_correlations(Xn, Yperm, k_report=1)
                canon_null_top1.append(cn[0])
            p_canon_top1 = perm_null_p_one_sided(canon[0], canon_null_top1)
            # nulls
            perm_signs = []
            perm_res = []
            for _ in range(N_E2_PERM):
                Yperm = Yn[rng.permutation(n)]
                s_p, _ = sign_det((Xn.T @ Yperm) / n)
                _Qp, res_p = procrustes_O(Xn, Yperm)
                perm_signs.append(s_p)
                perm_res.append(res_p)
            Qr = random_orthogonal(k, rng)
            Yrot = Yn @ Qr.T
            cka_rot = linear_cka(Xn, Yrot)
            detQr = float(np.linalg.det(Qr))
            R = np.eye(k)
            R[0, 0] = -1.0
            Yrefl = Yn @ R.T
            s_refl, _ = sign_det((Xn.T @ Yrefl) / n)
            cka_refl = linear_cka(Xn, Yrefl)
            rows.append({
                "grid_depth": g, "layer_a": lA, "layer_b": lB,
                "chirality_sign_detM": int(sM),
                "log10_abs_detM": float(math.log10(abs(detM))) if detM != 0 else None,
                "chirality_sv_min_ratio": sv_min_ratio,
                "procrustes_sign_detQ": int(sQ),
                "res_O": res_O, "res_SO": res_SO,
                "res_SO_minus_res_O": res_SO - res_O,
                "res_O_raw_scale_confounded": res_O_raw,
                "fro_norm_ratio_a_over_b": nx / ny,
                "cka_full": cka_full, "cka_k": cka_k,
                "canon_top1": canon[0],
                "canon_top1_null_mean": float(np.mean(canon_null_top1)),
                "canon_top1_empirical_p": p_canon_top1,
                "canon_top_min8": [float(x) for x in canon],
                "null_perm_signs": [int(x) for x in perm_signs],
                "null_perm_res_O_mean": float(np.mean(perm_res)),
                "null_rot_cka_k": cka_rot,
                "null_rot_detQ": detQr,
                "cka_blindspot_abs_diff": abs(cka_rot - cka_k),
                "null_refl_sign": int(s_refl),
                "null_refl_cka_k": cka_refl,
                "refl_detected": int(s_refl == -sM and abs(cka_refl - cka_k) < 1e-9),
            })
        signs = np.array([r["chirality_sign_detM"] for r in rows])
        detq = np.array([r["procrustes_sign_detQ"] for r in rows])
        resO = np.array([r["res_O"] for r in rows])
        resSO = np.array([r["res_SO"] for r in rows])
        ckaF = np.array([r["cka_full"] for r in rows])
        ckaK = np.array([r["cka_k"] for r in rows])
        svr = np.array([r["chirality_sv_min_ratio"] for r in rows])
        canon1 = np.array([r["canon_top1"] for r in rows])
        canon1p = np.array([r["canon_top1_empirical_p"] for r in rows])
        neg = detq < 0
        pos = detq > 0
        # sign-flip count along depth + matched row-permutation null
        def flip_count(seq):
            return int(np.sum(seq[1:] != seq[:-1]))
        obs_flips = flip_count(detq)
        null_flips = []
        for _ in range(200):
            seq = []
            for r in rows:
                ps = r["null_perm_signs"]
                seq.append(ps[rng.integers(0, len(ps))])
            null_flips.append(flip_count(np.array(seq)))
        null_flips = np.array(null_flips)
        p_flips = (1.0 + float(np.sum(null_flips <= obs_flips))) / (1.0 + len(null_flips))
        per_k[str(k)] = {
            "rows": rows,
            "summary": {
                "k": k,
                "n_grid_points": len(rows),
                "n_detQ_negative": int(neg.sum()),
                "n_detM_negative": int((signs < 0).sum()),
                "n_degenerate": int((signs == 0).sum()),
                "sign_consistency_detM_vs_detQ": float(np.mean(signs == detq)),
                "mean_res_O": float(resO.mean()),
                "mean_res_SO": float(resSO.mean()),
                "mean_res_O_raw_scale_confounded": float(np.mean(
                    [r["res_O_raw_scale_confounded"] for r in rows])),
                "mean_fro_norm_ratio_a_over_b": float(np.mean(
                    [r["fro_norm_ratio_a_over_b"] for r in rows])),
                "mean_res_SO_minus_res_O_at_detQ_neg":
                    float((resSO[neg] - resO[neg]).mean()) if neg.any() else None,
                "mean_res_SO_minus_res_O_at_detQ_pos":
                    float((resSO[pos] - resO[pos]).mean()) if pos.any() else None,
                "mean_cka_full_at_detQ_neg": float(ckaF[neg].mean()) if neg.any() else None,
                "mean_cka_full_at_detQ_pos": float(ckaF[pos].mean()) if pos.any() else None,
                "mean_cka_full": float(ckaF.mean()),
                "min_cka_full": float(ckaF.min()),
                "mean_cka_k": float(ckaK.mean()),
                "mean_chirality_sv_min_ratio": float(svr.mean()),
                "n_rows_chirality_identifiable_sv_ratio_gt_1e-3":
                    int(np.sum(svr > 1e-3)),
                "mean_canon_top1": float(canon1.mean()),
                "mean_canon_top1_null": float(np.mean(
                    [r["canon_top1_null_mean"] for r in rows])),
                "n_rows_canon_top1_p_lt_0.05": int(np.sum(canon1p < 0.05)),
                "sign_flip_count_along_depth": obs_flips,
                "null_flip_count_mean": float(null_flips.mean()),
                "null_flip_count_p05": float(np.quantile(null_flips, 0.05)),
                "flip_count_empirical_p_lower": p_flips,
                "null_perm_reflection_rate": float(np.mean(
                    [s < 0 for r in rows for s in r["null_perm_signs"]])),
                "cka_blindspot_max_abs_diff": float(max(
                    r["cka_blindspot_abs_diff"] for r in rows)),
                "injected_reflection_detection_rate": float(np.mean(
                    [r["refl_detected"] for r in rows])),
                "detQ_sign_sequence": [int(x) for x in detq],
            },
        }
    return per_k


# ---------------------------------------------------------------------------
# E3a — muat quotient-section rerun on n>=256 token states, prompt-disjoint
# ---------------------------------------------------------------------------
def exp3_muat(H, margins, state_prompt, tag):
    """H: (N, S, d) token cloud; margins: (P,) per-prompt behavioral target."""
    n, S, d = H.shape
    P = len(margins)
    rng = rng_for(("e3muat", tag))
    b_state = margins[state_prompt]
    sd = float(margins.std())
    check(sd > 0, "zero-variance behavioral target")
    prompt_idx = np.arange(P)
    folds = [(prompt_idx % 2 == 0, prompt_idx % 2 == 1),
             (prompt_idx % 2 == 1, prompt_idx % 2 == 0)]
    layers = []
    for l in range(S):
        X = H[:, l, :]
        oof_obs = np.zeros(n)
        oof_rep = {str(a): np.zeros(n) for a in ALPHA_LIST}
        oof_sel = {str(r): np.zeros(n) for r in RANK_LIST}
        for tr_p, te_p in folds:
            tr = np.isin(state_prompt, prompt_idx[tr_p])
            te = np.isin(state_prompt, prompt_idx[te_p])
            Xtr, Xte = X[tr], X[te]
            btr, bte = b_state[tr], b_state[te]
            D = np.sqrt(np.maximum(
                np.sum(Xte ** 2, axis=1)[:, None]
                + np.sum(Xtr ** 2, axis=1)[None, :]
                - 2.0 * (Xte @ Xtr.T), 0.0))
            nn_idx = np.argmin(D, axis=1)
            oof_obs[te] = btr[nn_idx]
            for a in ALPHA_LIST:
                oof_rep[str(a)][te] = dual_ridge_fit_predict(Xtr, btr, Xte, a)
            Xtr_c = Xtr - Xtr.mean(axis=0, keepdims=True)
            _, _, Vt = np.linalg.svd(Xtr_c, full_matrices=False)
            for r in RANK_LIST:
                r_eff = int(min(r, Vt.shape[0]))
                Vr = Vt[:r_eff].T
                oof_sel[str(r)][te] = dual_ridge_fit_predict(
                    Xtr @ Vr, btr, Xte @ Vr, ALPHA_LIST[0])
        e_obs = rmse(b_state, oof_obs)
        e_rep = {str(a): rmse(b_state, oof_rep[str(a)]) for a in ALPHA_LIST}
        r2_rep = {str(a): r2_score(b_state, oof_rep[str(a)]) for a in ALPHA_LIST}
        e_sel = {str(r): rmse(b_state, oof_sel[str(r)]) for r in RANK_LIST}
        # effective behavioral rank: smallest ladder rank within 0.02 sd of E_rep
        r_eff_behavioral = None
        for r in RANK_LIST:
            if e_sel[str(r)] - e_rep[str(ALPHA_LIST[0])] <= 0.02 * sd:
                r_eff_behavioral = r
                break
        # nulls: scrambled targets (prompt-level permutation), scrambled rows
        b_sc_prompt = margins[rng.permutation(P)]
        b_sc = b_sc_prompt[state_prompt]
        pred_null = np.zeros(n)
        pred_null_rows = np.zeros(n)
        X_sc = X[rng.permutation(n)]
        for tr_p, te_p in folds:
            tr = np.isin(state_prompt, prompt_idx[tr_p])
            te = np.isin(state_prompt, prompt_idx[te_p])
            pred_null[te] = dual_ridge_fit_predict(
                X[tr], b_sc[tr], X[te], ALPHA_LIST[0])
            pred_null_rows[te] = dual_ridge_fit_predict(
                X_sc[tr], b_state[tr], X_sc[te], ALPHA_LIST[0])
        layers.append({
            "layer": l,
            "E_obs_nn_rmse": e_obs,
            "E_obs_nn_rmse_norm": e_obs / sd,
            "E_rep_ridge_rmse": e_rep,
            "E_rep_ridge_rmse_norm": {k: v / sd for k, v in e_rep.items()},
            "R2_rep": r2_rep,
            "E_sel_rmse": e_sel,
            "E_sel_rmse_norm": {k: v / sd for k, v in e_sel.items()},
            "effective_behavioral_rank": r_eff_behavioral,
            "gap_sel32_minus_rep_norm":
                (e_sel[str(RANK_LIST[-1])] - e_rep[str(ALPHA_LIST[0])]) / sd,
            "null_scrambled_target_R2": r2_score(b_sc, pred_null),
            "null_scrambled_rows_rmse_norm": rmse(b_state, pred_null_rows) / sd,
        })
    arr = lambda key: np.array([e[key] for e in layers], dtype=np.float64)
    r2s = np.array([e["R2_rep"][str(ALPHA_LIST[0])] for e in layers])
    r_effs = [e["effective_behavioral_rank"] for e in layers]
    r_effs_valid = [r for r in r_effs if r is not None]
    summary = {
        "n_states": n,
        "n_prompts": P,
        "fold_rule": "prompt-parity disjoint (even/odd prompt index)",
        "mean_E_obs_norm": float(arr("E_obs_nn_rmse_norm").mean()),
        "mean_E_rep_norm": {str(a): float(np.mean(
            [e["E_rep_ridge_rmse_norm"][str(a)] for e in layers]))
            for a in ALPHA_LIST},
        "mean_R2_rep": {str(a): float(np.mean(
            [e["R2_rep"][str(a)] for e in layers])) for a in ALPHA_LIST},
        "max_R2_rep": float(r2s.max()),
        "argmax_R2_rep_layer": int(np.argmax(r2s)),
        "mean_null_scrambled_target_R2": float(np.mean(
            [e["null_scrambled_target_R2"] for e in layers])),
        "mean_null_scrambled_rows_rmse_norm": float(np.mean(
            [e["null_scrambled_rows_rmse_norm"] for e in layers])),
        "mean_gap_sel32_minus_rep_norm": float(np.mean(
            [e["gap_sel32_minus_rep_norm"] for e in layers])),
        "effective_rank_counts": {str(r): int(sum(1 for x in r_effs if x == r))
                                  for r in RANK_LIST},
        "n_layers_rank_above_ladder": int(sum(1 for x in r_effs if x is None)),
        "modal_effective_rank": (int(max(set(r_effs_valid), key=r_effs_valid.count))
                                 if r_effs_valid else None),
        "std_b": sd,
    }
    return {"summary": summary, "layers": layers}


# ---------------------------------------------------------------------------
# E3b — layer-by-layer curvature: Gromov delta + Ptolemy (CAT(0)) excess
# ---------------------------------------------------------------------------
def _tuple_metrics(D, tuples):
    """Per-4-tuple Gromov delta and Ptolemy excess from a distance matrix."""
    a, b, c, d = tuples[:, 0], tuples[:, 1], tuples[:, 2], tuples[:, 3]
    d_ab = D[a, b]; d_ac = D[a, c]; d_ad = D[a, d]
    d_bc = D[b, c]; d_bd = D[b, d]; d_cd = D[c, d]
    S1 = d_ab + d_cd
    S2 = d_ac + d_bd
    S3 = d_ad + d_bc
    stack = np.stack([S1, S2, S3], axis=1)
    s_sorted = np.sort(stack, axis=1)
    delta = 0.5 * (s_sorted[:, 2] - s_sorted[:, 1])
    scale = (d_ab + d_ac + d_ad + d_bc + d_bd + d_cd) / 6.0
    scale = np.maximum(scale, 1e-150)
    ptolemy = d_ac * d_bd - d_ab * d_cd - d_ad * d_bc
    return delta / scale, ptolemy / (scale ** 2), scale


def exp3_curvature(H, kappa_per_transition, tag):
    """4-point Gromov hyperbolicity + Ptolemy/CAT(0) excess per layer under
    Euclidean (raw) and spherical S^{d-1} geodesic metrics, with sign-flip
    and shuffled-distance matched nulls."""
    n, S, d = H.shape
    rng = rng_for(("e3curv", tag))
    tuples = rng.integers(0, n, size=(N_CURV_TUPLES, 4))
    # enforce distinct indices within each tuple (deterministic resample)
    for i in range(N_CURV_TUPLES):
        while len(set(tuples[i].tolist())) < 4:
            tuples[i] = rng.integers(0, n, size=4)
    layers = []
    for l in range(S):
        X = H[:, l, :]
        D_e = pairwise_dists(X)
        norms = np.linalg.norm(X, axis=1)
        check(float(norms.min()) > 0, f"zero-norm state at layer {l}")
        Xn = X / norms[:, None]
        cos = np.clip(Xn @ Xn.T, -1.0, 1.0)
        D_s = np.arccos(cos)
        d_e, p_e, scale_e = _tuple_metrics(D_e, tuples)
        d_s, p_s, scale_s = _tuple_metrics(D_s, tuples)
        # exclude degenerate tuples (near-zero scale, e.g. identical shared
        # suffix-token embeddings at layer 0) from aggregates; count them
        med_scale = float(np.median(scale_e))
        valid = scale_e > 1e-9 * max(med_scale, 1e-300)
        n_degenerate = int(np.sum(~valid))
        check(int(valid.sum()) > 32, f"too few valid 4-tuples at layer {l}")
        d_e, p_e = d_e[valid], p_e[valid]
        d_s, p_s = d_s[valid], p_s[valid]
        scale_e_v = scale_e[valid]
        n_valid = int(valid.sum())
        # sign-flip nulls (500 draws) on tuple-level values
        signs = rng.choice(np.array([-1.0, 1.0]), size=(N_PERM_NULL, n_valid))
        null_mean_p_s = (signs * p_s[None, :]).mean(axis=1)
        null_mean_diff = (signs * (d_e - d_s)[None, :]).mean(axis=1)
        p_ptolemy_sphere = perm_null_p_one_sided(float(p_s.mean()), null_mean_p_s)
        p_delta_diff = perm_null_p_one_sided(float((d_e - d_s).mean()), null_mean_diff)
        # shuffled-distance null: permute the 6 distances within each tuple
        a, b, c, dd = (tuples[valid, 0], tuples[valid, 1],
                       tuples[valid, 2], tuples[valid, 3])
        vals_e = np.stack([D_e[a, b], D_e[a, c], D_e[a, dd],
                           D_e[b, c], D_e[b, dd], D_e[c, dd]], axis=1)
        vals_s = np.stack([D_s[a, b], D_s[a, c], D_s[a, dd],
                           D_s[b, c], D_s[b, dd], D_s[c, dd]], axis=1)

        def tuple_functionals(v):
            d01, d02, d03, d12, d13, d23 = (v[:, i] for i in range(6))
            S1 = d01 + d23; S2 = d02 + d13; S3 = d03 + d12
            st = np.sort(np.stack([S1, S2, S3], axis=1), axis=1)
            delta = 0.5 * (st[:, 2] - st[:, 1])
            scale = np.maximum(v.mean(axis=1), 1e-150)
            pto = d02 * d13 - d01 * d23 - d03 * d12
            return delta / scale, pto / scale ** 2

        null_delta_e = []
        null_ptolemy_s = []
        for _ in range(N_CURV_SHUFFLE_NULL):
            perm = rng.permutation(6)
            de_sh, _ = tuple_functionals(vals_e[:, perm])
            _, ps_sh = tuple_functionals(vals_s[:, perm])
            null_delta_e.append(float(de_sh.mean()))
            null_ptolemy_s.append(float(ps_sh.mean()))
        null_delta_e = np.array(null_delta_e)
        null_ptolemy_s = np.array(null_ptolemy_s)
        iu_all = np.triu_indices(n, k=1)
        dists_all = D_e[iu_all]
        dist_cv = float(dists_all.std() / max(dists_all.mean(), 1e-300))
        mean_delta_e = float(d_e.mean())
        mean_delta_s = float(d_s.mean())
        mean_p_e = float(p_e.mean())
        mean_p_s = float(p_s.mean())
        # classification (exact rules, documented)
        spherical_like = bool(p_ptolemy_sphere < 0.05 and mean_p_s > 0
                              and mean_delta_s < mean_delta_e)
        tree_like = bool(mean_delta_e < float(np.quantile(null_delta_e, 0.05)))
        if spherical_like:
            cls = "spherical_positive_curvature"
        elif tree_like:
            cls = "tree_like_hyperbolic_CAT0"
        else:
            cls = "euclidean_intermediate"
        layers.append({
            "layer": l,
            "gromov_delta_norm_euclid": mean_delta_e,
            "gromov_delta_norm_spherical": mean_delta_s,
            "ptolemy_excess_norm_euclid": mean_p_e,
            "ptolemy_excess_norm_spherical": mean_p_s,
            "ptolemy_sphere_signflip_p": p_ptolemy_sphere,
            "delta_e_minus_s_signflip_p": p_delta_diff,
            "null_shuffled_delta_e_mean": float(null_delta_e.mean()),
            "null_shuffled_delta_e_p05": float(np.quantile(null_delta_e, 0.05)),
            "null_shuffled_ptolemy_s_mean": float(null_ptolemy_s.mean()),
            "pairwise_distance_cv": dist_cv,
            "mean_tuple_scale_euclid": float(scale_e_v.mean()),
            "n_valid_tuples": n_valid,
            "n_degenerate_tuples": n_degenerate,
            "classification": cls,
        })
    # curvature-phase vs kappa-gate co-localization (curvature at layer l+1
    # vs transition l, mirroring the T3 drift alignment)
    kap = np.asarray(kappa_per_transition, dtype=np.float64)
    d_e_arr = np.array([e["gromov_delta_norm_euclid"] for e in layers[1:]])
    p_s_arr = np.array([e["ptolemy_excess_norm_spherical"] for e in layers[1:]])
    check(len(kap) == len(d_e_arr), "kappa/curvature length mismatch")
    rng2 = rng_for(("e3curvloc", tag))
    loc_delta = spearman_with_null(kap, d_e_arr, rng2)
    loc_ptolemy = spearman_with_null(kap, p_s_arr, rng2)
    classes = [e["classification"] for e in layers]
    summary = {
        "n_tuples": N_CURV_TUPLES,
        "classification_counts": {c: int(classes.count(c)) for c in sorted(set(classes))},
        "mean_gromov_delta_norm_euclid": float(np.mean(
            [e["gromov_delta_norm_euclid"] for e in layers])),
        "mean_gromov_delta_norm_spherical": float(np.mean(
            [e["gromov_delta_norm_spherical"] for e in layers])),
        "mean_ptolemy_excess_norm_euclid": float(np.mean(
            [e["ptolemy_excess_norm_euclid"] for e in layers])),
        "mean_ptolemy_excess_norm_spherical": float(np.mean(
            [e["ptolemy_excess_norm_spherical"] for e in layers])),
        "n_layers_ptolemy_sphere_significant_positive": int(sum(
            1 for e in layers if e["ptolemy_sphere_signflip_p"] < 0.05
            and e["ptolemy_excess_norm_spherical"] > 0)),
        "kappa_vs_gromov_delta_spearman": loc_delta,
        "kappa_vs_ptolemy_sphere_spearman": loc_ptolemy,
    }
    return {"summary": summary, "layers": layers}


# ---------------------------------------------------------------------------
# E4 — exact feedback rules computed from E1-E3 measurements
# ---------------------------------------------------------------------------
def exp4_rules(model_geo, hone_loop, cross_profiles, pair_summaries):
    """Derive falsifiable architectural/quantization rules from measurements."""
    rules = {"per_model": {}, "cross_family": {}, "looped": {}}
    for name, geo in model_geo.items():
        trans = geo["transitions"]
        kappas = [t["kappa"] for t in trans]
        tiers = []
        for t in trans:
            k = t["kappa"]
            tier = "protect_high_precision" if k > 10.0 else (
                "standard" if k > 3.0 else "aggressive_low_bits")
            tiers.append({"transition": t["transition"], "kappa": k, "tier": tier})
        n_protect = sum(1 for x in tiers if x["tier"] == "protect_high_precision")
        n_aggr = sum(1 for x in tiers if x["tier"] == "aggressive_low_bits")
        leverage = sorted(tiers, key=lambda x: -x["kappa"])[:5]
        rules["per_model"][name] = {
            "precision_tiers": tiers,
            "n_protect": n_protect,
            "n_standard": len(tiers) - n_protect - n_aggr,
            "n_aggressive": n_aggr,
            "adapter_leverage_top5": leverage,
            "rule": ("allocate high bit-width/error-compensation to the "
                     "protect transitions (kappa>10); quantize aggressive "
                     "transitions (kappa<=3) hard; place behavior-change "
                     "adapters at the top-kappa transitions"),
        }
    if hone_loop is not None:
        # measured per-pass kappas compound multiplicatively; the naive
        # kappa_max^k_steps assumption is only valid if pass geometry is
        # reused, which the loop-reuse Spearman test directly measures
        kap1 = [float(x) for x in hone_loop["kappa_pass1"]]
        kap2 = [float(x) for x in hone_loop["kappa_pass2"]]
        compounded = [a * b for a, b in zip(kap1, kap2)]
        k_max = max(compounded)
        stable = None
        if k_max > 1.0:
            stable = int(math.floor(math.log(10.0) / math.log(k_max)))
        rules["looped"] = {
            "per_block_kappa_pass1": kap1,
            "per_block_kappa_pass2": kap2,
            "per_block_compounded_kappa_measured": [float(x) for x in compounded],
            "max_compounded_kappa": float(k_max),
            "naive_kappa_max_pow_k_steps": float(max(kap1) ** 2),
            "max_stable_loop_depth_kappa_budget_10": stable,
            "pass1_vs_pass2_kappa_spearman":
                hone_loop["pass1_vs_pass2_kappa_spearman"],
            "rule": ("a looped stack reusing a shared block compounds "
                     "distortion multiplicatively across passes with the "
                     "MEASURED per-pass kappa (input-dependent gates can "
                     "make pass-2 kappa << pass-1 kappa, falsifying the "
                     "naive kappa_max^k_steps bound); stable loop depth = "
                     "floor(log(10)/log(max measured compounded kappa))"),
        }
    # cross-family universality separation from measured profile correlations
    sig_pairs = []
    nonsig_pairs = []
    for pname, prof in cross_profiles.items():
        ok = all(prof[m]["empirical_p_one_sided"] < 0.05
                 for m in ("kappa", "radial", "entropy"))
        (sig_pairs if ok else nonsig_pairs).append(pname)
    rules["cross_family"] = {
        "pairs_with_all_three_profiles_significant": sig_pairs,
        "pairs_with_any_profile_not_significant": nonsig_pairs,
        "rule": ("cathedral geometry generalizes only across pairs whose "
                 "kappa/radial/entropy depth-profiles all correlate "
                 "significantly vs permutation nulls; otherwise the finding "
                 "is family-specific"),
    }
    rules["chirality"] = {
        "pairs_with_any_detQ_negative": [
            p for p, s in pair_summaries.items()
            if any(s[k]["summary"]["n_detQ_negative"] > 0 for k in s)],
        "rule": ("cross-family Procrustes alignments with det(Q)=-1 require "
                 "SO(k)-constrained residuals res_SO>res_O; CKA remains "
                 "blind to the chiral component (Gram-only)"),
    }
    return rules


# ---------------------------------------------------------------------------
# Orchestration
# ---------------------------------------------------------------------------
def main():
    t_start = time.time()
    torch.set_num_threads(max(1, min(8, os.cpu_count() or 1)))
    torch.manual_seed(SEED)
    np.random.seed(SEED)
    warnings.filterwarnings("error")  # R4: surface any warning as an error

    bat = build_battery()
    texts = [e["text"] for e in bat]
    targets = np.array([e["target"] for e in bat], dtype=np.float64)

    specs = [
        ("qwen05", snapshot_path("Qwen/Qwen2.5-0.5B"), "hf", False,
         "Qwen2.5 (Alibaba; GQA+SwiGLU+RoPE; AdamW)"),
        ("smollm2", snapshot_path("HuggingFaceTB/SmolLM2-360M"), "hf", False,
         "SmolLM2 (HuggingFaceTB; Llama-style GQA; AdamW)"),
        ("qwen15", snapshot_path("Qwen/Qwen2.5-1.5B"), "hf", False,
         "Qwen2.5 (Alibaba; GQA+SwiGLU+RoPE; AdamW; 2.7x qwen05 scale)"),
        ("hone", HONE_PATH, "hone", True,
         "Hone-0-v2 (custom looped 6-core x2; 600-cell+8 S^3 2.00bpw; "
         "product-key memory; Muon optimizer)"),
    ]

    results = {
        "meta": {
            "track": "LPI-207-W2C",
            "seed": SEED,
            "torch_version": torch.__version__,
            "numpy_version": np.__version__,
            "python": sys.version.split()[0],
            "debug_flag": bool(__debug__),
            "battery": bat,
            "battery_targets": [int(t) for t in targets],
            "n_prompts": N_PROMPTS,
            "tok_positions_per_prompt": TOK_POSITIONS,
            "k_list": K_LIST,
            "rank_list": RANK_LIST,
            "alpha_list": ALPHA_LIST,
            "n_perm_null": N_PERM_NULL,
            "grid_depths": GRID_DEPTHS,
            "device": "cpu",
            "offline": True,
        },
        "models": {},
        "e1_cross_model": {},
        "e2_pairs": {},
        "e4_rules": {},
    }

    model_recs = {}
    model_geo = {}
    hone_loop = None
    for name, path, kind, trc, family in specs:
        check(os.path.isdir(path), f"missing local model dir: {path}")
        t0 = time.time()
        tok, mdl = load_hf(path, trc)
        if kind == "hf":
            rec = extract_hf(tok, mdl, texts)
        else:
            rec = extract_hone(tok, mdl, texts)
        load_s = time.time() - t0
        del mdl
        import gc
        gc.collect()
        n_states = rec["tok"].shape[0]
        check(n_states >= 256, f"{name}: only {n_states} token states < 256")
        sign_acc = float(np.mean(np.sign(rec["margins"]) == targets))
        print(f"[extract] {name}: states_seq={rec['n_states_seq']} "
              f"d={rec['tok'].shape[2]} n_tok_states={n_states} "
              f"margin_sign_acc={sign_acc:.3f} {load_s:.1f}s", flush=True)

        # E1 on both lenses (token cloud full nulls; mean pool real + kappa null)
        t1 = time.time()
        geo_tok = exp1_geometry(rec["tok"], (name, "tok"), full_nulls=True)
        geo_mean = exp1_geometry(rec["mean"], (name, "mean"), full_nulls=False)
        e1_s = time.time() - t1
        # E3 on the token cloud
        t2 = time.time()
        muat = exp3_muat(rec["tok"], rec["margins"], rec["state_prompt"], name)
        kappa_prof = [t["kappa"] for t in geo_tok["transitions"]]
        curv = exp3_curvature(rec["tok"], kappa_prof, name)
        e3_s = time.time() - t2
        if name == "hone":
            n_blocks = int(rec["observations"]["looped_core"]["n_core_layers"])
            k_steps = int(rec["observations"]["looped_core"]["k_steps"])
            hone_loop = exp1_hone_loop_reuse(geo_tok["transitions"],
                                             n_blocks, k_steps, name)
        results["models"][name] = {
            "path": path,
            "family": family,
            "n_states_seq": rec["n_states_seq"],
            "hidden_size": int(rec["tok"].shape[2]),
            "n_token_states": int(n_states),
            "observations": rec["observations"],
            "margins": [float(x) for x in rec["margins"]],
            "behavioral_sign_accuracy_vs_ground_truth": sign_acc,
            "load_extract_seconds": round(load_s, 2),
            "e1_geometry_token_cloud": geo_tok,
            "e1_geometry_mean_pool": geo_mean,
            "e1_seconds": round(e1_s, 2),
            "e3_muat": muat,
            "e3_curvature": curv,
            "e3_seconds": round(e3_s, 2),
        }
        model_recs[name] = rec
        model_geo[name] = geo_tok
        s1 = geo_tok["summary"]
        print(f"[e1] {name}: maxK={s1['max_kappa']:.2f}@T{s1['argmax_kappa_transition']} "
              f"midK={s1['median_midstack_kappa']:.3f} "
              f"gateP={s1['gate_concentration_hypergeom_p']:.2e} "
              f"radial={s1['mean_radial_fraction']:.4f} "
              f"H={s1['mean_dyadic_entropy']:.3f} "
              f"k~rad rho={s1['kappa_vs_radial_spearman']['rho']:.3f} "
              f"(p={s1['kappa_vs_radial_spearman']['empirical_p_one_sided']:.4f}) "
              f"[{e1_s:.1f}s]",
              flush=True)
        print(f"[e3] {name}: muat R2={muat['summary']['mean_R2_rep']['0.01']:.4f} "
              f"nullR2={muat['summary']['mean_null_scrambled_target_R2']:.4f} "
              f"modalRank={muat['summary']['modal_effective_rank']} | "
              f"curv classes={curv['summary']['classification_counts']} "
              f"k~delta rho={curv['summary']['kappa_vs_gromov_delta_spearman']['rho']:.3f}"
              f" [{e3_s:.1f}s]",
              flush=True)

    # ---- E1 cross-model profile correlation at matched relative depth ------
    grid = np.linspace(0.0, 1.0, 24)
    profiles = {}
    for name, geo in model_geo.items():
        trans = geo["transitions"]
        m = len(trans)
        centers = (np.arange(m) + 0.5) / m
        profiles[name] = {
            "kappa": np.interp(grid, centers, [t["kappa"] for t in trans]),
            "radial": np.interp(grid, centers,
                                 [t["radial_energy_fraction"] for t in trans]),
            "entropy": np.interp(grid, centers,
                                 [t["dyadic_entropy_nats"] for t in trans]),
        }
    names = list(model_geo.keys())
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            na, nb = names[i], names[j]
            pname = f"{na}_vs_{nb}"
            rng = rng_for(("e1x", pname))
            entry = {}
            for metric in ("kappa", "radial", "entropy"):
                a = profiles[na][metric]
                b = profiles[nb][metric]
                res = spearman_with_null(a, b, rng)
                entry[metric] = res
            results["e1_cross_model"][pname] = entry
            print(f"[e1x] {pname}: kappa rho={entry['kappa']['rho']:.3f} "
                  f"(p={entry['kappa']['empirical_p_one_sided']:.4f}) "
                  f"radial rho={entry['radial']['rho']:.3f} "
                  f"entropy rho={entry['entropy']['rho']:.3f}", flush=True)

    # ---- E2 cross-family chirality pairs ------------------------------------
    pair_specs = [("qwen05", "smollm2"), ("qwen05", "qwen15"),
                  ("qwen05", "hone"), ("smollm2", "hone")]
    caches = {name: build_pca_cache(model_recs[name]["mean"], name)
              for name in names}
    pair_summaries = {}
    for na, nb in pair_specs:
        pname = f"{na}_vs_{nb}"
        t3 = time.time()
        per_k = exp2_pair(model_recs[na], model_recs[nb],
                          caches[na], caches[nb], pname)
        e2_s = time.time() - t3
        results["e2_pairs"][pname] = {
            "model_a": na, "model_b": nb, "per_k": per_k,
            "e2_seconds": round(e2_s, 2),
        }
        pair_summaries[pname] = per_k
        for k in K_LIST:
            s = per_k[str(k)]["summary"]
            print(f"[e2] {pname} k={k}: detQ-={s['n_detQ_negative']}/"
                  f"{s['n_grid_points']} flips={s['sign_flip_count_along_depth']} "
                  f"(null {s['null_flip_count_mean']:.1f}, p={s['flip_count_empirical_p_lower']:.4f}) "
                  f"CKA={s['mean_cka_full']:.4f} CKAk={s['mean_cka_k']:.4f} "
                  f"resO={s['mean_res_O']:.4f} "
                  f"(nullPerm {np.mean([r['null_perm_res_O_mean'] for r in per_k[str(k)]['rows']]):.4f}) "
                  f"svMin={s['mean_chirality_sv_min_ratio']:.2e} "
                  f"canon1={s['mean_canon_top1']:.3f} "
                  f"(null {s['mean_canon_top1_null']:.3f}, "
                  f"nP<0.05={s['n_rows_canon_top1_p_lt_0.05']}) "
                  f"gapNeg={s['mean_res_SO_minus_res_O_at_detQ_neg']}", flush=True)

    # ---- E4 derived rules ----------------------------------------------------
    cross_profiles = results["e1_cross_model"]
    results["e4_rules"] = exp4_rules(model_geo, hone_loop, cross_profiles,
                                      pair_summaries)
    if hone_loop is not None:
        results["models"]["hone"]["e1_loop_reuse"] = hone_loop

    results["meta"]["total_seconds"] = round(time.time() - t_start, 2)
    with open(RESULTS_PATH, "w") as f:
        json.dump(results, f, indent=1)
    print(f"[done] wrote {RESULTS_PATH} in {results['meta']['total_seconds']}s",
          flush=True)

    # ---- compact console summary --------------------------------------------
    print("\n=== W2C SUMMARY ===")
    for name, md in results["models"].items():
        s1 = md["e1_geometry_token_cloud"]["summary"]
        s3 = md["e3_muat"]["summary"]
        sc = md["e3_curvature"]["summary"]
        print(f"{name}: E1 maxK={s1['max_kappa']:.2f} midK={s1['median_midstack_kappa']:.3f} "
              f"gateP={s1['gate_concentration_hypergeom_p']:.2e} "
              f"angFrac={s1['mean_angular_fraction']:.3f} H={s1['mean_dyadic_entropy']:.3f} | "
              f"E3 R2={s3['mean_R2_rep']['0.01']:.4f} "
              f"nullR2={s3['mean_null_scrambled_target_R2']:.4f} "
              f"rank={s3['modal_effective_rank']} | "
              f"curv={sc['classification_counts']}")
    for pname, pd in results["e2_pairs"].items():
        for k in K_LIST:
            s = pd["per_k"][str(k)]["summary"]
            print(f"E2 {pname} k={k}: detQ-={s['n_detQ_negative']}/{s['n_grid_points']} "
                  f"flips={s['sign_flip_count_along_depth']} "
                  f"pFlip={s['flip_count_empirical_p_lower']:.4f} "
                  f"CKA={s['mean_cka_full']:.4f} "
                  f"blindspot={s['cka_blindspot_max_abs_diff']:.1e} "
                  f"reflDet={s['injected_reflection_detection_rate']:.2f}")


if __name__ == "__main__":
    main()
