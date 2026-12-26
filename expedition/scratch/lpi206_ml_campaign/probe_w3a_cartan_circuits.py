#!/usr/bin/env python3
"""LPI-207 Wave-3 Core Strike W3-A — Cartan Lie-Algebra Decomposition of
Neural Circuits (micro-geometry of the Two-Gate Cathedral).

Tests the deep mechanistic cause of the T3/W2C finding (mid-stack residual
updates 83-89% angular on S^{d-1}, radial singular entry/exit gates) inside
the weights and sub-blocks of FOUR cached CPU models:

  qwen05   Qwen/Qwen2.5-0.5B           (24L d=896  h=14 kv=2 hd=64)
  smollm2  HuggingFaceTB/SmolLM2-360M   (32L d=960  h=15 kv=5 hd=64)
  qwen15   Qwen/Qwen2.5-1.5B            (28L d=1536 h=12 kv=2 hd=128) BASE
  qwen15i  Qwen/Qwen2.5-1.5B-Instruct   (same arch)                     SFT

(Hone-0-v2-600Cell-Muon-125M is EXCLUDED by design: its custom
modeling_hone_v2.py uses a single fused _HoneV2Block with no separable
self_attn/mlp submodules and Packed600CellLinear quantized linears, so
sub-block hooking and W_O W_V extraction are not cleanly defined; W2C
already covered Hone at whole-block level.)

Probes (all statistics FP64; heavy matmuls FP32 torch with small results
converted to FP64, same convention as probe_w2c_universal_cathedral.py):

  Probe A — Attn vs MLP division of labor. Per decoder layer, forward hooks
    capture h_l (pre-input_layernorm residual input), Dh_attn (self_attn
    output, pre-residual-add), h_mid (pre-post_attention_layernorm), Dh_mlp
    (mlp output). Per layer on the n=96 token-state cloud:
    (i) radial/angular energy fraction of Dh_attn vs h_l and Dh_mlp vs h_mid
        (and vs h_l for the cancellation analysis),
    (ii) local bi-Lipschitz kappa of the sub-block maps h_l -> h_l+Dh_attn
         and h_mid -> h_mid+Dh_mlp (Yang-Poggio pairwise-distance ratio,
         same method as W2C E1) with mismatched-pairing nulls,
    (iii) cos(Dh_attn, Dh_mlp) per state with shuffle null + matched
          Gaussian random-direction null,
    plus radial-cancellation correlation corr(<u,Dh_attn>,<u,Dh_mlp>),
    residual norm growth |h_{l+1}|/|h_l|, and effective rank (participation
    ratio) of each Dh cloud.

  Probe B — Cartan decomposition gl(d) = sym(d) + so(d) of the OV circuits.
    Static: per head M_h = O_h V_g (O_h = o_proj weight slice d x hd,
    V_g = v_proj weight slice hd x d; GQA group g(h)) and summed
    M_l = sum_h M_h, via the exact k x k trace identities
      ||M||_F^2 = tr((V V^T)(O^T O)),  tr(M^2) = tr((V O)^2)
    so no d x d product is needed per head. Skew energy reported in TWO
    normalizations (the prompt formula ||M-M^T||^2/(2||M||^2) equals 2x the
    standard skew fraction ||M-M^T||^2/(4||M||^2); under the standard
    normalization an iid Gaussian matrix scores -> 0.5, a pure so(d)
    generator -> 1, a pure sym(d) matrix -> 0; both are reported and the
    hypothesis tests use the standard one). Nulls: matched Gaussian-product
    (V',O' iid Gaussian rescaled to the real Frobenius norms) and
    mismatched kv-group pairing (O_h V_{g'}), on a deterministic layer/head
    subsample. Depth zones: entry/exit = first/last max(2,round(0.15L)).
    Live: exact empirical tangent projections cos(h_l, Dh_attn),
    cos(h_l, Dh_mlp), cos(h_mid, Dh_mlp) vs the random-direction scale
    1/sqrt(d) and vs shuffle nulls.
    Pre-registered discriminator (zero confirmation bias):
      H_Lie      supported on a model iff mid-zone mean standard skew
                 fraction > 0.5 by >3 null-sigma AND exceeds both gate
                 zones by >0.05 AND exceeds the matched nulls by >3 sigma.
      H_Geometry supported on a model iff mid-zone skew is within 3 null-
                 sigma of the matched null (or <= 0.5 + 3 sigma) AND the
                 mid-zone live |cos(h,Dh)| is < 0.5x the shuffle-null scale
                 (genuinely tangent) AND the mid-zone radial-cancellation
                 correlation is < -0.2.
    Both can hold (hybrid); both can fail.

  Probe C — Sub-layer holonomy / involution structure.
    (a) Attn-MLP interaction angle cos(Dh_attn,Dh_mlp) and effective ranks
        across depth; Base (qwen15) vs Instruct (qwen15i) per-layer deltas
        for every Probe-A/B metric, summarizing WHICH sub-block and WHICH
        Cartan component moves under SFT.
    (b) weird-silicon Z/2 involution test on real MLP weights: rows of
        W_gate, W_up and W_down^T (per-neuron vectors) on layers
        {0, L//2, L-1}; observed antipodal tail rates cos(w_i,-w_j) >= tau
        for tau in {0.3,0.5,0.7} vs (1) the exact analytic uniform-direction
        null P(cos>=tau) = 0.5*I_{1-tau^2}((d-1)/2,1/2) with Poisson tail
        p-values (regularized incomplete beta/gamma, pure-Python continued
        fractions), (2) 16 empirical matched Gaussian draws, (3) 16
        within-row column-permutation draws; positive-cosine tail kept as
        anisotropy control; mutual nearest-antipodal pair counts vs nulls.

R4 constraints: deterministic (crc32-keyed RNG streams, fixed seed 207),
no network (HF_HUB_OFFLINE=1, local paths only), CPU-only FP32 forward
(CUDA_VISIBLE_DEVICES=""), zero bare `assert` (every gate routes through
check() -> RuntimeError, surviving -O), runs cleanly under python3 -I -B /
-I -O -B / -I -B -W error. All timing fields use the suffix "_seconds"
(stripped for R4 metric-identity comparison) plus meta.debug_flag (also
stripped: it legitimately differs between -B and -O-B modes).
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
import zlib

import numpy as np
import torch

SEED = 207
HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS_PATH = os.path.join(HERE, "w3a_results.json")
SNAP_ROOT = os.path.expanduser("~/.cache/huggingface/hub")

N_PROMPTS = 24
TOK_POSITIONS = 4           # -> n_states = 96 token states per model
BATCH_SIZE = 8
N_KAPPA_NULL = 8            # mismatched-pairing kappa nulls (W2C convention)
N_SHUFFLE_NULL = 16         # state-pairing shuffle nulls (live cosines)
N_GAUSS_DRAWS = 8           # static Gaussian-product null draws
N_INV_DRAWS = 16            # involution empirical null draws
INV_ROWS_OBS = 384          # observed neuron rows per matrix test
INV_ROWS_NULL = 128         # null neuron rows per draw
INV_TAUS = (0.3, 0.5, 0.7)  # antipodal tail thresholds
ZONE_FRAC = 0.15            # entry/exit zone fraction (W2C convention)


def check(cond, msg):
    """R4: no bare asserts anywhere; every failure raises with a message."""
    if not cond:
        raise RuntimeError("CHECK FAILED: " + str(msg))


def rng_for(tag):
    """Deterministic independent RNG stream per diagnostic tag (crc32-keyed;
    builtin hash() is salted per process and would break -I determinism)."""
    key = zlib.crc32(repr((SEED, tag)).encode("utf-8")) % (2**32)
    return np.random.default_rng(key)


# ---------------------------------------------------------------------------
# Exact special functions (pure Python, deterministic): regularized
# incomplete beta I_x(a,b) and upper incomplete gamma Q(a,x), used for the
# analytic uniform-direction cosine null and Poisson tail p-values.
# ---------------------------------------------------------------------------
def _betacf(a, b, x):
    maxit, eps, fpmin = 300, 3.0e-16, 1.0e-300
    qab, qap, qam = a + b, a + 1.0, a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < fpmin:
        d = fpmin
    d = 1.0 / d
    h = d
    for m in range(1, maxit + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < fpmin:
            d = fpmin
        c = 1.0 + aa / c
        if abs(c) < fpmin:
            c = fpmin
        d = 1.0 / d
        dele = d * c
        h *= dele
        if abs(dele - 1.0) < eps:
            break
    return h


def betainc(a, b, x):
    """Regularized incomplete beta I_x(a,b)."""
    check(0.0 <= x <= 1.0, f"betainc x out of range: {x}")
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    lbeta = (math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
             + a * math.log(x) + b * math.log(1.0 - x))
    bt = math.exp(lbeta)
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def _gser(a, x):
    """Lower incomplete gamma P(a,x) via series (x < a+1)."""
    gln = math.lgamma(a)
    ap = a
    total = 1.0 / a
    dele = total
    for _ in range(1000):
        ap += 1.0
        dele *= x / ap
        total += dele
        if abs(dele) < abs(total) * 3.0e-16:
            break
    return total * math.exp(-x + a * math.log(x) - gln)


def _gcf(a, x):
    """Upper incomplete gamma Q(a,x) via continued fraction (x >= a+1)."""
    gln = math.lgamma(a)
    b = x + 1.0 - a
    c = 1.0 / 1.0e-300
    d = 1.0 / b
    h = d
    for i in range(1, 1000):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        if abs(d) < 1.0e-300:
            d = 1.0e-300
        c = b + an / c
        if abs(c) < 1.0e-300:
            c = 1.0e-300
        d = 1.0 / d
        dele = d * c
        h *= dele
        if abs(dele - 1.0) < 3.0e-16:
            break
    return math.exp(-x + a * math.log(x) - gln) * h


def gammaincc(a, x):
    """Regularized upper incomplete gamma Q(a,x) = Gamma(a,x)/Gamma(a)."""
    check(a > 0 and x >= 0, f"gammaincc bad args a={a} x={x}")
    if x <= 0.0:
        return 1.0
    if x < a + 1.0:
        return 1.0 - _gser(a, x)
    return _gcf(a, x)


def gammainc_lower(a, x):
    """Regularized lower incomplete gamma P(a,x) = gamma(a,x)/Gamma(a)."""
    check(a > 0 and x >= 0, f"gammainc_lower bad args a={a} x={x}")
    if x <= 0.0:
        return 0.0
    if x < a + 1.0:
        return _gser(a, x)
    return 1.0 - _gcf(a, x)


def poisson_tail_pvalue(k, lam):
    """P(X >= k) for X ~ Poisson(lam). Exact identity:
    P(X >= k) = P(k, lam) (regularized LOWER incomplete gamma); sanity:
    k=1 gives 1-exp(-lam)."""
    if k <= 0:
        return 1.0
    if lam <= 0.0:
        return 0.0
    return gammainc_lower(float(k), lam)


def analytic_cos_tail(tau, d):
    """P(cos >= tau) for two independent uniform directions on S^{d-1}."""
    check(0.0 <= tau <= 1.0 and d >= 3, f"bad analytic_cos_tail args {tau} {d}")
    if tau >= 1.0:
        return 0.0
    return 0.5 * betainc(0.5 * (d - 1), 0.5, 1.0 - tau * tau)


# ---------------------------------------------------------------------------
# Prompt battery: 4 families x 6 prompts, 12 yes / 12 no, all ending
# "Answer yes or no:" (compact W2C-style battery).
# ---------------------------------------------------------------------------
def build_battery():
    bat = []

    def add(family, text, target):
        bat.append({"family": family, "text": text, "target": int(target)})

    for a, b in [(13, 24), (7, 8), (100, 23)]:
        add("parity", f"Compute {a} + {b}. Is the result odd? Answer yes or no:", 1)
    for a, b in [(10, 20), (44, 12), (9, 9)]:
        add("parity", f"Compute {a} + {b}. Is the result odd? Answer yes or no:", -1)
    neg_pos = ["The sky is not blue.", "Dogs are not loyal animals.",
               "The meeting does not start at noon."]
    neg_neg = ["The sky is blue.", "Dogs are loyal animals.",
               "The meeting starts at noon."]
    for s in neg_pos:
        add("negation", f"Sentence: '{s}' Does the sentence contain the word "
                        f"'not'? Answer yes or no:", 1)
    for s in neg_neg:
        add("negation", f"Sentence: '{s}' Does the sentence contain the word "
                        f"'not'? Answer yes or no:", -1)
    syn_subj = [("The cat chased the mouse.", "cat"), ("The chef cooked the meal.", "chef"),
                ("The dog bit the man.", "dog")]
    syn_obj = [("The cat chased the mouse.", "mouse"), ("The chef cooked the meal.", "meal"),
               ("The dog bit the man.", "man")]
    for s, w in syn_subj:
        add("syntactic", f"In the sentence '{s}' is the word '{w}' the subject of "
                         f"the sentence? Answer yes or no:", 1)
    for s, w in syn_obj:
        add("syntactic", f"In the sentence '{s}' is the word '{w}' the object of "
                         f"the sentence? Answer yes or no:", -1)
    fac_pos = [("Paris", "France"), ("Tokyo", "Japan"), ("Berlin", "Germany")]
    fac_neg = [("Lyon", "France"), ("Osaka", "Japan"), ("Munich", "Germany")]
    for c, k in fac_pos:
        add("factual", f"Is {c} the capital of {k}? Answer yes or no:", 1)
    for c, k in fac_neg:
        add("factual", f"Is {c} the capital of {k}? Answer yes or no:", -1)

    n_pos = sum(1 for e in bat if e["target"] == 1)
    check(len(bat) == N_PROMPTS, f"battery size {len(bat)} != {N_PROMPTS}")
    check(n_pos == N_PROMPTS // 2, f"battery balance {n_pos} != {N_PROMPTS//2}")
    return bat


# ---------------------------------------------------------------------------
# Model loading + sub-block hook extraction (CPU, FP32 forward, offline)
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
    """Deterministic diverse token positions within a real sequence."""
    cand = {1, t // 4, t // 2, (3 * t) // 4, t - 1}
    pos = sorted(p for p in cand if 0 <= p < t)
    if len(pos) < TOK_POSITIONS:
        extra = sorted(set(int(round(i * (t - 1) / (TOK_POSITIONS - 1)))
                           for i in range(TOK_POSITIONS)))
        pos = sorted(set(pos) | set(extra))
    check(len(pos) >= TOK_POSITIONS, f"too few sample positions for length {t}")
    return pos[:TOK_POSITIONS]


def _first_tensor(o):
    """Module output -> tensor (attention returns (out, weights) tuples)."""
    if isinstance(o, (tuple, list)):
        check(len(o) >= 1, "empty module output tuple")
        o = o[0]
    check(torch.is_tensor(o), f"module output not a tensor: {type(o)}")
    return o


def extract_subblocks(tok, mdl, texts):
    """Hook every decoder layer: h_l (pre-input-norm), Dh_attn (self_attn
    output), h_mid (pre-post-attn-norm), Dh_mlp (mlp output). Returns
    per-layer FP32 numpy clouds at TOK_POSITIONS sampled positions."""
    layers = mdl.model.layers
    n_layers = len(layers)
    d = int(mdl.config.hidden_size)
    n = len(texts)
    rec = {"h_in": [None] * n_layers, "dh_attn": [None] * n_layers,
           "h_mid": [None] * n_layers, "dh_mlp": [None] * n_layers}
    handles = []

    def mk_pre(key, idx):
        def hook(mod, args, kwargs):
            x = args[0] if len(args) >= 1 else kwargs.get("hidden_states")
            check(torch.is_tensor(x), f"pre-hook {key}{idx} got no tensor")
            rec[key][idx] = x.detach()
        return hook

    def mk_post(key, idx):
        def hook(mod, args, kwargs, out):
            rec[key][idx] = _first_tensor(out).detach()
        return hook

    for li, lay in enumerate(layers):
        handles.append(lay.input_layernorm.register_forward_pre_hook(
            mk_pre("h_in", li), with_kwargs=True))
        handles.append(lay.self_attn.register_forward_hook(
            mk_post("dh_attn", li), with_kwargs=True))
        handles.append(lay.post_attention_layernorm.register_forward_pre_hook(
            mk_pre("h_mid", li), with_kwargs=True))
        handles.append(lay.mlp.register_forward_hook(
            mk_post("dh_mlp", li), with_kwargs=True))

    n_states = n * TOK_POSITIONS
    clouds = {k: np.zeros((n_layers, n_states, d), dtype=np.float32)
              for k in rec}
    with torch.no_grad():
        for s in range(0, n, BATCH_SIZE):
            chunk = texts[s:s + BATCH_SIZE]
            enc = tok(chunk, return_tensors="pt", padding=True)
            for k in rec:
                for li in range(n_layers):
                    rec[k][li] = None
            mdl(**enc)
            for k in rec:
                check(all(rec[k][li] is not None for li in range(n_layers)),
                      f"hook capture failed for {k} in batch starting {s}")
            b = enc["input_ids"].shape[0]
            for j in range(b):
                t_real = int(enc["attention_mask"][j].sum())
                pos = sample_positions(t_real)
                check(len(pos) == TOK_POSITIONS,
                      f"prompt {s+j} gives {len(pos)} positions != {TOK_POSITIONS}")
                row0 = (s + j) * TOK_POSITIONS
                for li in range(n_layers):
                    for k in rec:
                        gathered = rec[k][li][j, pos, :].to(torch.float32).numpy()
                        clouds[k][li, row0:row0 + TOK_POSITIONS] = gathered
    for h in handles:
        h.remove()
    for k in clouds:
        check(np.isfinite(clouds[k]).all(), f"non-finite states in {k}")
    return clouds, n_layers, d


# ---------------------------------------------------------------------------
# Shared numeric helpers (FP64)
# ---------------------------------------------------------------------------
def pairwise_dists(X):
    sq = np.sum(X * X, axis=1)
    D2 = sq[:, None] + sq[None, :] - 2.0 * (X @ X.T)
    np.maximum(D2, 0.0, out=D2)
    return np.sqrt(D2)


def kappa_of_map(X0, X1, rng, n_null):
    """Yang-Poggio bi-Lipschitz kappa of the cloud map X0 -> X1 (W2C E1
    method): max/min pairwise-distance ratio + mismatched-pairing nulls."""
    n = X0.shape[0]
    iu = np.triu_indices(n, k=1)
    D0 = pairwise_dists(X0)
    D1 = pairwise_dists(X1)
    d0 = D0[iu]
    d1 = D1[iu]
    med = float(np.median(d0))
    base = d0 > 1e-9 * max(med, 1e-300)
    keep = base & (d1 > 0)
    check(int(keep.sum()) > 10, "too few valid pairs for kappa")
    r = d1[keep] / d0[keep]
    kappa = float(r.max() / r.min())
    nulls = []
    for _ in range(n_null):
        p = rng.permutation(n)
        d1n = D1[np.ix_(p, p)][iu]
        keepn = keep & (d1n > 0)
        rn = d1n[keepn] / d0[keepn]
        nulls.append(float(rn.max() / rn.min()))
    return kappa, float(np.mean(nulls)), int(keep.sum())


def radial_fraction(h, dh):
    """Radial energy fraction of update dh relative to base h (S^{d-1})."""
    norms = np.linalg.norm(h, axis=1)
    check(float(norms.min()) > 0, "zero-norm base state")
    u = h / norms[:, None]
    rad = np.sum(dh * u, axis=1)
    tot = float(np.sum(dh * dh))
    check(tot > 0, "zero update")
    return float(np.sum(rad * rad) / tot), rad, u


def mean_cos(A, B):
    na = np.linalg.norm(A, axis=1)
    nb = np.linalg.norm(B, axis=1)
    check(float(na.min()) > 0 and float(nb.min()) > 0, "zero-norm vector in cos")
    return np.sum(A * B, axis=1) / (na * nb)


def effective_rank(X):
    """Participation ratio (sum s)^2 / sum s^2 of centered singular values,
    computed exactly from the eigenvalues of the n x n Gram matrix
    (s_i = sqrt(lambda_i)); identical to the SVD spectrum, O(n^2 d)."""
    Xc = X - X.mean(axis=0, keepdims=True)
    G = Xc @ Xc.T
    G = 0.5 * (G + G.T)
    lam = np.linalg.eigvalsh(G)
    np.maximum(lam, 0.0, out=lam)
    sv = np.sqrt(lam)
    s1 = float(np.sum(sv))
    s2 = float(np.sum(sv * sv))
    check(s2 > 0, "zero singular spectrum")
    return (s1 * s1) / s2


def zone_bounds(n_layers):
    n_zone = max(2, int(round(ZONE_FRAC * n_layers)))
    return n_zone, n_layers - n_zone  # entry [0,n_zone), exit [n_exit,L)


def zone_mean(values, n_layers):
    """values: per-layer list. Returns entry/mid/exit means."""
    nz, nex = zone_bounds(n_layers)
    arr = np.asarray(values, dtype=np.float64)
    check(arr.shape[0] == n_layers, "zone_mean length mismatch")
    return {
        "entry": float(arr[:nz].mean()),
        "mid": float(arr[nz:nex].mean()),
        "exit": float(arr[nex:].mean()),
    }


# ---------------------------------------------------------------------------
# Probe A — Attn vs MLP division of labor (per layer, token-state cloud)
# ---------------------------------------------------------------------------
def probe_a(clouds64, n_layers, d, tag):
    """clouds64: FP64 clouds (converted once in main)."""
    rng = rng_for(("probeA", tag))
    H = clouds64["h_in"]
    A = clouds64["dh_attn"]
    HM = clouds64["h_mid"]
    M = clouds64["dh_mlp"]
    per_layer = []
    for li in range(n_layers):
        h, da, hm, dm = H[li], A[li], HM[li], M[li]
        h_next = hm + dm
        rad_a, rad_coeff_a, u = radial_fraction(h, da)
        rad_m, rad_coeff_m, _ = radial_fraction(hm, dm)
        rad_full, _, _ = radial_fraction(h, h_next - h)
        # mlp radial coefficient measured against h_l (cancellation analysis)
        rad_coeff_m_vs_hl = np.sum(dm * u, axis=1)
        kap_a, kap_a_null, npairs_a = kappa_of_map(h, h + da, rng, N_KAPPA_NULL)
        kap_m, kap_m_null, npairs_m = kappa_of_map(hm, h_next, rng, N_KAPPA_NULL)
        cos_am = mean_cos(da, dm)
        # shuffle null: break the attn<->mlp state pairing
        null_cos = []
        for _ in range(N_SHUFFLE_NULL):
            p = rng.permutation(da.shape[0])
            null_cos.append(float(np.mean(mean_cos(da, dm[p]))))
        null_cos = np.asarray(null_cos)
        # matched Gaussian random-direction null for cos(Dh_attn, .)
        G = rng.standard_normal(dm.shape)
        G *= (np.linalg.norm(dm, axis=1) /
              np.linalg.norm(G, axis=1))[:, None]
        cos_gauss = float(np.mean(mean_cos(da, G)))
        # radial cancellation between attn and mlp (both vs h_l direction u)
        rc_a = rad_coeff_a
        rc_m = rad_coeff_m_vs_hl
        sd_a = float(rc_a.std())
        sd_m = float(rc_m.std())
        if sd_a > 0 and sd_m > 0:
            cancel_corr = float(np.mean((rc_a - rc_a.mean()) *
                                        (rc_m - rc_m.mean())) / (sd_a * sd_m))
        else:
            cancel_corr = 0.0
        norm_growth = float(np.mean(np.linalg.norm(h_next, axis=1) /
                                    np.linalg.norm(h, axis=1)))
        per_layer.append({
            "layer": li,
            "radial_frac_attn": rad_a,
            "angular_frac_attn": 1.0 - rad_a,
            "radial_frac_mlp": rad_m,
            "angular_frac_mlp": 1.0 - rad_m,
            "radial_frac_full_transition": rad_full,
            "angular_frac_full_transition": 1.0 - rad_full,
            "kappa_attn": kap_a,
            "kappa_attn_null_mean": kap_a_null,
            "kappa_mlp": kap_m,
            "kappa_mlp_null_mean": kap_m_null,
            "n_pairs_attn": npairs_a,
            "n_pairs_mlp": npairs_m,
            "cos_attn_mlp_mean": float(np.mean(cos_am)),
            "cos_attn_mlp_std": float(np.std(cos_am)),
            "cos_shuffle_null_mean": float(null_cos.mean()),
            "cos_shuffle_null_std": float(null_cos.std()),
            "cos_z_vs_shuffle": float((np.mean(cos_am) - null_cos.mean()) /
                                      max(null_cos.std(), 1e-12)),
            "cos_gauss_null_mean": cos_gauss,
            "rad_coeff_attn_mean": float(np.mean(rad_coeff_a)),
            "rad_coeff_mlp_vs_hl_mean": float(np.mean(rad_coeff_m_vs_hl)),
            "radial_cancel_corr": cancel_corr,
            "norm_growth": norm_growth,
            "eff_rank_attn": effective_rank(da),
            "eff_rank_mlp": effective_rank(dm),
        })
    summary = {
        "radial_frac_attn": zone_mean([r["radial_frac_attn"] for r in per_layer], n_layers),
        "radial_frac_mlp": zone_mean([r["radial_frac_mlp"] for r in per_layer], n_layers),
        "radial_frac_full_transition": zone_mean([r["radial_frac_full_transition"] for r in per_layer], n_layers),
        "kappa_attn": zone_mean([r["kappa_attn"] for r in per_layer], n_layers),
        "kappa_mlp": zone_mean([r["kappa_mlp"] for r in per_layer], n_layers),
        "cos_attn_mlp_mean": zone_mean([r["cos_attn_mlp_mean"] for r in per_layer], n_layers),
        "cos_z_vs_shuffle": zone_mean([r["cos_z_vs_shuffle"] for r in per_layer], n_layers),
        "radial_cancel_corr": zone_mean([r["radial_cancel_corr"] for r in per_layer], n_layers),
        "norm_growth": zone_mean([r["norm_growth"] for r in per_layer], n_layers),
        "eff_rank_attn": zone_mean([r["eff_rank_attn"] for r in per_layer], n_layers),
        "eff_rank_mlp": zone_mean([r["eff_rank_mlp"] for r in per_layer], n_layers),
    }
    return {"per_layer": per_layer, "zone_summary": summary}


# ---------------------------------------------------------------------------
# Probe B static — Cartan decomposition of W_O W_V circuits
# ---------------------------------------------------------------------------
def _skew_from_traces(norm2, tr_m2):
    """Standard skew fraction ||M-M^T||^2/(4||M||^2) and the prompt-literal
    formula ||M-M^T||^2/(2||M||^2) (= 2x standard). Random iid Gaussian ->
    0.5 standard; pure so(d) -> 1; pure sym(d) -> 0."""
    check(norm2 > 0, "zero Frobenius norm in skew computation")
    ratio = tr_m2 / norm2
    skew_std = 0.5 * (1.0 - ratio)
    return skew_std, 2.0 * skew_std


def _head_ov_traces(V, O):
    """V: (hd,d) v_proj slice, O: (d,hd) o_proj slice (torch FP32).
    Returns (||M||_F^2, tr(M^2)) for M = O V via exact hd x hd identities."""
    A = V @ V.T                      # hd x hd
    B = O.T @ O                      # hd x hd
    Q = V @ O                        # hd x hd
    Af = A.to(torch.float64).numpy()
    Bf = B.to(torch.float64).numpy()
    Qf = Q.to(torch.float64).numpy()
    norm2 = float(np.sum(Af * Bf.T))   # tr(A B)
    tr_m2 = float(np.sum(Qf * Qf.T))    # tr(Q^2)
    return norm2, tr_m2


def probe_b_static(mdl, n_layers, d, tag):
    cfg = mdl.config
    n_heads = int(cfg.num_attention_heads)
    n_kv = int(cfg.num_key_value_heads)
    hd = int(getattr(cfg, "head_dim", d // n_heads))
    check(n_heads % n_kv == 0, "GQA group divisibility failed")
    grp = n_heads // n_kv
    rng = rng_for(("probeB_static", tag))
    null_layers = sorted(set([0, n_layers // 4, n_layers // 2,
                              (3 * n_layers) // 4, n_layers - 1]))
    null_heads = sorted(set([0, 1, n_heads // 2, n_heads - 1]))
    per_layer = []
    null_gauss_records = []   # (layer, head, skew_std) matched Gaussian-product
    null_mismatch_records = []  # (layer, head, skew_std) mismatched kv pairing
    with torch.no_grad():
        for li in range(n_layers):
            attn = mdl.model.layers[li].self_attn
            v_w = attn.v_proj.weight.detach()   # (n_kv*hd, d)
            o_w = attn.o_proj.weight.detach()   # (d, n_heads*hd)
            check(v_w.shape[0] == n_kv * hd and o_w.shape[1] == n_heads * hd,
                  f"layer {li}: unexpected proj shapes {v_w.shape} {o_w.shape}")
            head_skew_std = []
            head_skew_prompt = []
            for h in range(n_heads):
                g = h // grp
                V = v_w[g * hd:(g + 1) * hd, :]
                O = o_w[:, h * hd:(h + 1) * hd]
                norm2, tr_m2 = _head_ov_traces(V, O)
                s_std, s_prompt = _skew_from_traces(norm2, tr_m2)
                head_skew_std.append(s_std)
                head_skew_prompt.append(s_prompt)
                if li in null_layers and h in null_heads:
                    # matched Gaussian-product null
                    for _ in range(N_GAUSS_DRAWS):
                        Vg = torch.from_numpy(rng.standard_normal(V.shape).astype(np.float32))
                        Og = torch.from_numpy(rng.standard_normal(O.shape).astype(np.float32))
                        Vg *= float(torch.norm(V) / torch.norm(Vg))
                        Og *= float(torch.norm(O) / torch.norm(Og))
                        n2, t2 = _head_ov_traces(Vg, Og)
                        gs, _ = _skew_from_traces(n2, t2)
                        null_gauss_records.append((li, h, gs))
                    # mismatched kv-group pairing null (real marginals)
                    g2 = (g + 1) % n_kv
                    V2 = v_w[g2 * hd:(g2 + 1) * hd, :]
                    n2, t2 = _head_ov_traces(V2, O)
                    ms, _ = _skew_from_traces(n2, t2)
                    null_mismatch_records.append((li, h, ms))
            # summed operator M_l = sum_h O_h V_{g(h)} = sum_g Osum_g V_g
            Osum = o_w.view(d, n_kv, grp, hd).sum(dim=2)  # (d, n_kv, hd)
            M = torch.zeros(d, d, dtype=torch.float32)
            for g in range(n_kv):
                M += Osum[:, g, :] @ v_w[g * hd:(g + 1) * hd, :]
            Mf = M.to(torch.float64).numpy()
            norm2_sum = float(np.sum(Mf * Mf))
            tr_m2_sum = float(np.sum(Mf * Mf.T))
            s_std_sum, s_prompt_sum = _skew_from_traces(norm2_sum, tr_m2_sum)
            per_layer.append({
                "layer": li,
                "skew_head_mean_std": float(np.mean(head_skew_std)),
                "skew_head_min_std": float(np.min(head_skew_std)),
                "skew_head_max_std": float(np.max(head_skew_std)),
                "skew_head_mean_promptform": float(np.mean(head_skew_prompt)),
                "skew_sum_std": s_std_sum,
                "skew_sum_promptform": s_prompt_sum,
                "ov_fro_norm_sum": math.sqrt(norm2_sum),
            })
    null_gauss = np.asarray([r[2] for r in null_gauss_records], dtype=np.float64)
    null_mism = np.asarray([r[2] for r in null_mismatch_records], dtype=np.float64)
    check(null_gauss.size > 0 and null_mism.size > 0, "empty static nulls")
    summary = {
        "skew_head_mean_std": zone_mean([r["skew_head_mean_std"] for r in per_layer], n_layers),
        "skew_sum_std": zone_mean([r["skew_sum_std"] for r in per_layer], n_layers),
        "null_gauss_mean_std": float(null_gauss.mean()),
        "null_gauss_std": float(null_gauss.std()),
        "null_gauss_n": int(null_gauss.size),
        "null_mismatch_mean_std": float(null_mism.mean()),
        "null_mismatch_std": float(null_mism.std()),
        "null_mismatch_n": int(null_mism.size),
        "normalization_note": ("skew_*_std = ||M-M^T||_F^2/(4||M||_F^2): iid "
                               "Gaussian -> 0.5, pure so(d) -> 1, pure sym(d) -> 0; "
                               "skew_*_promptform = ||M-M^T||_F^2/(2||M||_F^2) = 2x "
                               "std (the literal W3-A prompt formula)"),
    }
    return {"per_layer": per_layer, "zone_summary": summary,
            "n_heads": n_heads, "n_kv": n_kv, "head_dim": hd}


# ---------------------------------------------------------------------------
# Probe B live — empirical tangent projections vs random-direction null
# ---------------------------------------------------------------------------
def probe_b_live(clouds64, n_layers, d, tag):
    """clouds64: FP64 clouds (converted once in main)."""
    rng = rng_for(("probeB_live", tag))
    H = clouds64["h_in"]
    A = clouds64["dh_attn"]
    HM = clouds64["h_mid"]
    M = clouds64["dh_mlp"]
    inv_sqrt_d = 1.0 / math.sqrt(d)
    per_layer = []
    for li in range(n_layers):
        h, da, hm, dm = H[li], A[li], HM[li], M[li]
        c_ha = mean_cos(h, da)
        c_hm = mean_cos(h, dm)
        c_hmm = mean_cos(hm, dm)
        # shuffle nulls: pair h_l[i] with Dh from a different state
        null_ha, null_hm = [], []
        for _ in range(N_SHUFFLE_NULL):
            p = rng.permutation(h.shape[0])
            null_ha.append(float(np.mean(np.abs(mean_cos(h, da[p])))))
            null_hm.append(float(np.mean(np.abs(mean_cos(h, dm[p])))))
        per_layer.append({
            "layer": li,
            "cos_h_dhattn_mean": float(np.mean(c_ha)),
            "cos_h_dhattn_meanabs": float(np.mean(np.abs(c_ha))),
            "cos_h_dhattn_meansq": float(np.mean(c_ha * c_ha)),
            "cos_h_dhmlp_mean": float(np.mean(c_hm)),
            "cos_h_dhmlp_meanabs": float(np.mean(np.abs(c_hm))),
            "cos_h_dhmlp_meansq": float(np.mean(c_hm * c_hm)),
            "cos_hmid_dhmlp_meanabs": float(np.mean(np.abs(c_hmm))),
            "shuffle_null_meanabs_attn": float(np.mean(null_ha)),
            "shuffle_null_meanabs_mlp": float(np.mean(null_hm)),
            "inv_sqrt_d": inv_sqrt_d,
            "random_dir_meanabs_theory": math.sqrt(2.0 / (math.pi * d)),
            "tangent_ratio_attn": float(np.mean(np.abs(c_ha)) /
                                        max(float(np.mean(null_ha)), 1e-12)),
            "tangent_ratio_mlp": float(np.mean(np.abs(c_hm)) /
                                       max(float(np.mean(null_hm)), 1e-12)),
        })
    summary = {
        "cos_h_dhattn_meanabs": zone_mean([r["cos_h_dhattn_meanabs"] for r in per_layer], n_layers),
        "cos_h_dhattn_meansq": zone_mean([r["cos_h_dhattn_meansq"] for r in per_layer], n_layers),
        "cos_h_dhmlp_meanabs": zone_mean([r["cos_h_dhmlp_meanabs"] for r in per_layer], n_layers),
        "cos_h_dhmlp_meansq": zone_mean([r["cos_h_dhmlp_meansq"] for r in per_layer], n_layers),
        "cos_hmid_dhmlp_meanabs": zone_mean([r["cos_hmid_dhmlp_meanabs"] for r in per_layer], n_layers),
        "tangent_ratio_attn": zone_mean([r["tangent_ratio_attn"] for r in per_layer], n_layers),
        "tangent_ratio_mlp": zone_mean([r["tangent_ratio_mlp"] for r in per_layer], n_layers),
        "shuffle_null_meanabs_attn": zone_mean([r["shuffle_null_meanabs_attn"] for r in per_layer], n_layers),
        "inv_sqrt_d": inv_sqrt_d,
    }
    return {"per_layer": per_layer, "zone_summary": summary}


# ---------------------------------------------------------------------------
# Probe C(b) — weird-silicon Z/2 involution / antipodal pairing test on MLP
# ---------------------------------------------------------------------------
def _row_tail_stats(C, taus):
    """C: (n,n) cosine matrix. Returns off-diagonal tail rates for the
    antipodal matrix A=-C and the positive control C, plus max antipodal."""
    n = C.shape[0]
    iu = np.triu_indices(n, k=1)
    c = C[iu]
    a = -c
    out = {"n_pairs": int(c.size), "max_antipodal": float(a.max()),
           "max_positive": float(c.max())}
    for tau in taus:
        out[f"antipodal_rate_{tau}"] = float(np.mean(a >= tau))
        out[f"positive_rate_{tau}"] = float(np.mean(c >= tau))
    # mutual nearest-antipodal pairs at tau=0.9
    A = -C
    np.fill_diagonal(A, -np.inf)
    partner = np.argmax(A, axis=1)
    thr = 0.9
    mutual = 0
    for i in range(n):
        j = int(partner[i])
        if partner[j] == i and A[i, j] >= thr and i < j:
            mutual += 1
    out["mutual_antipodal_pairs_0.9"] = int(mutual)
    return out


def _null_cos_matrix(W_rows, rng, kind, d):
    """kind in {'gauss','colperm'}: null cosine matrix for W_rows (m,d)."""
    m = W_rows.shape[0]
    if kind == "gauss":
        G = rng.standard_normal((m, d))
    else:
        G = np.take_along_axis(W_rows, np.argsort(rng.standard_normal((m, d)), axis=1), axis=1)
    Gn = G / np.linalg.norm(G, axis=1, keepdims=True)
    return Gn @ Gn.T


def probe_c_involution(mdl, n_layers, d, tag):
    rng = rng_for(("probeC_involution", tag))
    layers = sorted(set([0, n_layers // 2, n_layers - 1]))
    tests = []
    with torch.no_grad():
        for li in layers:
            mlp = mdl.model.layers[li].mlp
            mats = [("gate_proj", mlp.gate_proj.weight.detach()),
                    ("up_proj", mlp.up_proj.weight.detach()),
                    ("down_proj_T", mlp.down_proj.weight.detach().T)]
            for name, W in mats:
                W = W.to(torch.float32)
                check(W.shape[1] == d, f"{name} layer {li}: row width {W.shape[1]} != d {d}")
                n_rows = W.shape[0]
                idx = np.unique(np.linspace(0, n_rows - 1, INV_ROWS_OBS).round().astype(np.int64))
                check(idx.size >= 32, f"too few rows sampled for {name} L{li}")
                Wsub = W[idx].numpy().astype(np.float64)
                Wn = Wsub / np.linalg.norm(Wsub, axis=1, keepdims=True)
                C = Wn @ Wn.T
                obs = _row_tail_stats(C, INV_TAUS)
                # empirical nulls on a deterministic 128-row subset
                nsub = min(INV_ROWS_NULL, idx.size)
                Wn_sub = Wn[:nsub]
                null_rates = {kind: {f"antipodal_rate_{t}": [] for t in INV_TAUS} for kind in ("gauss", "colperm")}
                null_mutual = {kind: [] for kind in ("gauss", "colperm")}
                null_max = {kind: [] for kind in ("gauss", "colperm")}
                for kind in ("gauss", "colperm"):
                    for _ in range(N_INV_DRAWS):
                        Cn = _null_cos_matrix(Wn_sub, rng, kind, d)
                        st = _row_tail_stats(Cn, INV_TAUS)
                        for t in INV_TAUS:
                            null_rates[kind][f"antipodal_rate_{t}"].append(st[f"antipodal_rate_{t}"])
                        null_mutual[kind].append(st["mutual_antipodal_pairs_0.9"])
                        null_max[kind].append(st["max_antipodal"])
                rec = {"layer": li, "matrix": name, "n_rows_obs": int(idx.size),
                       "d": d, "observed": obs, "nulls": {}}
                for kind in ("gauss", "colperm"):
                    krec = {"max_antipodal_mean": float(np.mean(null_max[kind])),
                            "mutual_pairs_mean": float(np.mean(null_mutual[kind])),
                            "mutual_pairs_max": float(np.max(null_mutual[kind]))}
                    for t in INV_TAUS:
                        key = f"antipodal_rate_{t}"
                        rates = np.asarray(null_rates[kind][key])
                        krec[key + "_null_mean"] = float(rates.mean())
                        # analytic uniform-direction null + exact Poisson p
                        p_an = analytic_cos_tail(t, d)
                        lam = obs["n_pairs"] * p_an
                        krec[f"analytic_null_rate_{t}"] = p_an
                        krec[f"poisson_lambda_{t}"] = lam
                        krec[f"p_value_analytic_{t}"] = poisson_tail_pvalue(
                            int(round(obs[key] * obs["n_pairs"])), lam)
                        krec[f"rate_excess_vs_empnull_{t}"] = float(
                            obs[key] - rates.mean())
                    rec["nulls"][kind] = krec
                tests.append(rec)
    return {"tests": tests, "layers_tested": layers,
            "taus": list(INV_TAUS), "n_null_draws": N_INV_DRAWS,
            "rows_obs": INV_ROWS_OBS, "rows_null": INV_ROWS_NULL}


# ---------------------------------------------------------------------------
# Pre-registered hypothesis discriminator (H_Lie vs H_Geometry vs hybrid)
# ---------------------------------------------------------------------------
def judge_model(pa, pb_static, pb_live, n_layers):
    zs = pb_static["zone_summary"]
    zl = pb_live["zone_summary"]
    za = pa["zone_summary"]
    mid_skew = zs["skew_head_mean_std"]["mid"]
    null_mean = zs["null_gauss_mean_std"]
    null_std = max(zs["null_gauss_std"], 1e-12)
    z_null = (mid_skew - null_mean) / null_std
    gate_max = max(zs["skew_head_mean_std"]["entry"],
                   zs["skew_head_mean_std"]["exit"])
    h_lie = bool(mid_skew > 0.5 + 3.0 * null_std and z_null > 3.0
                 and mid_skew - gate_max > 0.05)
    tan_attn = zl["tangent_ratio_attn"]["mid"]
    tan_mlp = zl["tangent_ratio_mlp"]["mid"]
    cancel = za["radial_cancel_corr"]["mid"]
    skew_near_null = bool(abs(mid_skew - null_mean) <= 3.0 * null_std
                          or mid_skew <= 0.5 + 3.0 * null_std)
    h_geom = bool(skew_near_null and tan_attn < 0.5 and tan_mlp < 0.5
                  and cancel < -0.2)
    # --- post-hoc component diagnostics (NOT pre-registered; added after
    # seeing that the strict tangent criterion misfires: updates align WITH
    # h, they are not tangent). Tests the prompt's H_Geometry mechanisms
    # component-wise: high-dimensional concentration, Attn/Mlp h^T-Dh
    # cancellation, residual norm growth. Labeled post-hoc everywhere. ---
    mid_meansq_attn = zl["cos_h_dhattn_meansq"]["mid"]
    mid_rad_attn = za["radial_frac_attn"]["mid"]
    mid_rad_full = za["radial_frac_full_transition"]["mid"]
    mid_cos_am_z = za["cos_z_vs_shuffle"]["mid"]
    mid_norm_growth = za["norm_growth"]["mid"]
    inv_sqrt_d = zl["inv_sqrt_d"]
    comp = {
        "alignment_above_random": bool(zl["cos_h_dhattn_meanabs"]["mid"]
                                       > 3.0 * inv_sqrt_d),
        "alignment_meanabs_over_inv_sqrt_d":
            float(zl["cos_h_dhattn_meanabs"]["mid"] / inv_sqrt_d),
        "concentration_consistent": bool(
            0.5 * mid_meansq_attn <= mid_rad_attn <= 2.0 * mid_meansq_attn),
        "mid_meansq_cos_h_dhattn": mid_meansq_attn,
        "mid_radial_frac_attn": mid_rad_attn,
        "mid_radial_frac_full_transition": mid_rad_full,
        "cancellation_present": bool(cancel < -0.2 and mid_cos_am_z < -3.0),
        "mid_cos_attn_mlp_z": mid_cos_am_z,
        "norm_growth_present": bool(mid_norm_growth > 1.05),
        "mid_norm_growth": mid_norm_growth,
    }
    comp["H_Geometry_components_supported"] = bool(
        comp["alignment_above_random"] and comp["concentration_consistent"]
        and comp["cancellation_present"] and comp["norm_growth_present"])
    return {
        "mid_skew_head_mean_std": mid_skew,
        "entry_skew_head_mean_std": zs["skew_head_mean_std"]["entry"],
        "exit_skew_head_mean_std": zs["skew_head_mean_std"]["exit"],
        "mid_skew_sum_std": zs["skew_sum_std"]["mid"],
        "null_gauss_mean_std": null_mean,
        "null_gauss_std": zs["null_gauss_std"],
        "null_mismatch_mean_std": zs["null_mismatch_mean_std"],
        "z_skew_vs_gauss_null": z_null,
        "mid_tangent_ratio_attn": tan_attn,
        "mid_tangent_ratio_mlp": tan_mlp,
        "mid_radial_cancel_corr": cancel,
        "mid_cos_attn_mlp": za["cos_attn_mlp_mean"]["mid"],
        "entry_cos_attn_mlp": za["cos_attn_mlp_mean"]["entry"],
        "exit_cos_attn_mlp": za["cos_attn_mlp_mean"]["exit"],
        "H_Lie_supported": h_lie,
        "H_Geometry_supported": h_geom,
        "verdict": ("hybrid" if (h_lie and h_geom) else
                    "H_Lie" if h_lie else
                    "H_Geometry" if h_geom else "neither"),
        "posthoc_components": comp,
    }


# ---------------------------------------------------------------------------
# Probe C(a) — Base vs Instruct delta table
# ---------------------------------------------------------------------------
def base_vs_instruct(res_base, res_instruct):
    keys = ["radial_frac_attn", "radial_frac_mlp", "kappa_attn", "kappa_mlp",
            "cos_attn_mlp_mean", "radial_cancel_corr", "norm_growth",
            "eff_rank_attn", "eff_rank_mlp"]
    pb_keys = ["skew_head_mean_std", "skew_sum_std"]
    pl_keys = ["cos_h_dhattn_meanabs", "cos_h_dhmlp_meanabs",
               "tangent_ratio_attn", "tangent_ratio_mlp"]
    deltas = {}
    for k in keys:
        a = np.asarray([r[k] for r in res_base["probeA"]["per_layer"]])
        b = np.asarray([r[k] for r in res_instruct["probeA"]["per_layer"]])
        check(a.shape == b.shape, f"layer count mismatch for {k}")
        deltas[f"probeA.{k}"] = {"mean_abs_delta": float(np.mean(np.abs(a - b))),
                                 "mean_delta": float(np.mean(b - a)),
                                 "max_abs_delta": float(np.max(np.abs(a - b)))}
    for k in pb_keys:
        a = np.asarray([r[k] for r in res_base["probeB_static"]["per_layer"]])
        b = np.asarray([r[k] for r in res_instruct["probeB_static"]["per_layer"]])
        deltas[f"probeB_static.{k}"] = {"mean_abs_delta": float(np.mean(np.abs(a - b))),
                                        "mean_delta": float(np.mean(b - a)),
                                        "max_abs_delta": float(np.max(np.abs(a - b)))}
    for k in pl_keys:
        a = np.asarray([r[k] for r in res_base["probeB_live"]["per_layer"]])
        b = np.asarray([r[k] for r in res_instruct["probeB_live"]["per_layer"]])
        deltas[f"probeB_live.{k}"] = {"mean_abs_delta": float(np.mean(np.abs(a - b))),
                                      "mean_delta": float(np.mean(b - a)),
                                      "max_abs_delta": float(np.max(np.abs(a - b)))}
    ranking = sorted(deltas.items(), key=lambda kv: -kv[1]["mean_abs_delta"])
    return {"pair": ["qwen15", "qwen15i"], "deltas": deltas,
            "top_movers_by_mean_abs_delta": [k for k, _ in ranking[:5]],
            "note": "positive mean_delta = Instruct > Base"}


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main():
    t_start = time.time()
    torch.set_num_threads(max(1, min(8, os.cpu_count() or 1)))
    torch.manual_seed(SEED)
    np.random.seed(SEED)
    warnings.filterwarnings("error")  # R4: surface any warning as an error

    bat = build_battery()
    texts = [e["text"] for e in bat]

    specs = [
        ("qwen05", snapshot_path("Qwen/Qwen2.5-0.5B"), False,
         "Qwen2.5-0.5B (Alibaba; GQA+SwiGLU+RoPE; AdamW; BASE)"),
        ("smollm2", snapshot_path("HuggingFaceTB/SmolLM2-360M"), False,
         "SmolLM2-360M (HuggingFaceTB; Llama-style GQA; AdamW; BASE)"),
        ("qwen15", snapshot_path("Qwen/Qwen2.5-1.5B"), False,
         "Qwen2.5-1.5B (Alibaba; GQA+SwiGLU+RoPE; AdamW; BASE)"),
        ("qwen15i", snapshot_path("Qwen/Qwen2.5-1.5B-Instruct"), False,
         "Qwen2.5-1.5B-Instruct (same arch; SFT post-training)"),
    ]

    results = {
        "meta": {
            "track": "LPI-207-W3A",
            "seed": SEED,
            "torch_version": torch.__version__,
            "numpy_version": np.__version__,
            "python": sys.version.split()[0],
            "debug_flag": bool(__debug__),
            "battery": bat,
            "n_prompts": N_PROMPTS,
            "tok_positions_per_prompt": TOK_POSITIONS,
            "n_states": N_PROMPTS * TOK_POSITIONS,
            "n_kappa_null": N_KAPPA_NULL,
            "n_shuffle_null": N_SHUFFLE_NULL,
            "n_gauss_draws": N_GAUSS_DRAWS,
            "n_inv_draws": N_INV_DRAWS,
            "inv_rows_obs": INV_ROWS_OBS,
            "inv_rows_null": INV_ROWS_NULL,
            "inv_taus": list(INV_TAUS),
            "zone_frac": ZONE_FRAC,
            "device": "cpu",
            "offline": True,
            "hone_exclusion": ("Hone-0-v2-600Cell-Muon-125M excluded: custom "
                               "fused _HoneV2Block has no separable "
                               "self_attn/mlp submodules and uses "
                               "Packed600CellLinear quantized linears, so "
                               "sub-block hooks and W_O W_V extraction are "
                               "not cleanly defined (W2C covered it at "
                               "whole-block level)"),
            "skew_normalization_note": ("standard skew fraction "
                                        "||M-M^T||^2/(4||M||^2): Gaussian->0.5, "
                                        "so(d)->1, sym(d)->0; prompt-literal "
                                        "formula ||M-M^T||^2/(2||M||^2) = 2x"),
        },
        "models": {},
        "probeC_base_vs_instruct": {},
        "verdicts": {},
    }

    for name, path, trc, family in specs:
        check(os.path.isdir(path), f"missing local model dir: {path}")
        t0 = time.time()
        tok, mdl = load_hf(path, trc)
        clouds, n_layers, d = extract_subblocks(tok, mdl, texts)
        clouds64 = {k: v.astype(np.float64) for k, v in clouds.items()}
        del clouds
        load_s = time.time() - t0
        n_states = clouds64["h_in"].shape[1]
        check(n_states == N_PROMPTS * TOK_POSITIONS,
              f"{name}: state count {n_states} mismatch")
        print(f"[extract] {name}: L={n_layers} d={d} states={n_states} "
              f"{load_s:.1f}s", flush=True)

        t1 = time.time()
        pa = probe_a(clouds64, n_layers, d, name)
        pa_s = time.time() - t1
        t2 = time.time()
        pbs = probe_b_static(mdl, n_layers, d, name)
        pbs_s = time.time() - t2
        t3 = time.time()
        pbl = probe_b_live(clouds64, n_layers, d, name)
        pbl_s = time.time() - t3
        t4 = time.time()
        pci = probe_c_involution(mdl, n_layers, d, name)
        pci_s = time.time() - t4

        cfg = mdl.config
        results["models"][name] = {
            "path": path,
            "family": family,
            "n_layers": n_layers,
            "hidden_size": d,
            "n_heads": int(cfg.num_attention_heads),
            "n_kv_heads": int(cfg.num_key_value_heads),
            "head_dim": int(getattr(cfg, "head_dim",
                                    d // int(cfg.num_attention_heads))),
            "intermediate_size": int(cfg.intermediate_size),
            "probeA": pa,
            "probeB_static": pbs,
            "probeB_live": pbl,
            "probeC_involution": pci,
            "load_extract_seconds": round(load_s, 2),
            "probeA_seconds": round(pa_s, 2),
            "probeB_static_seconds": round(pbs_s, 2),
            "probeB_live_seconds": round(pbl_s, 2),
            "probeC_involution_seconds": round(pci_s, 2),
        }
        results["verdicts"][name] = judge_model(pa, pbs, pbl, n_layers)
        print(f"[probes] {name}: A={pa_s:.1f}s Bstatic={pbs_s:.1f}s "
              f"Blive={pbl_s:.1f}s Cinv={pci_s:.1f}s "
              f"verdict={results['verdicts'][name]['verdict']}", flush=True)
        del mdl, tok, clouds64
        import gc
        gc.collect()

    results["probeC_base_vs_instruct"] = base_vs_instruct(
        results["models"]["qwen15"], results["models"]["qwen15i"])

    # cross-model verdict tally (pre-registered rules applied per model)
    verdicts = results["verdicts"]
    n_lie = sum(1 for v in verdicts.values() if v["H_Lie_supported"])
    n_geom = sum(1 for v in verdicts.values() if v["H_Geometry_supported"])
    results["verdicts"]["_tally"] = {
        "n_models": len(specs),
        "n_H_Lie_supported": n_lie,
        "n_H_Geometry_supported": n_geom,
        "per_model": {k: v["verdict"] for k, v in verdicts.items()},
    }

    results["meta"]["total_seconds"] = round(time.time() - t_start, 2)
    with open(RESULTS_PATH, "w") as f:
        json.dump(results, f, indent=1)
    print(f"[done] wrote {RESULTS_PATH} in "
          f"{results['meta']['total_seconds']}s", flush=True)


if __name__ == "__main__":
    main()
