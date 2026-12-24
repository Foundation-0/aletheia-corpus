"""CPU-verified FFN partition builder, context branch, matched nulls, and Holm stats.

Track B (LPI-328b Crystalline-Context-1.5B):
  - Protected full-width FP32-residual layers: {0, 26, 27}
  - Compact layers L1..L25: 8,960 = 35 x 256 -> 24 x 256 core (6,144) + 1 x 256
    context branch (256) = 6,400 = 50 x 128 (zero padding!), 10 x 256 (2,560) pruned.
  - Exact deleted projection params: 25 * 3 * 1536 * 2560 = 294,912,000.
  - Matched context nulls: (i) memoryless current-z gate, (ii) swapped-history fit-only.
  - V5 peel anti-aliasing: Thue-Morse parity schedule for paired GPU timing.
Zero bare assertions; pure Python stdlib core with optional PyTorch tensor helpers.
"""
from fractions import Fraction as Q
import math
import random

LAYERS = 28
PROTECTED = (0, 26, 27)
COMPACT_LAYERS = tuple(l for l in range(LAYERS) if l not in PROTECTED)
D_MODEL = 1536
D_FF = 8960
BLOCK_W = 256
N_BLOCKS = 35
CORE_BLOCKS = 24
CTX_BLOCKS = 1
KEPT_BLOCKS = CORE_BLOCKS + CTX_BLOCKS
PRUNED_BLOCKS = N_BLOCKS - KEPT_BLOCKS
CORE_W = CORE_BLOCKS * BLOCK_W
CTX_W = CTX_BLOCKS * BLOCK_W
KEPT_W = KEPT_BLOCKS * BLOCK_W
PRUNED_W = PRUNED_BLOCKS * BLOCK_W
GROUP_W = 128
RANK_R = 32
EMA_DECAY = Q(7, 8)
EMA_INPUT = Q(1, 8)
SEED = 328
TOTAL_PROJ_PARAMS = 1310195712
DELETED_PROJ_PARAMS = len(COMPACT_LAYERS) * 3 * D_MODEL * PRUNED_W
RETAINED_PROJ_PARAMS = TOTAL_PROJ_PARAMS - DELETED_PROJ_PARAMS
GATE_PARAMS_PER_LAYER = 2 * RANK_R * CTX_W + KEPT_W


class SpecError(ValueError):
    pass


def require(cond, msg):
    if not cond:
        raise SpecError(msg)


def verify_geometry():
    """Certify exact zero-padding divisibility and exact pruned parameter accounting."""
    require(D_FF == N_BLOCKS * BLOCK_W, "D_FF not 35x256")
    require(KEPT_W == KEPT_BLOCKS * BLOCK_W == 6400, "kept width mismatch")
    require(CORE_W % GROUP_W == 0 and CTX_W % GROUP_W == 0, "group-128 padding mismatch")
    require(KEPT_W % GROUP_W == 0, "kept group-128 padding mismatch")
    require(len(PROTECTED) == 3 and len(COMPACT_LAYERS) == 25, "protected layer split")
    require(DELETED_PROJ_PARAMS == 294912000, "deleted parameter count mismatch")
    require(RETAINED_PROJ_PARAMS == 1015283712, "retained parameter count mismatch")
    return dict(
        kept_blocks=KEPT_BLOCKS,
        total_blocks=N_BLOCKS,
        core_w=CORE_W,
        ctx_w=CTX_W,
        kept_w=KEPT_W,
        pruned_w=PRUNED_W,
        groups_core=CORE_W // GROUP_W,
        groups_ctx=CTX_W // GROUP_W,
        deleted_params=DELETED_PROJ_PARAMS,
        retained_params=RETAINED_PROJ_PARAMS,
        gate_params_total=len(COMPACT_LAYERS) * GATE_PARAMS_PER_LAYER,
    )


def channel_scores(swi_sq_mean, down_col_sq_norm):
    """Exact channel importance score: E_train[h_j^2] * ||W_down[:, j]||_2^2."""
    require(len(swi_sq_mean) == len(down_col_sq_norm), "score length mismatch")
    out = []
    for a, b in zip(swi_sq_mean, down_col_sq_norm):
        require(a >= 0 and b >= 0, "negative squared energy")
        out.append(a * b)
    return out


def partition_channels(scores, core_w=CORE_W, ctx_w=CTX_W):
    """Sort channels descending by score, breaking ties by ascending original index."""
    n = len(scores)
    kept_w = core_w + ctx_w
    require(kept_w <= n, "kept width exceeds channels")
    order = sorted(range(n), key=lambda idx: (-scores[idx], idx))
    return dict(
        order=order,
        core=order[:core_w],
        ctx=order[core_w:kept_w],
        kept=order[:kept_w],
        pruned=order[kept_w:],
    )


def permute_and_slice_ffn_lists(w_gate, w_up, w_down, kept_indices):
    """Permute gate/up rows and down columns together BEFORE scale fitting (pure Python)."""
    require(len(w_gate) == len(w_up), "gate/up row mismatch")
    d_ff = len(w_gate)
    require(all(len(row) == d_ff for row in w_down), "down col mismatch")
    require(len(set(kept_indices)) == len(kept_indices), "duplicate kept index")
    g_out = [list(w_gate[j]) for j in kept_indices]
    u_out = [list(w_up[j]) for j in kept_indices]
    d_out = [[row[j] for j in kept_indices] for row in w_down]
    return g_out, u_out, d_out


def permute_and_slice_ffn_torch(w_gate, w_up, w_down, kept_indices):
    """Permute gate/up rows [D_ff, D] and down cols [D, D_ff] together BEFORE W4 refit."""
    import torch

    idx = torch.as_tensor(kept_indices, dtype=torch.long, device=w_gate.device)
    require(w_gate.shape == w_up.shape and w_down.shape[1] == w_gate.shape[0], "FFN shape mismatch")
    require(idx.numel() == KEPT_W and int(idx.unique().numel()) == KEPT_W, "invalid kept indices")
    return (
        w_gate.index_select(0, idx).contiguous(),
        w_up.index_select(0, idx).contiguous(),
        w_down.index_select(1, idx).contiguous(),
    )


def ema_history_exact(z_seq):
    """Exact Q causal pre-step EMA history: c_0 = 0, c_t = (7/8) c_{t-1} + (1/8) z_t.

    Returns list of pre-step states [c_0, c_1, ..., c_{T-1}] aligned with z_seq[0..T-1],
    plus final post-step state c_T.
    """
    require(len(z_seq) >= 1, "empty sequence")
    dim = len(z_seq[0])
    c = [Q(0)] * dim
    pre = []
    for z in z_seq:
        require(len(z) == dim, "ragged sequence")
        pre.append(list(c))
        c = [EMA_DECAY * c[j] + EMA_INPUT * z[j] for j in range(dim)]
    return pre, c


def matvec(mat, vec):
    return [sum(a * b for a, b in zip(row, vec)) for row in mat]


def context_branch_step(z_t, c_prev, g_ctx, p_mat, q_mat, mode="candidate"):
    """Single-step context branch modulation (pure float reference).

    mode == 'candidate':        uses causal history c_prev
    mode == 'null_memoryless':  replaces c_prev with current z_t (Control i)
    mode == 'null_swapped_fit': uses externally supplied swapped c_prev (Control ii)
    """
    require(mode in ("candidate", "null_memoryless", "null_swapped_fit"), f"unknown mode {mode}")
    src = z_t if mode == "null_memoryless" else c_prev
    hidden = matvec(q_mat, src)
    proj = matvec(p_mat, hidden)
    out = [g_ctx[j] * z_t[j] * (1.0 + math.tanh(proj[j])) for j in range(len(z_t))]
    c_next = [0.875 * c_prev[j] + 0.125 * z_t[j] for j in range(len(z_t))]
    return out, c_next


def context_branch_sequence(z_seq, g_ctx, p_mat, q_mat, mode="candidate", swapped_pre=None):
    """Run context branch over one document with strict c_0 = 0 per-document reset."""
    require(len(z_seq) >= 1, "empty sequence")
    dim = len(z_seq[0])
    if mode == "null_swapped_fit":
        require(swapped_pre is not None and len(swapped_pre) == len(z_seq), "missing swapped history")
    c = [0.0] * dim
    outs = []
    for t, z_t in enumerate(z_seq):
        c_in = swapped_pre[t] if mode == "null_swapped_fit" else c
        y_t, c = context_branch_step(z_t, c_in, g_ctx, p_mat, q_mat, mode=mode)
        outs.append(y_t)
    return outs, c


def make_swapped_window_pairs(n_windows=256, seed=SEED):
    """Deterministic fixed-point-free involution pairing training windows for Control (ii)."""
    require(n_windows >= 2 and n_windows % 2 == 0, "even window count required")
    order = list(range(n_windows))
    random.Random(seed).shuffle(order)
    partner = [0] * n_windows
    for k in range(0, n_windows, 2):
        a, b = order[k], order[k + 1]
        partner[a] = b
        partner[b] = a
    for i, j in enumerate(partner):
        require(i != j and partner[j] == i, "invalid swap involution")
    return partner


def thue_morse_bit(i):
    """Balanced anti-aliasing parity bit (cures V5 even-period PMU phase lock)."""
    require(i >= 0, "negative index")
    return bin(i).count("1") & 1


def paired_arm_order(pair_idx, names):
    """Return 2-arm execution order using Thue-Morse parity."""
    require(len(names) == 2, "pair requires 2 arms")
    return (names[1], names[0]) if thue_morse_bit(pair_idx) else (names[0], names[1])


def binom_upper_tail_exact(wins, n):
    """Exact Q one-sided Binomial(n, 1/2) upper tail P(X >= wins); returns Q(1) if n == 0."""
    require(n >= 0 and 0 <= wins <= n, "invalid binomial counts")
    if n == 0:
        return Q(1)
    total = sum(math.comb(n, k) for k in range(wins, n + 1))
    return Q(total, 1 << n)


def holm_adjust_exact(pvals):
    """Exact Q Holm-Bonferroni step-down adjusted p-values (preserving input order)."""
    m = len(pvals)
    require(m >= 1, "empty p-value list")
    indexed = sorted(enumerate(pvals), key=lambda kv: kv[1])
    adj = [Q(0)] * m
    running = Q(0)
    for rank, (orig_i, p) in enumerate(indexed):
        val = min(Q(1), (m - rank) * p)
        if val > running:
            running = val
        adj[orig_i] = running
    return adj
