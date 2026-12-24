"""Track C (LPI-328c Hermitian-Weft-151M / 37.9M Pilot): Causal Haar + Paired-RoPE Hermitian Memory.

Exact specification (LPI328_MASTER_SYNTHESIS_ASTRA.md §2C & §3 Run 3):
  - Tied byte embeddings (256 x d), 12 pre-norm RMSNorm residual blocks, GELU FFN width 4d.
  - Local pilot d=512 -> ~37.9M params; Cloud flagship d=1,024 -> ~151M params.
  - Blocks 0..1: byte-level causal 128-byte sliding-window attention.
  - Causal 4-byte orthonormal Haar frame compressor: emits mean (a+b+c+d)/2 and one of 3
    details ((a-b)/sqrt(2), (c-d)/sqrt(2), (a+b-c-d)/2) via learned linear score on squared
    detail channels + 3 biases + straight-through softmax (T=1) + detail-ID embedding.
  - Blocks 2..9 (8 middle blocks on T/2 compressed tokens): Paired-RoPE Hermitian lift
    (16 complex pairs rotated by SAME phase -> unit-normalized 32-dim [Re, Im] of conj(a)b)
    with constant-size 64x32 delta-rule associative memory S <- S + 0.5(v - S phi_k) phi_k^T,
    read S phi_q. Includes both exact sequential scan and exact WY-chunked parallel scan.
  - Strict causal broadcast: sum of 2 processed outputs from frame j is broadcast ONLY to
    frame j+1 (frame 0 receives 0) -> exact d(out_t)/d(x_s) == 0 for all s > t.
  - Blocks 10..11: byte-level causal 128-byte sliding-window attention + tied LM head.
  - Matched controls: 'static_haar' (fixed detail k=2), 'additive_memory' (unrotated a+b),
    'flat_sliding8' (8-layer byte sliding attention, exact equal active block visits 4+8/2=8).
Zero bare assertions; runs cleanly on CPU or CUDA.
"""
import math
import torch
import torch.nn as nn
import torch.nn.functional as F

VOCAB = 256
FRAME = 4
SLIDING_W = 128


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def haar4_matrix(device=None, dtype=torch.float32):
    """Exact 4x4 orthonormal Haar basis: row 0 = mean, rows 1..3 = 3 details."""
    s2 = 1.0 / math.sqrt(2.0)
    return torch.tensor(
        [
            [0.5, 0.5, 0.5, 0.5],
            [s2, -s2, 0.0, 0.0],
            [0.0, 0.0, s2, -s2],
            [0.5, 0.5, -0.5, -0.5],
        ],
        device=device,
        dtype=dtype,
    )


class RMSNorm(nn.Module):
    def __init__(self, d, eps=1e-6):
        super().__init__()
        self.weight = nn.Parameter(torch.ones(d))
        self.eps = eps

    def forward(self, x):
        f = x.float()
        y = f * torch.rsqrt(f.square().mean(-1, keepdim=True) + self.eps)
        return y.to(x.dtype) * self.weight


class FeedForward(nn.Module):
    def __init__(self, d):
        super().__init__()
        self.w1 = nn.Linear(d, 4 * d, bias=False)
        self.w2 = nn.Linear(4 * d, d, bias=False)

    def forward(self, x):
        return self.w2(F.gelu(self.w1(x)))


class SlidingCausalAttention(nn.Module):
    """Causal 128-byte sliding-window multi-head attention with 64-dim heads."""
    def __init__(self, d, window=SLIDING_W):
        super().__init__()
        require(d % 64 == 0, "d must be multiple of 64")
        self.d = d
        self.h = d // 64
        self.window = window
        self.q = nn.Linear(d, d, bias=False)
        self.k = nn.Linear(d, d, bias=False)
        self.v = nn.Linear(d, d, bias=False)
        self.o = nn.Linear(d, d, bias=False)

    def forward(self, x):
        b, t, d = x.shape
        q = self.q(x).view(b, t, self.h, 64).transpose(1, 2)
        k = self.k(x).view(b, t, self.h, 64).transpose(1, 2)
        v = self.v(x).view(b, t, self.h, 64).transpose(1, 2)
        idx = torch.arange(t, device=x.device)
        diff = idx[:, None] - idx[None, :]
        mask = (diff >= 0) & (diff < self.window)
        out = F.scaled_dot_product_attention(q, k, v, attn_mask=mask)
        return self.o(out.transpose(1, 2).contiguous().view(b, t, d))


def paired_rope_lift(x, positions, mode="hermitian", rope_base=10000.0, unpaired_bug=False):
    """Paired-RoPE Hermitian lift from 64-dim head vectors to unit-normalized 32-dim features.

    x:         [..., T, 64] split into 16 complex pairs (a_p, b_p), each 4 reals (ar, ai, br, bi).
    positions: [T] integer positions.
    mode:      'hermitian' -> rotate a_p, b_p by SAME angle theta, take conj(a') * b';
               'additive'  -> unrotated a + b (matched-parameter control).
    unpaired_bug: verifier mutant applying different frequencies to a and b (breaks invariance).
    """
    orig_dtype = x.dtype
    xf = x.float()
    ar, ai, br, bi = xf.view(*xf.shape[:-1], 16, 4).unbind(-1)
    if mode == "additive":
        feat = torch.cat((ar + br, ai + bi), dim=-1)
        return F.normalize(feat, dim=-1, eps=1e-6).to(orig_dtype)

    freq = 1.0 / (rope_base ** (torch.arange(16, device=x.device, dtype=torch.float64) / 16.0))
    ang_a = positions.to(torch.float64)[:, None] * freq[None, :]
    ang_b = (ang_a * 2.0) if unpaired_bug else ang_a
    ca, sa = torch.cos(ang_a).float(), torch.sin(ang_a).float()
    cb, sb = torch.cos(ang_b).float(), torch.sin(ang_b).float()

    # Broadcast leading dims (B, H, T, 16)
    while ca.ndim < ar.ndim:
        ca = ca.unsqueeze(0)
        sa = sa.unsqueeze(0)
        cb = cb.unsqueeze(0)
        sb = sb.unsqueeze(0)

    a_rot_r = ar * ca - ai * sa
    a_rot_i = ar * sa + ai * ca
    b_rot_r = br * cb - bi * sb
    b_rot_i = br * sb + bi * cb

    # conj(a') * b' = (a_r - i a_i)(b_r + i b_i)
    re = a_rot_r * b_rot_r + a_rot_i * b_rot_i
    im = a_rot_r * b_rot_i - a_rot_i * b_rot_r
    feat = torch.cat((re, im), dim=-1)
    return F.normalize(feat, dim=-1, eps=1e-6).to(orig_dtype)


def delta_memory_sequential(phi_q, phi_k, v, eta=0.5):
    """Exact sequential delta-rule associative memory reference.

    phi_q, phi_k: [B, H, T, 32], v: [B, H, T, 64]
    S_0 = 0 in R^{64 x 32}; S_t = S_{t-1} + eta * (v_t - S_{t-1} phi_{k,t}) phi_{k,t}^T;
    o_t = S_t phi_{q,t}.
    """
    b, h, t, f_dim = phi_k.shape
    v_dim = v.shape[-1]
    state = torch.zeros((b, h, v_dim, f_dim), device=v.device, dtype=torch.float32)
    outs = []
    pq = phi_q.float()
    pk = phi_k.float()
    vf = v.float()
    for step in range(t):
        k_t = pk[:, :, step, :]  # [B, H, 32]
        v_t = vf[:, :, step, :]  # [B, H, 64]
        pred = torch.einsum("bhdf,bhf->bhd", state, k_t)
        err = eta * (v_t - pred)
        state = state + torch.einsum("bhd,bhf->bhdf", err, k_t)
        q_t = pq[:, :, step, :]
        outs.append(torch.einsum("bhdf,bhf->bhd", state, q_t))
    return torch.stack(outs, dim=2).to(v.dtype)


def delta_memory_chunked(phi_q, phi_k, v, eta=0.5, chunk=32):
    """Exact WY-representation chunked parallel delta-rule scan (bit/FP32-equivalent to sequential).

    Within each chunk of C steps, the sequential recurrence
      u_i = eta * (v_i - S_{start} k_i - sum_{j < i} u_j (k_j^T k_i))
    satisfies the exact lower-triangular linear system (I + eta * tril(K K^T, -1)) U = eta * (V - K S_{start}^T),
    allowing matrix-multiply parallelization across C steps!
    """
    b, h, t, f_dim = phi_k.shape
    v_dim = v.shape[-1]
    state = torch.zeros((b, h, v_dim, f_dim), device=v.device, dtype=torch.float32)
    pq = phi_q.float()
    pk = phi_k.float()
    vf = v.float()
    outs = []
    for start in range(0, t, chunk):
        end = min(start + chunk, t)
        c = end - start
        kc = pk[:, :, start:end, :]  # [B, H, c, 32]
        qc = pq[:, :, start:end, :]  # [B, H, c, 32]
        vc = vf[:, :, start:end, :]  # [B, H, c, 64]

        # Lower-triangular Gram matrix L = I + eta * strict_tril(K K^T)
        kk = torch.matmul(kc, kc.transpose(-1, -2))  # [B, H, c, c]
        strict_lower = torch.tril(kk, diagonal=-1)
        eye = torch.eye(c, device=v.device, dtype=torch.float32)
        lhs = eye + eta * strict_lower

        # RHS = eta * (V - K S^T): [B, H, c, 64]
        rhs = eta * (vc - torch.matmul(kc, state.transpose(-1, -2)))
        u = torch.linalg.solve_triangular(lhs, rhs, upper=False, unitriangular=True)

        # Output at step i: (S + sum_{j <= i} u_j k_j^T) q_i = q_i S^T + tril(Q K^T) U
        qk = torch.tril(torch.matmul(qc, kc.transpose(-1, -2)))  # [B, H, c, c]
        out_c = torch.matmul(qc, state.transpose(-1, -2)) + torch.matmul(qk, u)
        outs.append(out_c)

        # Update state at end of chunk: S <- S + U^T K
        state = state + torch.matmul(u.transpose(-1, -2), kc)
    return torch.cat(outs, dim=2).to(v.dtype)


class HermitianMemoryLayer(nn.Module):
    """64-wide Q/K/V/O projections + Paired-RoPE Hermitian (or additive) delta memory."""
    def __init__(self, d, lift_mode="hermitian", use_chunked=True, unpaired_bug=False):
        super().__init__()
        require(d % 64 == 0, "d must be multiple of 64")
        self.d = d
        self.h = d // 64
        self.lift_mode = lift_mode
        self.use_chunked = use_chunked
        self.unpaired_bug = unpaired_bug
        self.q = nn.Linear(d, d, bias=False)
        self.k = nn.Linear(d, d, bias=False)
        self.v = nn.Linear(d, d, bias=False)
        self.o = nn.Linear(d, d, bias=False)

    def forward(self, x):
        b, t, d = x.shape
        q = self.q(x).view(b, t, self.h, 64).transpose(1, 2)
        k = self.k(x).view(b, t, self.h, 64).transpose(1, 2)
        v = self.v(x).view(b, t, self.h, 64).transpose(1, 2)
        pos = torch.arange(t, device=x.device)
        pq = paired_rope_lift(q, pos, mode=self.lift_mode, unpaired_bug=self.unpaired_bug)
        pk = paired_rope_lift(k, pos, mode=self.lift_mode, unpaired_bug=self.unpaired_bug)
        fn = delta_memory_chunked if self.use_chunked else delta_memory_sequential
        out = fn(pq, pk, v, eta=0.5)
        return self.o(out.transpose(1, 2).contiguous().view(b, t, d))


class ResidualBlock(nn.Module):
    def __init__(self, d, mixer):
        super().__init__()
        self.ln1 = RMSNorm(d)
        self.mixer = mixer
        self.ln2 = RMSNorm(d)
        self.ffn = FeedForward(d)

    def forward(self, x):
        x = x + self.mixer(self.ln1(x))
        x = x + self.ffn(self.ln2(x))
        return x


class CausalHaarCompressor(nn.Module):
    """4-byte frame orthonormal Haar compressor emitting [mean, selected_detail]."""
    def __init__(self, d, static_haar=False):
        super().__init__()
        self.d = d
        self.static_haar = static_haar
        self.score_w = nn.Parameter(torch.zeros(d))
        self.score_b = nn.Parameter(torch.zeros(3))
        self.detail_emb = nn.Parameter(torch.zeros(3, d))

    def forward(self, x):
        b, t, d = x.shape
        require(t % FRAME == 0, "sequence length must be multiple of 4")
        f = t // FRAME
        frames = x.view(b, f, FRAME, d)
        h4 = haar4_matrix(device=x.device, dtype=x.dtype)
        # Apply orthonormal 4x4 Haar transform along frame axis: [B, F, 4, D]
        trans = torch.einsum("ij,bfjd->bfid", h4, frames)
        mean = trans[:, :, 0, :]       # [B, F, D]
        details = trans[:, :, 1:, :]   # [B, F, 3, D]
        if self.static_haar:
            sel = details[:, :, 2, :] + self.detail_emb[2]
        else:
            logits = torch.einsum("bfkd,d->bfk", details.float().square(), self.score_w.float()) + self.score_b.float()
            soft = F.softmax(logits, dim=-1)
            hard = F.one_hot(logits.argmax(dim=-1), num_classes=3).to(soft.dtype)
            weights = (hard - soft.detach() + soft).to(x.dtype)
            cand = details + self.detail_emb[None, None, :, :]
            sel = torch.einsum("bfk,bfkd->bfd", weights, cand)
        # Interleave [mean_j, sel_j] -> [B, 2*F, D]
        return torch.stack((mean, sel), dim=2).reshape(b, 2 * f, d)


class HermitianWeftModel(nn.Module):
    """Track C unified model supporting candidate, static_haar, additive_memory, and flat_sliding8."""
    def __init__(self, d=512, mode="candidate", use_chunked=True,
                 acausal_same_frame_bug=False, unpaired_rope_bug=False):
        super().__init__()
        require(mode in ("candidate", "static_haar", "additive_memory", "flat_sliding8"), f"unknown mode {mode}")
        self.d = d
        self.mode = mode
        self.acausal_same_frame_bug = acausal_same_frame_bug
        self.embed = nn.Embedding(VOCAB, d)
        if mode == "flat_sliding8":
            self.blocks = nn.ModuleList([ResidualBlock(d, SlidingCausalAttention(d)) for _ in range(8)])
        else:
            self.pre = nn.ModuleList([ResidualBlock(d, SlidingCausalAttention(d)) for _ in range(2)])
            self.haar = CausalHaarCompressor(d, static_haar=(mode == "static_haar"))
            lift_mode = "additive" if mode == "additive_memory" else "hermitian"
            self.mid = nn.ModuleList([
                ResidualBlock(d, HermitianMemoryLayer(d, lift_mode=lift_mode, use_chunked=use_chunked,
                                                      unpaired_bug=unpaired_rope_bug))
                for _ in range(8)
            ])
            self.post = nn.ModuleList([ResidualBlock(d, SlidingCausalAttention(d)) for _ in range(2)])
        self.norm_f = RMSNorm(d)

    def forward_from_embeds(self, x):
        if self.mode == "flat_sliding8":
            for blk in self.blocks:
                x = blk(x)
            return F.linear(self.norm_f(x), self.embed.weight)

        b, t, d = x.shape
        require(t % FRAME == 0, "input length must be multiple of 4")
        for blk in self.pre:
            x = blk(x)
        comp = self.haar(x)  # [B, T/2, D]
        for blk in self.mid:
            comp = blk(comp)
        # Sum the two processed outputs per frame j -> [B, F, D]
        f = t // FRAME
        frame_sum = comp.view(b, f, 2, d).sum(dim=2)
        if self.acausal_same_frame_bug:
            # Deliberate acausal mutant: broadcast frame j to frame j (leaks future bytes in frame j!)
            shifted = frame_sum
        else:
            # Strict causal broadcast: frame j -> frame j+1; frame 0 reads zero!
            zeros = torch.zeros((b, 1, d), device=x.device, dtype=x.dtype)
            shifted = torch.cat((zeros, frame_sum[:, :-1, :]), dim=1)
        x = x + shifted.repeat_interleave(FRAME, dim=1)
        for blk in self.post:
            x = blk(x)
        return F.linear(self.norm_f(x), self.embed.weight)

    def forward(self, byte_ids):
        return self.forward_from_embeds(self.embed(byte_ids))


def param_and_flop_summary(d=512):
    """Exact parameter count and active block visits/byte (for 1.10x flat FLOP gate)."""
    m_cand = HermitianWeftModel(d=d, mode="candidate")
    m_flat = HermitianWeftModel(d=d, mode="flat_sliding8")
    p_cand = sum(p.numel() for p in m_cand.parameters())
    p_flat = sum(p.numel() for p in m_flat.parameters())
    # Active transformer-block visits per byte: 2 pre + 8*(1/2) mid + 2 post = 8 vs 8 flat!
    # Middle blocks run 4 d^2 + 8 d^2 = 12 d^2 matmuls at rate 1/2 (exact same linear FLOPs as 4 byte blocks),
    # plus tiny O(H * 64 * 32) delta-state overhead (vs O(128 * d) sliding attention score overhead).
    cand_visits_per_byte = 2 + 8 / 2 + 2
    flat_visits_per_byte = 8
    cand_linear_flops_per_byte = (4 * 12 + 8 * 0.5 * 12) * d * d
    flat_linear_flops_per_byte = (8 * 12) * d * d
    return dict(
        d=d,
        candidate_params=p_cand,
        flat_params=p_flat,
        cand_visits_per_byte=cand_visits_per_byte,
        flat_visits_per_byte=flat_visits_per_byte,
        linear_flop_ratio=cand_linear_flops_per_byte / flat_linear_flops_per_byte,
    )
