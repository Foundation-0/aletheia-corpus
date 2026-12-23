"""LPI-300 read-only instruments. Torch only; never mutates parameters.

A "net" is anything exposing: L, H, groups (head->KV group list), FA(i,h), FM(i,h).
FA / FM are the FULL sublayer state maps (residual add and norms included), so the same
code measures pre-norm decoders and post-norm encoders:
    pre-norm : FA(h) = h + Attn(norm h)     post-norm : FA(h) = LN(h + Attn h)
States are float32 tensors shaped [batch, token, dim].
"""
import torch

EPS = 1e-12


def rms(x):
    return x.pow(2).sum(-1).sqrt()


def ratio(a, b):
    return rms(a) / rms(b).clamp_min(EPS)


def same_norm_random(delta, gen):
    r = torch.randn(delta.shape, generator=gen, dtype=delta.dtype)
    return r * (rms(delta) / rms(r).clamp_min(EPS)).unsqueeze(-1)


def token_swapped(delta):
    """Another token's write, rescaled to this token's norm (position 0 stays put)."""
    r = delta.clone()
    r[:, 1:] = torch.roll(delta[:, 1:], 1, dims=1)
    return r * (rms(delta) / rms(r).clamp_min(EPS)).unsqueeze(-1)


# ---------- 1. order-exchange bracket -------------------------------------------------
def bracket(net, i, h, gen):
    """Finite (not infinitesimal) commutator of the two sublayer maps at the live state.
    Identity: FM(FA h) - FA(FM h) = R_M - R_A,
      R_M = FM(h+da) - FM(h) - da ,  R_A = FA(h+dm) - FA(h) - dm."""
    fa, fm = net.FA(i, h), net.FM(i, h)
    da, dm = fa - h, fm - h
    seq, swp = net.FM(i, fa), net.FA(i, fm)
    disp = seq - h

    def react(f, base, d):
        return f(i, h + d) - base - d

    rm, ra = seq - fm - da, swp - fa - dm
    out = dict(
        bracket=ratio(seq - swp, disp),
        parallel_error=ratio(rm, disp),
        mlp_reaction=ratio(rm, dm),
        attn_reaction=ratio(ra, da),
        mlp_vs_random=ratio(rm, react(net.FM, fm, same_norm_random(da, gen))),
        mlp_vs_swapped=ratio(rm, react(net.FM, fm, token_swapped(da))),
        attn_vs_random=ratio(ra, react(net.FA, fa, same_norm_random(dm, gen))),
        attn_vs_swapped=ratio(ra, react(net.FA, fa, token_swapped(dm))),
        identity_error=ratio((seq - swp) - (rm - ra), disp),
    )
    return out, seq


def pair_bracket(net, i, h):
    """Same question for whole neighbouring blocks i, i+1."""
    B = lambda j, x: net.FM(j, net.FA(j, x))
    b0, b1 = B(i, h), B(i + 1, h)
    seq, swp = B(i + 1, b0), B(i, b1)
    return dict(
        pair_bracket=ratio(seq - swp, seq - h),
        pair_parallel_error=ratio(seq - (b0 + b1 - h), seq - h),
    )


# ---------- 2. tangent light cone -----------------------------------------------------
def light_cone(net, i, h, tangent):
    """Exact forward-mode transport of one tangent per SOURCE token through block i.
    Returns F[target, source] = |(J e_s v_s)_target|^2 / |v_s|^2 ."""
    T = h.shape[1]
    X = h.expand(T, -1, -1).contiguous()
    V = torch.zeros_like(X)
    V[torch.arange(T), torch.arange(T)] = tangent[0]
    _, Y = torch.func.jvp(lambda x: net.FM(i, net.FA(i, x)), (X,), (V,))
    return (Y.pow(2).sum(-1) / tangent[0].pow(2).sum(-1).clamp_min(EPS)[:, None]).T


def content_tangent(h):
    """Token identity direction: deviation from the mean of the non-initial tokens."""
    return h - h[:, 1:].mean(1, keepdim=True)


def cone_summary(F):
    """Interior tokens only (first and last removed: they are attention sinks)."""
    G = F[1:-1, 1:-1]
    fwd = torch.tril(G, -1).sum()   # target later than source
    bwd = torch.triu(G, 1).sum()
    diag = G.diagonal().sum()
    return dict(
        lateral_share=float((fwd + bwd) / (fwd + bwd + diag)),
        self_gain=float((diag / G.shape[0]).sqrt()),
        arrow_log2=float(torch.log2((fwd + 1e-20) / (bwd + 1e-20))),
        forward=float(fwd), backward=float(bwd),
    )


# ---------- 3. write-erase ledger -----------------------------------------------------
def ledger(W, keep=None):
    """W [writes+1, T, d]; row 0 is the embedding, then attn/mlp increments in order.
    sum(gram) == |h_L|^2 exactly; survival_i = 1 + sum_{j>i} w_i.w_j / |w_i|^2 ."""
    W = W.double()
    if keep is not None:
        W = W[..., keep]
    N, T, _ = W.shape
    gram = torch.einsum("itd,jtd->ijt", W, W)
    energy = gram.diagonal(dim1=0, dim2=1).T.clamp_min(EPS)          # [N,T]
    later = torch.triu(torch.ones(N, N, dtype=W.dtype), 1)
    cross = (gram * later[..., None]).sum(1)                         # own token
    future = W.sum(0, keepdim=True) - W.cumsum(0)                    # sum_{j>i} w_j
    allpairs = torch.einsum("itd,iud->itu", W, future)
    other = (allpairs.sum(-1) - allpairs.diagonal(dim1=1, dim2=2)) / max(T - 1, 1)
    return dict(
        gram=gram,
        survival=1 + cross / energy,
        survival_swapped=1 + other / energy,
        energy=energy,
        final_energy=W.sum(0).pow(2).sum(-1),
        interference=(W[1:].sum(0).pow(2).sum(-1) / energy[1:].sum(0)),
    )


def static_fit(train):
    """Mean write per sublayer over [writes, samples, d]."""
    return train.mean(1)


def static_r2(test, mu):
    """Held-out UNCENTRED energy explained by a constant vector."""
    e = test.pow(2).sum((1, 2)).clamp_min(EPS)
    return 1 - (test - mu[:, None]).pow(2).sum((1, 2)) / e


# ---------- 4. KV-group coupling ------------------------------------------------------
def coupling(O, P, groups, gen, n_perm=200):
    """O [H,T,d] head writes, P [H,T,T] patterns. In-group minus out-group similarity,
    against the exact null of relabelling heads."""
    H = O.shape[0]
    U = O[:, 1:] / rms(O[:, 1:]).clamp_min(EPS)[..., None]
    C = torch.einsum("htd,gtd->hg", U, U) / U.shape[1]
    Q = P[:, 2:, 1:]                       # drop source 0 (sink); target 1 sees itself only
    Q = Q / Q.sum(-1, keepdim=True).clamp_min(EPS)
    S = torch.minimum(Q[:, None], Q[None]).sum(-1).mean(-1)
    g = torch.as_tensor(groups)
    off = ~torch.eye(H, dtype=torch.bool)

    def gap(M, lab):
        same = (lab[:, None] == lab[None]) & off
        return float(M[same].mean() - M[~same & off].mean())

    labs = [g[torch.randperm(H, generator=gen)] for _ in range(n_perm)]
    out = {}
    for name, M in (("write", C.abs()), ("pattern", S)):
        null = torch.tensor([gap(M, x) for x in labs])
        out[name + "_gap"] = gap(M, g)
        out[name + "_z"] = float((gap(M, g) - null.mean()) / null.std().clamp_min(EPS))
    ev = torch.linalg.eigvalsh(torch.einsum("htd,gtd->hg", O[:, 1:], O[:, 1:]).double())
    out["effective_heads"] = float(ev.sum() ** 2 / ev.pow(2).sum())
    out["sink_mass"] = float(P[:, 1:, 0].mean())
    return out, C, S


def quantize(x):
    """Symmetric int8 with one scale; max abs error = scale/2."""
    s = float(x.abs().max()) / 127 or 1.0
    return torch.round(x / s).clamp(-127, 127).to(torch.int8), s
