"""Door 23 byte models. Time is dimension one. Quaternions act on the right."""
import math
import torch
from torch import nn
from torch.nn import functional as F

PURE, HYBRID, ROPE, DIAG, UNCAL = ARMS = (
    'ShtukaLogDetSU2_Pure', 'ShtukaLogDetSU2_Hybrid', 'Control_RoPE_Transformer',
    'Control_DiagLinearSSM', 'Control_UncalibratedSU2')
D, DEPTH, VOCAB, WINDOW = 64, 2, 256, 32
LOCAL, FF, HEADS = 48, 192, D // 4


def unit(q):
    norm = q.norm(dim=-1, keepdim=True)
    identity = F.pad(torch.ones_like(norm), (0, 3))
    return torch.where(norm > 0, q / norm.masked_fill(norm == 0, 1), identity)


def rotor(q):
    w, i, j, k = q.unbind(-1)
    return torch.stack((w,i,j,k, -i,w,-k,j, -j,k,w,-i, -k,-j,i,w), -1).unflatten(-1, (4,4))


def su2_scan(q):
    """Inclusive Hillis-Steele, no token loop. Recover the normalized scalar row."""
    if q.size(1) < 1:
        raise ValueError('empty scan')
    m = rotor(unit(q))
    stride = 1
    while stride < q.size(1):
        m = torch.cat((m[:, :stride], m[:, :-stride] @ m[:, stride:]), dim=1)
        stride *= 2
    return unit(m[..., 0, :])


def diagonal_scan(a, b):
    """Composition of affine maps x -> a*x+b in chronological order."""
    stride = 1
    while stride < a.size(1):
        right = a[:, stride:]
        b = torch.cat((b[:, :stride], b[:, stride:] + right * b[:, :-stride]), 1)
        a = torch.cat((a[:, :stride], right * a[:, :-stride]), 1)
        stride *= 2
    return b


def gauge(weight):
    """Rows of weight are grouped in fours. Return A and W such that WW^T=A^-1."""
    blocks = weight.unflatten(0, (-1, 4))
    eye = torch.eye(4, device=weight.device, dtype=weight.dtype)
    a = blocks @ blocks.mT + 1e-3 * eye
    # No device sync for error status. A is SPD by construction. Invalids fail the run.
    c = torch.linalg.cholesky_ex(a).L
    return a, torch.linalg.solve_triangular(c.mT, eye.expand_as(c), upper=True)


def calibrate(weight):
    _, w = gauge(weight)
    return (w.mT @ weight.unflatten(0, (-1, 4))).flatten(0, 1)


def scale(x, dims):
    return x.abs().amax(dim=dims, keepdim=True).clamp_min(1e-12) / 127


def qdq(x, step):
    return (x / step).round().clamp(-127, 127).to(torch.int8).to(x.dtype) * step


class Dense(nn.Linear):
    """Static calibration on training activations, including effective whitened weights."""
    def __init__(self, inputs, outputs):
        super().__init__(inputs, outputs, bias=False)
        self.mode = 'fp'

    def forward(self, x, weight=None):
        w = self.weight if weight is None else weight
        if self.mode == 'observe':
            self.step = scale(x, tuple(range(x.ndim-1)))
        elif self.mode == 'int8':
            x, w = qdq(x, self.step), qdq(w, scale(w, -1))
        return F.linear(x, w)


class Bank(nn.Module):
    def __init__(self, heads, calibrated, born=False):
        super().__init__()
        self.heads, self.calibrated = heads, calibrated
        self.incoming = Dense(D, 12 * heads)
        self.outgoing = Dense(4 * heads, D)
        if born:
            nn.init.zeros_(self.outgoing.weight)

    def forward(self, x):
        w = self.incoming.weight
        if self.calibrated:
            q, v, r = w.chunk(3)
            w = torch.cat((calibrate(q), v, r))
        q, v, r = self.incoming(x, w).chunk(3, dim=-1)
        p = rotor(su2_scan(q.unflatten(-1, (self.heads, 4))))
        # In the common frame accumulate v_s P_s^T, then transport to frame P_t.
        value = v.unflatten(-1, (self.heads, 4)).unsqueeze(-2)
        common = (value @ p.mT).cumsum(1)
        z = (common @ p).squeeze(-2).flatten(-2)
        denom = torch.arange(1, x.size(1)+1, device=x.device, dtype=x.dtype).rsqrt()
        return self.outgoing(z * denom[None, :, None] * r.sigmoid())


def rope(x):
    n, d = x.shape[-2:]
    angles = torch.outer(torch.arange(n, device=x.device, dtype=x.dtype),
                         10000. ** (-torch.arange(0, d, 2, device=x.device, dtype=x.dtype)/d))
    a, b = x[..., ::2], x[..., 1::2]
    c, s = angles.cos(), angles.sin()
    return torch.stack((a*c - b*s, b*c + a*s), -1).flatten(-2)


def sliding(q, k, v):
    """Each 32-query tile sees a 63-key slab with an exact causal band mask."""
    w, n = WINDOW, q.size(-2)
    extra = (-n) % w
    def slab(t):
        return F.pad(t, (0, 0, w-1, extra)).unfold(-2, 2*w-1, w).transpose(-1, -2)
    qt = F.pad(q, (0, 0, 0, extra)).unflatten(-2, (-1, w))
    i = torch.arange(n + extra, device=q.device).view(-1,w,1)
    j = torch.arange(1-w, w, device=q.device) + i[:, :1]
    mask = (j >= 0) & (j <= i) & (j > i-w)
    out = F.scaled_dot_product_attention(qt, slab(k), slab(v), attn_mask=mask)
    return out.flatten(-3, -2)[..., :n, :]


class Attention(nn.Module):
    def __init__(self, local):
        super().__init__()
        self.local = local
        channels = LOCAL if local else D
        self.qkv = Dense(D, 3 * channels)
        self.out = Dense(channels, D)

    def forward(self, x):
        q, k, v = (t.unflatten(-1, (-1, 16)).transpose(1,2)
                   for t in self.qkv(x).chunk(3, -1))
        if self.local:
            y = sliding(q, k, v)
        else:
            y = F.scaled_dot_product_attention(rope(q), rope(k), v, is_causal=True)
        return self.out(y.transpose(1,2).flatten(-2))


class Block(nn.Module):
    def __init__(self, arm, heads):
        super().__init__()
        self.arm = arm
        self.norm1, self.norm2 = nn.RMSNorm(D, eps=1e-5), nn.RMSNorm(D, eps=1e-5)
        if arm in (PURE, HYBRID, UNCAL):
            self.banks = nn.ModuleList([Bank(heads, arm != UNCAL)])
        if arm in (HYBRID, ROPE):
            self.attention = Attention(arm == HYBRID)
        if arm == DIAG:
            self.inp, self.out = Dense(D, 3*D), Dense(D, D)
        hidden = FF - (4*LOCAL//3 if arm == HYBRID else 0)
        self.up, self.down = Dense(D, 2*hidden), Dense(hidden, D)

    def forward(self, x):
        t = self.norm1(x)
        if self.arm == ROPE:
            mixed = self.attention(t)
        elif self.arm == DIAG:
            a, b, r = self.inp(t).chunk(3, -1)
            mixed = self.out(diagonal_scan(a.sigmoid(), b) * r.sigmoid())
        else:
            mixed = self.banks[0](t)
            for bank in list(self.banks)[1:]:
                mixed = mixed + bank(t)
            if self.arm == HYBRID:
                mixed = mixed + self.attention(t)
        x = x + mixed
        u, v = self.up(self.norm2(x)).chunk(2, -1)
        return x + self.down(F.silu(u)*v)


class ByteLM(nn.Module):
    def __init__(self, arm, heads=HEADS):
        super().__init__()
        if arm not in ARMS or heads < 1:
            raise ValueError('unknown model or invalid width')
        self.arm = arm
        self.embed = nn.Embedding(VOCAB, D)
        self.blocks = nn.ModuleList(Block(arm, heads) for _ in range(DEPTH))
        self.norm, self.output = nn.RMSNorm(D, eps=1e-5), Dense(D, VOCAB)
        self.int8 = False

    def birth_heads(self, count, *, from_scratch=False):
        if count <= 0 or self.arm not in (PURE, HYBRID, UNCAL):
            raise ValueError('requires positive number of new transport heads')
        added = []
        for block in self.blocks:
            bank = Bank(count, self.arm != UNCAL, born=not from_scratch)
            block.banks.append(bank.to(self.embed.weight).train(self.training))
            added.append(bank)
        return added

    def forward(self, ids):
        e = self.embed.weight
        x = F.embedding(ids, qdq(e, scale(e, -1)) if self.int8 else e)
        for block in self.blocks:
            x = block(x)
        return self.output(self.norm(x))

    @torch.no_grad()
    def quantize(self, train_ids):
        layers = [m for m in self.modules() if isinstance(m, Dense)]
        for m in layers:
            m.mode = 'observe'
        self(train_ids)
        for m in layers:
            m.mode = 'int8'
        self.int8 = True


def count(model):
    return sum(p.numel() for p in model.parameters() if p.requires_grad)


def audit(arm, length):
    """One sequence. Count MAC as two, include computed padded local tiles."""
    n = length
    nodes = sum(n - (1 << level) for level in range((n-1).bit_length()))
    su = arm in (PURE, HYBRID, UNCAL)
    ff = FF - (4*LOCAL//3 if arm == HYBRID else 0)
    at = D if arm == ROPE else LOCAL if arm == HYBRID else 0
    pairs = n*n if arm == ROPE else math.ceil(n/WINDOW)*WINDOW*(2*WINDOW-1)
    # Padded dense attention convention. 4x4 matrix scan, two 1x4 actions per token.
    work = dict(
        logits=2*n*D*VOCAB,
        projections=DEPTH*2*n*D*(4*D + (4*LOCAL if arm == HYBRID else 0) + 3*ff),
        attention=DEPTH*(4*at + 5*(at//16))*pairs,
        scan=DEPTH*(128*HEADS*nodes if su else 3*D*nodes if arm == DIAG else 0),
        transport=DEPTH*64*HEADS*n if su else 0,
        gauge=DEPTH*HEADS*(64*D+16+30+64) if arm in (PURE, HYBRID) else 0,
        rotations=DEPTH*6*n*D if arm == ROPE else 0,
        normalization=(2*DEPTH+1)*n*(4*D+3),
        residual_swiglu=DEPTH*n*(2*D + 3*ff + (D if arm == HYBRID else 0)),
        gates=DEPTH*n*((24*HEADS+4*D+1) if su else 3*D if arm == DIAG else 0),
    )
    return dict(modeled_forward_flops=sum(work.values()), components=work)


def architecture_table():
    result = {}
    for arm in ARMS:
        model = ByteLM(arm)
        result[arm] = dict(parameters=count(model),
                           lengths={str(n): audit(arm, n) for n in (128,512,1024,2048)})
    return result
