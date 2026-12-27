"""CDQI v4, two pre-norm Transformers and the Qwen-style HD hybrid."""

import copy
import math

import torch
from torch import nn
from torch.nn import functional as F

from cdqi_1m_protocol import ALL, CLASSES, DH, IGNORE, PARAMS, VOCAB, D, H, L, require


def work(x):
    return x if x.dtype == torch.float64 else x.float()


def sqrt_token_ce(logits, targets):
    n = (targets != IGNORE).sum(1)
    require(bool((n > 0).all()), "empty supervision")
    # Avoid the spatial NLLLoss kernel under strict deterministic CUDA.
    ignore = targets == IGNORE
    safe = targets.masked_fill(ignore, 0)
    selected = work(logits).log_softmax(-1).gather(-1, safe.unsqueeze(-1)).squeeze(-1)
    ce = -selected.masked_fill(ignore, 0)
    root = n.to(ce.dtype).sqrt()
    return (ce.sum(1) / root).sum() / root.sum()


class Norm(nn.Module):
    def __init__(self, width, ball=False):
        super().__init__()
        self.ball = ball
        require(not ball or width % 64 == 0, "ball alignment")
        self.weight = nn.Parameter(torch.full((width,), math.atanh(2**-0.5) if ball else 1.0))

    def forward(self, x):
        a = work(x)
        g = work(self.weight)
        if self.ball:
            v = a.unflatten(-1, (-1, 64))
            return ((v * torch.rsqrt(1 + v.square().mean(-1, True))).flatten(-2) * 2 * g.tanh()).to(x.dtype)
        return (a * torch.rsqrt(a.square().mean(-1, True) + 1e-6) * g).to(x.dtype)


def taps(raw, logits):
    if logits is None:
        return raw
    mu = logits.softmax(-1)
    return sum(
        F.pad(raw, (0, 0, lag, 0))[..., : raw.size(-2), :] * mu[:, None, :, None, None, j]
        for j, lag in enumerate((0, 1, 2, 4))
    )


def rope(x, start=0):
    pos = torch.arange(start, start + x.size(-2), device=x.device, dtype=x.dtype)
    inv = 10000.0 ** (-torch.arange(0, DH, 2, device=x.device, dtype=x.dtype) / DH)
    phi = pos[:, None] * inv
    a, b = x.chunk(2, -1)
    return torch.cat((a * phi.cos() - b * phi.sin(), a * phi.sin() + b * phi.cos()), -1)


def hd_scan(q, k, v, beta, decay, pre, chunk=16):
    """Batched triangular WY. Like the carbon executable, cap at each
    chunk boundary. No cap or delayed read for the gated HD baseline.
    State layout [batch, head, key, value]."""
    require(chunk == 16, "WY chunk")
    b, h, t, d = q.shape
    pad = (-t) % chunk

    def split(a):
        return F.pad(a, (0, 0, 0, pad)).reshape(b, h, -1, chunk, a.size(-1))

    q, k, v, beta, decay = map(split, (q, k, v, beta, decay))
    # D[i,j] = product(lambda[j+1:i+1]). Pad with identity transitions.
    if pad:
        decay = decay.clone()
        decay[:, :, -1, -pad:] = 1
    logs = decay.clamp_min(1e-30).log()
    tri = torch.ones(chunk, chunk, device=k.device, dtype=k.dtype).tril()
    g = tri @ logs
    diff = (g - g.mT).clamp_max(0)
    rel = diff.exp() * tri
    km = k @ k.mT
    mat = torch.eye(chunk, device=k.device, dtype=k.dtype) + (beta * km * rel).tril(-1)
    rhs = torch.cat((beta * v, beta * g.exp() * k), -1)
    u, w = torch.linalg.solve_triangular(mat, rhs, upper=False, unitriangular=True).chunk(2, -1)
    before = g - logs if pre else g
    inside = (before - g.mT).clamp_max(0).exp().tril(-int(pre))
    intra = (q @ k.mT) * inside
    q0 = q * before.exp()
    endk = k * rel[..., -1, :, None]
    keep = g[..., -1:, :].exp()
    state = k.new_zeros(b, h, d, d)
    ys = []
    for i in range(q.size(2)):
        r = u[:, :, i] - w[:, :, i] @ state
        ys.append(q0[:, :, i] @ state + intra[:, :, i] @ r)
        state = keep[:, :, i] * state + endk[:, :, i].mT @ r
        if pre:
            state = state * torch.rsqrt((state.square().sum((-1, -2), True) / d).clamp_min(1))
    return torch.cat(ys, -2)[:, :, :t], state


def exclusive_sum(x):
    """Fixed reduction tree along time, including on deterministic CUDA."""
    n = x.size(-2)
    if n == 1:
        return torch.zeros_like(x), x
    pairs = x[..., 0 : n - 1 : 2, :] + x[..., 1:n:2, :]
    even, total = exclusive_sum(pairs)
    odd = even + x[..., 0 : n - 1 : 2, :]
    prefix = torch.stack((even, odd), -2).flatten(-3, -2)
    if n % 2:
        prefix = torch.cat((prefix, total), -2)
        total = total + x[..., -1:, :]
    return prefix, total


def csot(k, beta, start, end, carry):
    """Strict j < write < query. Carry contains the previous tile's writes."""
    events = (k[:, :, start:end] @ k[:, :, :end].mT - 0.5).relu().square()
    events = events.tril(start - 1) * (0.5 * beta[:, :, start:end])
    prefix, total = exclusive_sum(events)
    if carry is not None:
        prior = F.pad(carry, (0, end - start))
        return prefix + prior, total + prior
    return prefix, total


def radial(x, unit):
    return x * torch.rsqrt(1 / 64 + x.square().sum(-1, True) if unit else 1 + x.square().mean(-1, True))


def recurrent_read(x):
    return math.sqrt(DH) * x * torch.rsqrt(1 + x.square().sum(-1, True))


def alibi_bias(lags):
    return -lags.new_tensor([0.25, 0.0625, 0.015625, 0.00390625])[:, None, None] * lags


class Block(nn.Module):
    def __init__(self, arm, index):
        super().__init__()
        self.cd = arm in ("cdqi", "no_csot", "no_delay")
        self.hd = arm == "qwen4_hd" and index != 3
        self.alibi = arm == "alibi"
        width = 323 if arm in ("llama_rope", "alibi") else 320
        self.n1, self.n2 = Norm(D, self.cd), Norm(D, self.cd)
        self.qkv = nn.Linear(D, 3 * D, bias=False)
        self.out_proj = nn.Linear(D, D, bias=False)
        self.gate_up = nn.Linear(D, 2 * width, bias=False)
        self.down_proj = nn.Linear(width, D, bias=False)
        if self.hd:
            self.conv = nn.Parameter(torch.randn(4, D) * 0.2)
            self.ba = nn.Linear(D, 2 * H, bias=False)
            self.dt = nn.Parameter(torch.full((H,), -3.0))
            self.a_log = nn.Parameter(torch.zeros(H))
            self.head_norm = Norm(DH)
        if self.cd:
            self.beta = nn.Linear(D, H)
            self.delay = None
            if arm != "no_delay":
                w = torch.zeros(3, H, 4)
                w[:, :, 0] = 2.0
                self.delay = nn.Parameter(w)
            self.occ = None if arm == "no_csot" else nn.Parameter(torch.full((H,), 0.2))
            self.temp = nn.Parameter(torch.full((H,), -4.0))
            self.anchor = nn.Parameter(torch.full((H,), 2.0))
            self.alpha = nn.Parameter(torch.linspace(-1.5, 0, H))
            self.post1, self.post2, self.inner = Norm(D, True), Norm(D, True), Norm(width, True)
            self.relax = nn.Parameter(torch.full((2,), -1.1))

    def project(self, u, history=None):
        raw = work(self.qkv(u)).unflatten(-1, (3, H, DH)).permute(2, 0, 3, 1, 4)
        if not self.cd:
            return raw, raw
        z = raw if history is None else torch.cat((history, raw), -2)
        q, k, v = taps(z, self.delay)[..., -u.size(1) :, :]
        return (radial(q, True), radial(k, True), radial(v, False)), raw

    def gates(self, u):
        if self.cd:
            beta = 2 * work(self.beta(u)).transpose(1, 2).unsqueeze(-1).sigmoid()
            return beta, torch.full_like(beta, 63 / 64)
        b, a = work(self.ba(u)).chunk(2, -1)
        lam = (-work(self.a_log).exp() * F.softplus(a + work(self.dt))).exp().clamp_min(1e-30)
        return tuple(z.transpose(1, 2).unsqueeze(-1) for z in (2 * b.sigmoid(), lam))

    def scoring(self, pos, lag, occ):
        kappa = (torch.log(math.e + pos + 1) / math.log(math.e + 128)).clamp_min(1)[:, None]
        gamma = (8 + 24 * work(self.temp).sigmoid())[:, None, None] * kappa
        sink = work(self.anchor)[:, None, None] * kappa
        rmd = sum(lag / (lag + 4**i) for i in range(6)) / 6
        bias = -2 * work(self.alpha).sigmoid()[:, None, None] * rmd
        if self.occ is not None:
            bias = bias - (4 + 60 * work(self.occ).sigmoid())[:, None, None] * kappa * occ
        return gamma, sink, bias

    def finish(self, x, y):
        a = self.out_proj(y.transpose(1, 2).reshape_as(x).to(x.dtype))
        if self.cd:
            g = 0.05 + 0.90 * self.relax.sigmoid()
            x = (1 - g[0]) * x + g[0] * self.post1(a)
        else:
            x = x + a
        gate, up = self.gate_up(self.n2(x)).chunk(2, -1)
        z = F.silu(gate) * up
        if self.cd:
            return (1 - g[1]) * x + g[1] * self.post2(self.down_proj(self.inner(z)))
        return x + self.down_proj(z)

    def conv4(self, u):
        return u + sum(F.pad(u, (0, 0, i, 0))[:, : u.size(1)] * self.conv[i] for i in range(4))

    def forward(self, x, cache=None, probs=None):
        u = self.n1(x)
        if self.hd:
            if cache is not None:
                cache["history"] = u[:, -3:]
            u = self.conv4(u)
        (q, k, v), raw = self.project(u)
        if self.cd or self.hd:
            beta, lam = self.gates(u)
        with torch.autocast(x.device.type, enabled=False):
            if self.hd:
                y, state = hd_scan(F.normalize(q, dim=-1), F.normalize(k, dim=-1), v, beta, lam, False)
                if cache is not None:
                    cache["state"] = state
                y = self.head_norm(y)
            else:
                if self.cd:
                    rec, state = hd_scan(q, k, v / math.sqrt(DH), beta, lam, True)
                    rec = recurrent_read(rec)
                    if cache is not None:
                        cache.update(state=state, history=raw[..., -4:, :])
                elif not self.alibi:
                    q, k = rope(q), rope(k)
                if cache is not None:
                    cache.update(k=k, v=v)
                y = self.attend(q, k, v, beta if self.cd else None, rec if self.cd else None, cache, probs)
        return self.finish(x, y)

    def attend(self, q, k, v, beta, rec, cache, probs):
        # Tile query rows to bound live VRAM during the 4K prefill.
        pos = torch.arange(q.size(-2), device=q.device, dtype=q.dtype)
        outputs = []
        carry = None
        for i in range(0, len(pos), 256):
            t = pos[i : i + 256]
            end = i + len(t)
            lag = t[:, None] - pos[:end]
            qt = q[:, :, i:end]
            if self.cd:
                if self.occ is not None:
                    prefix, carry = csot(k, beta, i, end, carry)
                else:
                    prefix = None
                scale, sink, bias = self.scoring(t, lag.clamp_min(0), prefix)
                scores = (qt * scale) @ k[:, :, :end].mT + bias
                scores = scores.masked_fill(lag <= 0, -torch.inf)
                scores = torch.cat((sink.expand(len(q), -1, -1, -1), scores), -1)
            else:
                scores = (qt / math.sqrt(DH)) @ k[:, :, :end].mT
                if self.alibi:
                    scores = scores + alibi_bias(lag)
                scores = scores.masked_fill(lag < 0, -torch.inf)
            p = scores.softmax(-1)
            if probs is not None:
                probs.append(p.detach())
            if self.cd:
                outputs.append(p[..., :1] * rec[:, :, i:end] + p[..., 1:] @ v[:, :, :end])
            else:
                outputs.append(p @ v[:, :, :end])
        if self.cd and cache is not None:
            cache["occ"] = carry
        return torch.cat(outputs, -2)


class Model(nn.Module):
    def __init__(self, arm, seed):
        super().__init__()
        require(arm in ALL, "unknown arm")
        self.arm = arm
        self.embed = nn.Embedding(VOCAB, D)
        self.layers = nn.ModuleList(Block(arm, i) for i in range(L))
        cd = self.layers[0].cd
        self.start = Norm(D, True) if cd else nn.Identity()
        self.final = Norm(D, cd)
        self.head = nn.Linear(D, CLASSES, bias=False)
        # A private CPU RNG makes controls share every common initial tensor.
        gen = torch.Generator().manual_seed(seed)
        nn.init.normal_(self.embed.weight, generator=gen)
        for name, m in self.named_modules():
            if isinstance(m, nn.Linear):
                gain = 1 / math.sqrt(2 * L) if not cd and name.endswith(("down_proj", "out_proj")) else 1.0
                nn.init.normal_(m.weight, std=gain / math.sqrt(m.in_features), generator=gen)
                if m.bias is not None:
                    nn.init.zeros_(m.bias)
            if isinstance(m, Block) and m.hd:
                nn.init.normal_(m.conv, std=0.2, generator=gen)
        self.count = sum(p.numel() for p in self.parameters() if p.requires_grad)
        require(self.count == PARAMS[arm], f"parameter mismatch {arm} {self.count}")

    def forward(self, tokens, caches=None, probs=None):
        x = self.start(self.embed(tokens))
        for layer in self.layers:
            cache = None
            if caches is not None:
                cache = {}
                caches.append(cache)
            x = layer(x, cache, probs)
        return self.head(self.final(x))


@torch.no_grad()
def leak_oracle(model, dtype, seed, device="cpu", amp=False):
    m = copy.deepcopy(model).to(device=device, dtype=torch.float32 if amp else dtype).eval()
    cuts = (
        (1, 3, 4, 7, 13, 15, 16, 17, 27)
        if dtype == torch.float64
        else (1, 15, 16, 127, 256, 257, 512, 513, 514)
    )
    n = 35 if dtype == torch.float64 else 520
    x = torch.randint(VOCAB, (1, n), generator=torch.Generator().manual_seed(seed + 11)).to(device)
    with torch.autocast(torch.device(device).type, dtype=torch.bfloat16, enabled=amp):
        ref = m(x)
        require(ref.dtype == dtype and bool(torch.isfinite(ref).all()), "oracle reference")
        for cut in cuts:
            alt = x.clone()
            alt[:, cut:] = (alt[:, cut:] + 19) % VOCAB
            out = m(alt)
            require(bool(torch.isfinite(out).all()), "oracle nonfinite")
            require(torch.equal(ref[:, :cut], out[:, :cut]), f"causal leak {dtype} cut={cut}")
            require(not torch.equal(ref[:, cut:], out[:, cut:]), "vacuous perturbation")
    return 0.0
