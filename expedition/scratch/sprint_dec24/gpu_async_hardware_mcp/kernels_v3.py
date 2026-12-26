"""Packed linear operators. Import with the isolated GPU interpreter."""
import math
import torch
import triton
import triton.language as tl

D, K, L, R = 4096, 64, 32, 8

@triton.jit
def _route(Command, Z, Angles, Lut, Ids, Scores, N: tl.constexpr, BITS: tl.constexpr):
    # Common rotation in a group. The shared normalization cancels in
    # Re(a* b) / Re(a* c), where c = a. Only the independent bands matter.
    cmd = tl.load(Command)
    i = tl.arange(0, 32)
    g = tl.arange(0, 4)
    row = (i + ((cmd >> 1) & 1) * 32) % (N*N)
    ptr = Z + row[:, None]*64 + g[None, :]*8
    theta = tl.load(Angles + (cmd & 1)*8 + g)
    co, si = tl.cos(theta)[None, :], tl.sin(theta)[None, :]
    ar, ai = tl.load(ptr), tl.load(ptr + 1)
    br, bi = tl.load(ptr + 2), tl.load(ptr + 3)
    x, y = ar*co-ai*si, ar*si+ai*co
    u, v = br*co-bi*si, br*si+bi*co
    ratio = (x*u+y*v) / (x*x+y*y)
    score = (N-1) - tl.sum(tl.where(g[None, :] < BITS, ratio*(1 << g[None, :]), 0.), 1)
    tl.store(Scores+i, score)
    key = (score + .5).to(tl.int32)
    col = tl.arange(0, 16)
    idx = ((cmd >> 2)*8 + key[:, None])*14 + col[None, :]
    ids = tl.load(Lut + idx, mask=col[None, :] < 14, other=0)
    tl.store(Ids + i[:, None]*16 + col[None, :], ids)


@triton.jit
def _project_u(X, U, Part, B: tl.constexpr, BM: tl.constexpr, D_IN: tl.constexpr,
               RANK: tl.constexpr, BK: tl.constexpr):
    # Each CTA reads one X tile once and shares it across ALL rank columns.
    p = tl.program_id(0)
    k = p * BK + tl.arange(0, BK)
    m = tl.arange(0, BM)
    r = tl.arange(0, 16)
    a = tl.load(X + m[:, None]*D_IN + k[None, :], mask=m[:, None] < B, other=0.)
    u = tl.load(U + r[None, :]*D_IN + k[:, None], mask=r[None, :] < RANK, other=0.)
    h = tl.dot(a.to(tl.float16), u.to(tl.float16))
    tl.store(Part + (p*B + m[:, None])*RANK + r[None, :], h,
             mask=(m[:, None] < B) & (r[None, :] < RANK))


@triton.jit
def _combine(Part, H, SIZE: tl.constexpr, NB: tl.constexpr, PAD: tl.constexpr):
    idx = tl.program_id(0)*16 + tl.arange(0, 16)
    p = tl.arange(0, PAD)
    h = tl.load(Part + p[:, None]*SIZE + idx[None, :],
                mask=(idx[None, :] < SIZE) & (p[:, None] < NB), other=0.)
    tl.store(H+idx, tl.sum(h, 0), mask=idx < SIZE)


@triton.jit
def _project_vec(X, U, H, D_IN: tl.constexpr, PAD: tl.constexpr):
    r = tl.program_id(0)
    k = tl.arange(0, PAD)
    a = tl.load(X + k, k < D_IN, 0.)
    u = tl.load(U + r*D_IN + k, k < D_IN, 0.)
    tl.store(H + r, tl.sum(a.to(tl.float32)*u, 0))


def project(x, u, h, part, rank):
    b, d = x.shape
    if b == 1:
        _project_vec[(rank,)](x, u, h, d, triton.next_power_of_2(d))
    else:
        nb = d//128
        _project_u[(nb,)](x, u, part, b, max(16,b), d, rank, 128, num_warps=2)
        _combine[(triton.cdiv(b*rank,16),)](part, h, b*rank, nb, triton.next_power_of_2(nb),
                                            num_warps=1)


@triton.jit
def _packed_rank(X, W, Id, H, V, Out, B: tl.constexpr, COUNT: tl.constexpr,
                 RANK: tl.constexpr, SCALE: tl.constexpr, BM: tl.constexpr, BN: tl.constexpr):
    n = tl.program_id(0) * BN + tl.arange(0, BN)
    m = tl.arange(0, BM)
    k = tl.arange(0, 16)
    if B == 1:
        vec = tl.full((16, BN), 0., tl.float32)
    else:
        acc = tl.full((BM, BN), 0., tl.float32)
    for t in range(COUNT):
        if RANK:
            tile = tl.load(Id + t)
        else:
            tile = t
        bits = tl.load(W + (tile*16 + k[:, None])*4096 + n[None, :]).to(tl.int32)
        for q in tl.static_range(4):
            w = ((bits >> (2*q)) & 3) - 1
            if B == 1:
                x = tl.load(X + tile*64 + q*16 + k)
                vec += x[:, None] * w.to(tl.float32)
            else:
                xx = tl.load(X + m[:, None]*4096 + tile*64 + q*16 + k[None, :],
                             mask=m[:, None] < B, other=0.)
                acc = tl.dot(xx.to(tl.float16), w.to(tl.float16), acc)
    if B == 1:
        y = tl.sum(vec, 0)[None, :] * SCALE
    else:
        y = acc * SCALE
    for r in tl.static_range(RANK):
        h = tl.load(H + m*RANK + r, mask=m < B, other=0.)
        v = tl.load(V + r*4096 + n)
        y += h[:, None]*v[None, :]
    tl.store(Out + m[:, None]*4096 + n[None, :], y, mask=m[:, None] < B)


def unpack(p):
    return torch.cat([(p >> s) & 3 for s in (0, 2, 4, 6)], dim=1).half().sub_(1).view(-1, D)


def contexts(n, pos):
    # One 64-real-dimensional address for every ordered pair of keys.
    keys = torch.arange(n*n, device="cuda")
    shift = torch.arange(8, device="cuda") % (n.bit_length()-1)
    u, v = [((a[:, None] >> shift) & 1).double() for a in (keys // n, keys % n)]
    bits = torch.stack((u, v, u, v), -1)
    z = torch.complex(1-bits, bits) / math.sqrt(32)
    angles = torch.tensor([pos * 10000**(-g/8) for g in range(8)],
                          dtype=torch.float64, device="cuda")
    return z, angles


def hermitian_group8_64_rope(z, angles, n):
    rotated = z * torch.polar(torch.ones_like(angles), angles)[:, None]
    a, b, c, d = rotated.unbind(-1)
    ab, cd = a.conj()*b, c.conj()*d
    phi = torch.stack((ab.real, (a.conj()*c).real, (a.conj()*d).real,
                       (b.conj()*c).real, (b.conj()*d).real, cd.real,
                       ab.imag, cd.imag), -1).flatten(1)
    phi = torch.nn.functional.normalize(phi, dim=1)
    # (0,2) is a same-key reference. Ratios undo both unit normalizations.
    bands = phi.view(-1, 8, 8)[:, :n.bit_length()-1]
    dot = bands[:, :, 0] / bands[:, :, 1]
    return phi, n - 1 - (dot * (1 << torch.arange(dot.size(1), device="cuda"))).sum(1)


def gate_checks():
    checks = []
    for n in (4, 8):
        keys = torch.arange(n*n, device="cuda")
        target = (keys // n) ^ (keys % n)
        base, _ = hermitian_group8_64_rope(*contexts(n, 0), n)
        for pos in (4095, 1_000_000):
            z, angles = contexts(n, pos)
            phi, score = hermitian_group8_64_rope(z, angles, n)
            checks.append(dict(n=n, pos=pos, features=phi.tolist(), scores=score.tolist(),
                               drift=(phi-base).abs().max().item(),
                               correct=int((score.round() == target).sum().item())))
    return checks



@triton.jit
def _real(X, W, Id, H, V, Gamma, Count, Out, DIN: tl.constexpr, N: tl.constexpr,
          RANK: tl.constexpr, BN: tl.constexpr, STRIP: tl.constexpr, PAD: tl.constexpr):
    # Token-specific masks. Four planes of STRIP/4, no padding in storage.
    n = tl.program_id(0)*BN + tl.arange(0, BN)
    m = tl.program_id(1)
    k = tl.arange(0, PAD)
    vec = tl.full((PAD, BN), 0., tl.float32)
    for t in range(tl.load(Count)):
        tile = tl.load(Id + m*64 + t)
        bits = tl.load(W + (tile*(STRIP//4) + k[:, None])*N + n[None, :],
                       k[:, None] < STRIP//4, 0).to(tl.int32)
        for q in tl.static_range(4):
            a = tl.load(X + m*DIN + tile*STRIP + q*(STRIP//4) + k, k < STRIP//4, 0.)
            vec += a[:, None].to(tl.float32)*(((bits >> (2*q)) & 3)-1).to(tl.float32)
    y = tl.sum(vec, 0)*tl.load(Gamma)
    r = tl.arange(0, RANK)
    h = tl.load(H + m*RANK + r)
    v = tl.load(V + r[:, None]*N + n[None, :])
    y += tl.sum(h[:, None]*v, 0)
    tl.store(Out + m*N+n, y)


def real_linear(x, op, count, rank, h, part):
    b, d = x.shape
    p, perm, g, gamma, u, v = op
    n = v.shape[1]
    x = x.index_select(1, perm)
    score = x.view(b, 64, -1).float().norm(dim=2)*g
    ids = score.argsort(dim=1, descending=True)
    out = torch.empty((b,n), device=x.device, dtype=x.dtype)
    project(x, u, h, part, rank)
    bn = 32
    _real[(n//bn,b)](x,p,ids,h,v,gamma,count,out,d,n,rank,bn,d//64,
                      triton.next_power_of_2(d//256),num_warps=2)
    return out
