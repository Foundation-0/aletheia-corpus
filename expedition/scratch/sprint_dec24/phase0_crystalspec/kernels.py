"""K-major Q2. Bits 2i..2i+1 encode output column 16*word+i."""
import torch
import triton
import triton.language as tl


def pack(c):
    if c.dtype != torch.uint8 or c.ndim != 2 or c.size(1) % 16:
        raise ValueError("Q2 geometry")
    if int(c.max()) > 3:
        raise ValueError("Q2 range")
    t = c.contiguous().view(len(c), -1, 4)
    p = t[:, :, 0] | (t[:, :, 1] << 2) | (t[:, :, 2] << 4) | (t[:, :, 3] << 6)
    return p.contiguous().view(torch.uint32)


def unpack(w):
    p = w.view(torch.uint8)
    return torch.stack([(p >> i) & 3 for i in (0, 2, 4, 6)], -1).flatten(1)


@triton.jit
def _levels(p, BK: tl.constexpr, BN: tl.constexpr):
    a = tl.join(p, p >> 16)
    b = tl.join(a, a >> 8)
    d = tl.join(b, b >> 4)
    c = tl.reshape(tl.join(d, d >> 2), (BK, BN)) & 3
    bits = ((c << 1) | 0x6400).to(tl.uint16)
    return (bits.to(tl.float16, bitcast=True) - 1027.0).to(tl.float16)


@triton.jit
def _probe(W, Y):
    k = tl.arange(0, 128)
    p = tl.load(W + k[:, None] * 2 + tl.arange(0, 2)[None, :])
    tl.store(Y + k[:, None] * 32 + tl.arange(0, 32)[None, :], _levels(p, 128, 32))


def check_levels(y, codes):
    ref = (codes.float() * 2 - 3).half()
    if y.dtype != torch.float16 or not torch.equal(y.view(torch.int16), ref.view(torch.int16)):
        raise RuntimeError("Q2 lane mismatch")


def probe(device):
    rng = torch.Generator().manual_seed(2400)
    c = torch.randint(4, (128, 32), dtype=torch.uint8, generator=rng)
    c[:4] = (torch.arange(32)[None, :] + torch.arange(4)[:, None]) % 4
    c = c.to(device)
    p = pack(c)
    y = torch.empty_like(c, dtype=torch.float16)
    _probe[(1,)](p, y, num_warps=4)
    check_levels(y, c)
    return dict(lanes=y.numel(), max_error=float((y.float() - (2*c.float()-3)).abs().max()),
                bits=y[0, :4].view(torch.uint16).tolist())


@triton.jit
def _project(X, W, S, Y, D: tl.constexpr, N: tl.constexpr, B: tl.constexpr,
             BM: tl.constexpr, BK: tl.constexpr, BN: tl.constexpr, SPLIT: tl.constexpr):
    split = tl.program_id(1)
    n = tl.program_id(0) * BN + tl.arange(0, BN)
    word = tl.program_id(0) * (BN // 16) + tl.arange(0, BN // 16)
    m = tl.arange(0, BM)
    if B == 1:
        sums = tl.full((BK, BN), 0., tl.float32)
    else:
        acc = tl.full((BM, BN), 0., tl.float32)
    for j in range(split, D // BK, SPLIT):
        k = j * BK + tl.arange(0, BK)
        p = tl.load(W + k[:, None] * (N // 16) + word[None, :])
        scales = tl.load(S + j * N + n)
        w = (_levels(p, BK, BN) * scales[None, :]).to(tl.float16)
        if B == 1:
            x = tl.load(X + k)
            sums += x[:, None].to(tl.float32) * w.to(tl.float32)
        else:
            a = tl.load(X + m[:, None] * D + k[None, :], m[:, None] < B, 0.)
            acc = tl.dot(a, w, acc)
    if B == 1:
        out = tl.sum(sums, 0)[None, :]
    else:
        out = acc
    tl.store(Y + (split * B + m[:, None]) * N + n[None, :], out, m[:, None] < B)


def linear(x, op):
    from kernels_v5 import _reduce
    w, s = op
    b, d = x.shape
    n = s.size(1)
    if (w.dtype != torch.uint32 or w.shape != (d, n//16) or d%128 or n%256
            or s.shape != (d//128, n) or x.dtype != torch.float16 or s.dtype != x.dtype
            or b not in (1, 4, 8, 32) or not all(t.is_contiguous() for t in (x, w, s))):
        raise ValueError("projection geometry")
    split = (8 if b == 1 else 4) if n <= 2048 else 1
    bn = 32 if b == 1 else 64
    y = x.new_empty((b, n))
    part = y if split == 1 else x.new_empty((split, b, n), dtype=torch.float32)
    _project[(n//bn, split)](x, w, s, part, d, n, b, 1 if b == 1 else max(b, 16),
                             128, bn, split, num_warps=4, num_stages=2)
    if split > 1:
        _reduce[(b*n//256,)](part, y, b*n, split, num_warps=2)
    return y


@triton.jit
def _feedback(A, R, Scale, Q, Err, D: tl.constexpr):
    row = tl.program_id(0)
    j = tl.arange(0, 128)
    w = tl.load(A + row * D + j)
    s = tl.load(Scale + row).to(tl.float32)
    codes = tl.full((128,), 0, tl.int32)
    errors = tl.full((128,), 0., tl.float32)
    for i in range(128):
        v = tl.sum(tl.where(j == i, w, 0.), 0)
        c = (v >= -2*s).to(tl.int32) + (v >= 0.).to(tl.int32) + (v >= 2*s).to(tl.int32)
        e = (v - (2*c-3)*s) / tl.load(R + i*D + i)
        codes = tl.where(j == i, c, codes)
        errors = tl.where(j == i, e, errors)
        w -= e * tl.load(R + i*D + j)
    tl.store(Q + row*D + j, codes)
    tl.store(Err + row*128 + j, errors)
