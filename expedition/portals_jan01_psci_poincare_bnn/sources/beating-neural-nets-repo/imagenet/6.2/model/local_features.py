"""Dense upright RootSIFT and opponent-color / texture patch descriptors."""
import numpy as np
import torch
import torch.nn.functional as F
import triton
import triton.language as tl
from triton.language.extra.cuda import libdevice


@triton.jit
def _rgb(P, bi, yy, xx, H: tl.constexpr, W: tl.constexpr):
    offset = ((bi * H + tl.minimum(tl.maximum(yy, 0), H - 1)) * W +
              tl.minimum(tl.maximum(xx, 0), W - 1)) * 3
    r = tl.load(P + offset).to(tl.float32) * (1.0 / 255)
    g = tl.load(P + offset + 1).to(tl.float32) * (1.0 / 255)
    b = tl.load(P + offset + 2).to(tl.float32) * (1.0 / 255)
    return r, g, b


@triton.jit
def _gray(P, bi, yy, xx, H: tl.constexpr, W: tl.constexpr):
    r, g, b = _rgb(P, bi, yy, xx, H, W)
    return 0.299 * r + 0.587 * g + 0.114 * b


@triton.jit
def _cells(P, Out, H: tl.constexpr, W: tl.constexpr, TILE: tl.constexpr):
    # A cell histogram uses bilinear voting in space and gradient orientation.
    c = tl.program_id(0) * TILE + tl.arange(0, TILE)
    j = tl.arange(0, 64)
    bi = tl.program_id(1)
    yy = ((c // (W // 4)) * 4)[:, None] + (j // 8)[None, :] - 2
    xx = ((c % (W // 4)) * 4)[:, None] + (j % 8)[None, :] - 2
    wt = ((1.0 - tl.abs((j % 8) - 3.5) * 0.25) *
          (1.0 - tl.abs((j // 8) - 3.5) * 0.25)) * (1.0 / 16)
    r, g, b = _rgb(P, bi, yy, xx, H, W)
    y = 0.299 * r + 0.587 * g + 0.114 * b
    u = r - g
    v = b - (r + g) * 0.5
    a0 = _gray(P, bi, yy-1, xx-1, H, W)
    a1 = _gray(P, bi, yy-1, xx, H, W)
    a2 = _gray(P, bi, yy-1, xx+1, H, W)
    a3 = _gray(P, bi, yy, xx+1, H, W)
    a4 = _gray(P, bi, yy+1, xx+1, H, W)
    a5 = _gray(P, bi, yy+1, xx, H, W)
    a6 = _gray(P, bi, yy+1, xx-1, H, W)
    a7 = _gray(P, bi, yy, xx-1, H, W)
    dx = 0.25 * (a2 + a4 - a0 - a6) + 0.5 * (a3 - a7)
    dy = 0.25 * (a6 + a4 - a0 - a2) + 0.5 * (a5 - a1)
    mag = tl.sqrt(dx * dx + dy * dy) * wt[None, :]
    angle = libdevice.atan2(dy, dx) * (4.0 / 3.141592653589793) + 8.0
    angle = angle - 8.0 * tl.floor(angle * 0.125)
    nc = (H // 4) * (W // 4)
    base = Out + (bi * nc + c) * 24
    for k in tl.static_range(8):
        dist = tl.abs(angle - k)
        vbin = tl.maximum(0.0, 1.0 - tl.minimum(dist, 8.0 - dist))
        tl.store(base + k, tl.sum(mag * vbin, 1), c < nc)
    my = tl.sum(y * wt[None, :], 1)
    mu = tl.sum(u * wt[None, :], 1)
    mv = tl.sum(v * wt[None, :], 1)
    tl.store(base + 8, my, c < nc)
    tl.store(base + 9, mu, c < nc)
    tl.store(base + 10, mv, c < nc)
    tl.store(base + 11, tl.sqrt(tl.maximum(0., tl.sum(y*y*wt[None, :],1)-my*my)), c < nc)
    tl.store(base + 12, tl.sqrt(tl.maximum(0., tl.sum(u*u*wt[None, :],1)-mu*mu)), c < nc)
    tl.store(base + 13, tl.sqrt(tl.maximum(0., tl.sum(v*v*wt[None, :],1)-mv*mv)), c < nc)
    p0, p1, p2, p3 = a0 >= y, a1 >= y, a2 >= y, a3 >= y
    p4, p5, p6, p7 = a4 >= y, a5 >= y, a6 >= y, a7 >= y
    n = p0.to(tl.int32) + p1 + p2 + p3 + p4 + p5 + p6 + p7
    t = ((p0 != p1).to(tl.int32) + (p1 != p2) + (p2 != p3) + (p3 != p4) +
         (p4 != p5) + (p5 != p6) + (p6 != p7) + (p7 != p0))
    lbp = tl.where(t <= 2, n, 9)
    for k in tl.static_range(10):
        tl.store(base + 14 + k, tl.sum((lbp == k) * wt[None, :],1), c < nc)


@triton.jit
def _patches(C, S, T, CY: tl.constexpr, CX: tl.constexpr, TILE: tl.constexpr):
    bi = tl.program_id(1)
    p = tl.program_id(0) * TILE + tl.arange(0, TILE)
    n = (CY - 3) * (CX - 3)
    valid = p[:, None] < n
    start = (bi * CY + p // (CX - 3)) * CX + p % (CX - 3)
    j = tl.arange(0, 128)
    y = j // 32
    x = j // 8 % 4
    k = j % 8
    base = C + (start[:, None] + (y * CX + x)[None, :]) * 24
    g = tl.load(base + k[None,:], valid, other=0.).to(tl.float32)
    w = tl.where((x==0) | (x==3), 0.7788, 1.) * tl.where((y==0) | (y==3), 0.7788, 1.)
    g *= w[None,:]
    clip = 0.20 * tl.sqrt(tl.sum(g*g, 1) + 0.0001)
    g = tl.minimum(g, clip[:,None])
    sift = tl.sqrt(g / (tl.sum(g,1) + 0.001)[:,None])
    tl.store(S + ((bi*n+p)*128)[:,None] + j[None,:], sift, valid)

    m = tl.arange(0, 64)
    y1, x1, ch = m // 16, m // 4 % 4, m % 4
    values = tl.load(C + (start[:,None] + (y1*CX + x1)[None,:])*24 + (8 + ch)[None,:],
                     valid, other=0.).to(tl.float32)
    light = tl.sum(tl.where(ch[None,:]==0, values, 0.), 1) / 16.
    values = tl.where(ch[None,:]==0, values - 0.55*light[:,None], values)
    vdest = T + ((bi*n+p)*144)[:,None]
    tl.store(vdest + m[None,:], values, valid)

    # Four 2x2 quadrants, each with 8 gradient, 10 LBP and 2 chroma-deviation bins.
    q = tl.arange(0, 128)
    quadrant, typ = q // 32, q % 32
    off = (quadrant // 2 * (2*CX) + quadrant % 2 * 2)[None,:]
    channel = tl.where(typ < 8, typ, tl.where(typ < 18, typ + 6, typ - 6))
    root = C + (start[:,None] + off)*24 + channel[None,:]
    mask = valid & (typ[None,:]<20)
    z = (tl.load(root,mask,other=0.).to(tl.float32) +
         tl.load(root+24,mask,other=0.).to(tl.float32) +
         tl.load(root+CX*24,mask,other=0.).to(tl.float32) +
         tl.load(root+(CX+1)*24,mask,other=0.).to(tl.float32)) * 0.25
    z = tl.where(typ[None,:] < 18, tl.sqrt(z), z)
    tl.store(vdest + (64 + quadrant*20 + typ)[None,:], z, mask)


def pyramid_sizes(h, w):
    return [(max(16, round(h / (4 * 2**(s/2))) * 4),
             max(16, round(w / (4 * 2**(s/2))) * 4)) for s in range(7)]


def descriptors(images, sizes):
    b = images.shape[0]
    raw = images.permute(0,3,1,2).float()
    for i, (h, w) in enumerate(sizes):
        if i == 0:
            im = images
        else:
            im = F.interpolate(raw, size=(h,w), mode='bilinear', align_corners=False,
                               antialias=True).permute(0,2,3,1).contiguous()
        cy, cx = h // 4, w // 4
        cells = torch.empty((b, cy*cx, 24), device=images.device, dtype=torch.float16)
        _cells[(triton.cdiv(cy*cx, 8), b)](im, cells, h,w,8)
        n = (cy-3)*(cx-3)
        shape = cells.new_empty((b,n,128))
        color = cells.new_empty((b,n,144))
        _patches[(triton.cdiv(n,4), b)](cells, shape, color, cy,cx,4)
        yield shape, color


def mirror_perms():
    orient = (4 - np.arange(8)) % 8
    sift = np.arange(128).reshape(4,4,8)[:,::-1,:][:,:,orient].reshape(-1)
    colors = np.arange(64).reshape(4,4,4)[:,::-1,:].reshape(-1)
    types = np.r_[orient, np.arange(8,20)]
    texture = np.arange(64,144).reshape(2,2,20)[:,::-1,:][:,:,types].reshape(-1)
    return sift, np.r_[colors,texture]
