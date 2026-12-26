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


def scales(x):
    # Lloyd least squares for fixed levels, threshold 2s, six refinements like V5.
    a = x.abs()
    s = .625*a.mean(-1)
    for _ in range(6):
        level = 1. + 2.*(a >= 2*s[...,None])
        s = (a*level).sum(-1)/level.square().sum(-1)
    return s.clamp_min(2**-24).half()


def pivots(diag):
    panels = diag.view(-1,128)
    order = panels.sum(1).argsort(descending=True,stable=True)
    local = panels.argsort(dim=1,descending=True,stable=True)
    return (128*order[:,None]+local[order]).flatten()


def factor(gram):
    """G[p,p] = D^1/2 U U^T D^1/2, so R = inv(U) D^-1/2."""
    p = pivots(gram.diagonal())
    g = gram.index_select(0,p).index_select(1,p)
    scale = g.diagonal().rsqrt()
    g.mul_(scale[:,None]).mul_(scale[None,:])
    upper = torch.linalg.cholesky(g.flip((0,1))).flip((0,1))
    r = torch.eye(len(g),device=g.device,dtype=g.dtype)
    torch.linalg.solve_triangular(upper,r,upper=True,out=r)
    return r.mul_(scale[None,:]).contiguous(),p


def turing(x,H):
    z = (x.float().reshape(-1,128)@H).view_as(x)
    gram = z.T@z/len(x)
    gram.diagonal().add_(.01*gram.diagonal().mean())
    return factor(gram)


def restore(c,s,p):
    groups = p.view(-1,128)//128
    if not torch.equal(groups,groups[:,:1].expand_as(groups)):
        raise RuntimeError("mixed groups")
    return c.index_select(1,p.argsort()),s.index_select(1,groups[:,0].argsort())


def encode(w,H,R,p=None):
    n,k = w.shape
    a = (w.float().reshape(-1,128)@H).view(n,k)
    if p is not None:
        a = a.index_select(1,p)
    codes = torch.empty_like(a,dtype=torch.uint8)
    errors = a.new_empty((n,128))
    panels = []
    for i in range(0,k,128):
        scale = scales(a[:,i:i+128])
        panels.append(scale)
        _feedback[(n,)](a[:,i:],R[i:,i:],scale,codes[:,i:],errors,k,num_warps=1,num_stages=2)
        if i+128 < k:
            a[:,i+128:].addmm_(errors,R[i:i+128,i+128:],alpha=-1.)
    s = torch.stack(panels,1)
    if p is not None:
        codes,s = restore(codes,s,p)
    packed = pack(codes.T)
    if not torch.equal(unpack(packed),codes.T):
        raise RuntimeError("Q2 round trip")
    return packed,s.T.contiguous()
