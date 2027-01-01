"""Fisher statistics of local patches and of spatial visual-word histograms."""
from pathlib import Path

import numpy as np
import torch

if __package__:
    from .local_features import descriptors, pyramid_sizes
else:
    from local_features import descriptors, pyramid_sizes

GRID = 12
LEVEL_MASS = (23,20,17,14,12,9,5)
WINDOWS = (2,4,6,8,10,12)


def centered_basis(x, y, s, weight):
    h = torch.stack([x,y,s,x*x,y*y,s*s,x*y,x*s,y*s,x*(x*x-.6),y*(y*y-.6),
                     (x*x-1/3)*y,(y*y-1/3)*x,(x*x-1/3)*s,(y*y-1/3)*s],1)
    signs = [ -1,1,1,1,1,1,-1,-1,1,-1,1,1,-1,1,1 ]
    # Include the reflected grid when measuring population mean and variance.
    sign = h.new_tensor(signs)
    m = (weight[:,None]*h).sum(0)/weight.sum()
    z = h - m * ((sign+1)*.5)
    z = z * ((weight[:,None]*z.square()).sum(0)/weight.sum()).clamp_min(.015).rsqrt()
    return z, sign


def geometry(sizes, device):
    coords = []
    for level, (h,w) in enumerate(sizes):
        cy,cx = h//4,w//4
        y,x = torch.meshgrid(torch.arange(cy-3,device=device),
                             torch.arange(cx-3,device=device), indexing='ij')
        x = (x.flatten()+2)/cx
        y = (y.flatten()+2)/cy
        mass = torch.full_like(x, 10*LEVEL_MASS[level]/len(x))
        coords.append(torch.stack([x,y,torch.full_like(x,level/3-1),mass],1))
    x,y,s,wt = torch.cat(coords).T
    basis, signs = centered_basis(2*x-1,2*y-1,s,wt)
    # Bilinear spatial binning with nearest-boundary extension.
    xx, yy = (x*GRID-.5).clamp(0,GRID-1), (y*GRID-.5).clamp(0,GRID-1)
    ix,iy = xx.long(),yy.long()
    dx,dy = xx-ix,yy-iy
    grid = torch.zeros((len(x),GRID*GRID),device=device)
    for bx in [0,1]:
        for by in [0,1]:
            i = (iy+by).clamp_max(GRID-1)*GRID + (ix+bx).clamp_max(GRID-1)
            a = (dx if bx else 1-dx) * (dy if by else 1-dy)
            grid.scatter_add_(1,i[:,None],a[:,None])
    return wt.half(), basis.half(), signs, grid.half()


def region_geometry(device):
    # Each row integrates into one of the four quadrants of a region window.
    gy,gx = torch.meshgrid(torch.arange(GRID,device=device),torch.arange(GRID,device=device),
                           indexing='ij')
    masks,coords = [],[]
    for size in WINDOWS:
        yy,xx = torch.meshgrid(torch.arange(GRID-size+1,device=device),
                               torch.arange(GRID-size+1,device=device),indexing='ij')
        xx,yy = xx.flatten(),yy.flatten()
        x = (xx+size/2)/GRID
        y = (yy+size/2)/GRID
        # Keep large fields of view represented despite having fewer positions.
        wt = torch.full_like(x, 1000./(len(WINDOWS)*(len(x)**.6)))
        coords.append(torch.stack([x,y,torch.full_like(x,(size-7)/5),wt],1))
        relx,rely = gx.flatten()[None,:]-xx[:,None],gy.flatten()[None,:]-yy[:,None]
        quads = []
        for by in [0,1]:
            for bx in [0,1]:
                half = size//2
                quads.append((relx >= bx*half) & (relx < (bx+1)*half) &
                             (rely >= by*half) & (rely < (by+1)*half))
        masks.append(torch.stack(quads,1).reshape(-1,GRID*GRID))
    x,y,s,wt = torch.cat(coords).T
    wt = 1000 * wt / wt.sum()
    b,sign = centered_basis(2*x-1,2*y-1,s,wt)
    return torch.cat(masks).half(), (wt.half(),b.half(),sign,None)


class Mixture:
    def __init__(self,file,device):
        with np.load(file) as z:
            data = {k:torch.from_numpy(z[k]).to(device) for k in z}
        self.P = data['P'].half()
        self.bias = data['bias'].half()
        self.mu,self.var,self.prior,self.sign = (data[k] for k in ('mu','var','prior','signs'))
        inv = self.var.reciprocal()
        a = self.mu * inv
        c = -.5 * inv
        self.A = torch.cat([torch.cat([a,a*self.sign],0),torch.cat([c,c],0)],1).T.contiguous().half()
        self.offset = (self.prior.log()-.5*(self.mu.square()*inv+self.var.log()).sum(1)).repeat(2).half()
        self.k,self.d = self.mu.shape

    def project(self, raw):
        b,n,d = raw.shape
        return torch.addmm(self.bias, raw.reshape(b*n,d), self.P).clamp_(-6,6).view(b,n,-1)

    def encode(self, x, geom, need_global=True):
        wt,basis,locsign,grid = geom
        b,n,d = x.shape
        xx = torch.cat([x,x.square()],2)
        logits = torch.addmm(self.offset, xx.reshape(b*n,2*d), self.A)
        p = logits.view(b,n,2*self.k).softmax(2) * wt.view(1,n,1)
        pt = p.transpose(1,2)
        spatial = torch.matmul(grid.T, p) if grid is not None else None
        if not need_global:
            return None, spatial
        mass = p.sum(1,dtype=torch.float32)
        mom = torch.bmm(pt,xx).float()
        loc = torch.matmul(pt,basis).float()
        m1,m2 = mass.chunk(2,dim=1)
        a,z = mom.chunk(2,dim=1)
        g1,g2 = loc.chunk(2,dim=1)
        m = m1 + m2
        s1 = a[:,:,:d] + z[:,:,:d]*self.sign
        s2 = a[:,:,d:] + z[:,:,d:]
        mean = (s1 - m[:,:,None]*self.mu) * self.var.rsqrt()
        var = ((s2 - 2*self.mu*s1 + self.mu.square()*m[:,:,None]) / self.var -
               m[:,:,None])
        l = torch.cat([(m - 1000*self.prior)[:,:,None],g1+g2*locsign],2)
        mult = self.prior.rsqrt()[None,:,None]
        return torch.cat([power_normalize(v*mult) for v in [mean,var,l]],1), spatial


def power_normalize(v):
    b = v.shape[0]
    x = v.reshape(b,-1)
    x = x.sign() * x.abs().sqrt()
    return (x * (x.square().mean(1,keepdim=True)+1.e-10).rsqrt()).half()


def region_input(maps, masks):
    parts = []
    for hist in maps:
        b,_,k = hist.shape
        h = (masks @ hist).float().clamp_min_(0.)
        h = (h/(h.sum(2,keepdim=True)+1.e-6)).sqrt_()
        parts.append(h.view(b,-1,4,k).half())
    # Consecutive quadrants, each containing both oriented vocabularies.
    return torch.cat(parts,3).flatten(2)


def region_perm(ks):
    v = np.concatenate([sum(2*t for t in ks[:i])+np.r_[np.arange(k,2*k),np.arange(k)]
                        for i,k in enumerate(ks)])
    index = np.arange(4*len(v)).reshape(2,2,len(v))
    return index[:,::-1,:][:,:,v].reshape(-1)


class Encoder:
    def __init__(self,directory,device='cuda'):
        directory = Path(directory)
        self.device = device
        self.words = [Mixture(directory/(s+'.npz'),device) for s in ['shape','color']]
        regfile = directory/'region.npz'
        self.region = Mixture(regfile,device) if regfile.exists() else None
        self.masks,self.rgeo = region_geometry(device)
        self.cache = {}

    def local(self, images, global_features=True, cache=True):
        sizes = pyramid_sizes(*images.shape[1:3])
        key = tuple(sizes)
        geo = self.cache.get(key)
        if geo is None:
            geo = geometry(sizes,self.device)
            if cache:
                self.cache[key] = geo
        patches = [[],[]]
        for pair in descriptors(images,sizes):
            for stream,model,x in zip(patches,self.words,pair):
                stream.append(model.project(x))
        features,maps = [],[]
        for word,p in zip(self.words,patches):
            feat,hist = word.encode(torch.cat(p,1),geo,global_features)
            features.append(feat)
            maps.append(hist)
        return features, region_input(maps,self.masks)

    def features(self, images, cache=True):
        features, reg = self.local(images,cache=cache)
        if self.region is not None:
            x = self.region.project(reg)
            features.append(self.region.encode(x,self.rgeo)[0])
        return features
