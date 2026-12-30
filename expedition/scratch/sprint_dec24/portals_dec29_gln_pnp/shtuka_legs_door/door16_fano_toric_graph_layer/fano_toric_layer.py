"""Door 16 modules. The deterministic core is independent of the benchmark wrapper."""
from random import Random

import torch
from torch import nn
from torch.nn import functional as F

from verify_door16_fano_toric_exact import LINES, STEP, CHI

ALPHA = float(STEP)
WIDTH = 42
HIDDEN = 4 * WIDTH // 3
HEADS = 3
ARMS = ("F", "A", "B", "C", "D")


def random_lines(seed):
    """Random regular simple hypergraph with a repeated pair and a missing pair."""
    rng = Random(seed + 16300)
    for _ in range(10000):
        slots = list(range(7))*3
        rng.shuffle(slots)
        lines = tuple(tuple(slots[i:i+3]) for i in range(0,21,3))
        if any(len(set(t)) != 3 for t in lines) or len({tuple(sorted(t)) for t in lines}) != 7:
            continue
        pairs = {tuple(sorted((a,b))) for t in lines for a in t for b in t if a != b}
        if len(pairs) < 21:
            return lines
    raise RuntimeError("could not sample non-Fano incidence")


class FanoToricApexLayer(nn.Module):
    """Parameter-free block core, any leading axes. Inputs have equal width 7B.

    layer(state, u, v) applies the driven shear to the cross message.
    layer(state, u, v, branch) adds the cross term to an external message
    (for example an attention or MLP update) inside the same gate.
    """
    def __init__(self, lines=LINES, chi=float(CHI)):
        super().__init__()
        bins = [[] for _ in range(7)]
        for i,j,k in lines:
            for a,b,c in ((i,j,k), (j,k,i), (k,i,j)):
                bins[c].append((a,b))
        if any(len(row) != 3 for row in bins):
            raise ValueError("expected 3 incidences per coordinate")
        pairs = [pair for row in bins for pair in row]
        self.register_buffer("left", torch.tensor([i for i,_ in pairs]))
        self.register_buffer("right", torch.tensor([j for _,j in pairs]))
        if chi not in (float(CHI),1.0):
            raise ValueError("only sealed gate and unipotent control supported")
        self.chi = chi

    def cross(self, u, v):
        if u.shape != v.shape or u.shape[-1] % 7 or u.shape[-1] == 0:
            raise ValueError("equal nonempty 7B width required")
        x, y = (t.unflatten(-1, (-1,7)) for t in (u,v))
        a, b = self.left, self.right
        minors = (x.index_select(-1,a)*y.index_select(-1,b)
                  - x.index_select(-1,b)*y.index_select(-1,a))
        return minors.unflatten(-1,(7,3)).sum(-1).flatten(-2)

    def advance(self, state, message):
        if state.shape != message.shape:
            raise ValueError("state and message must have equal shapes")
        x = state.unflatten(-1, (-1,7))
        y = torch.cat((x[..., :1] + ALPHA*x[..., 1:2], x[..., 1:]), -1)
        return self.chi*y.flatten(-2) + ALPHA*message

    def forward(self, state, u, v, branch=None):
        msg = self.cross(u,v)
        if branch is not None:
            if branch.shape != msg.shape:
                raise ValueError("hybrid branch shape")
            msg = msg + branch
        return self.advance(state, msg)


def rms(x):
    return x * torch.rsqrt(x.square().mean(-1, keepdim=True) + 1e-6)


class PairCell(nn.Module):
    """Same ordered two-token receptive field, trainable mix and readout in all arms."""
    def __init__(self, arm, seed):
        super().__init__()
        if arm not in ARMS:
            raise ValueError(arm)
        self.arm = arm
        d = WIDTH
        self.mix = nn.Linear(2*d,2*d,bias=False)
        self.merge = nn.Linear(2*d,d,bias=False)
        if arm == "A":
            self.mha = nn.MultiheadAttention(d, HEADS, bias=False, batch_first=True, dropout=0)
        else:
            self.uv = nn.Linear(d,2*HIDDEN,bias=False)
            self.out = nn.Linear(HIDDEN,d,bias=False)
            if arm != "B":
                self.core = FanoToricApexLayer(random_lines(seed) if arm == "C" else LINES,
                                               1.0 if arm == "D" else float(CHI))

    def forward(self, state, neighbor):
        d = WIDTH
        z = self.mix(torch.cat((rms(state), rms(neighbor)), dim=-1)).reshape(-1,2,d)
        if self.arm == "A":
            y = self.mha(z,z,z,need_weights=False)[0]
        else:
            u,v = self.uv(z).chunk(2, dim=-1)
            if self.arm == "B":
                latent = F.silu(u)*v
            else:
                latent = self.core.cross(u, v.flip(1))
            y = self.out(latent)
        message = self.merge(y.reshape(*state.shape[:-1], 2*d))
        if self.arm in ("A","B"):
            return state + ALPHA*message
        return self.core.advance(state, message)


class Reasoner(nn.Module):
    """T1 one edge, T2 left fold, T3 synchronous successor messages."""
    def __init__(self, task, arm, seed):
        super().__init__()
        self.task = task
        d = WIDTH
        # Initializing shared parts first reproduces them across arms.
        if task == "T1":
            self.embed = nn.Linear(7,d,bias=False)
            self.head = nn.Linear(d,d,bias=False)
        elif task == "T2":
            self.embed = nn.Linear(16,d,bias=False)
            self.start = nn.Parameter(torch.randn(d) / d**0.5)
            self.head = nn.Linear(d,24)
        elif task == "T3":
            self.embed = nn.Linear(3,d,bias=False)
            self.head = nn.Linear(d,4)
        else:
            raise ValueError(task)
        self.cell = PairCell(arm,seed)

    def forward(self, x, edges, supervise=False, probe=False):
        if probe and (self.task == "T1" or x.size(1) < 12):
            raise ValueError("drift probe requires at least 12 steps")
        features = self.embed(x)
        if self.task == "T1":
            # edges stores role -> storage position, never an orientation label.
            u,v,w = features.gather(1, edges[...,None].expand_as(features)).unbind(1)
            h = self.cell(ALPHA*u,v)
            score = (self.head(rms(h))*rms(w)).sum(-1)/WIDTH**0.5
            return torch.stack((-score,score),dim=1), h
        if self.task == "T2":
            h = ALPHA*self.start.expand(x.size(0),-1)
            outputs = []
            for step,token in enumerate(features.unbind(1),1):
                h = self.cell(h,token)
                if probe and step == 12:
                    early = h
                if supervise:
                    outputs.append(h)
            data = torch.stack(outputs,dim=1) if supervise else h
            result = self.head(rms(data)), h
            return (*result,early) if probe else result
        h = ALPHA*features
        gather = edges[...,None].expand_as(h)
        for step in range(1,x.size(1)+1):
            h = self.cell(h,h.gather(1,gather))
            if probe and step == 12:
                early = h
        # Source and target are marked by channels 1 and 2 respectively.
        source = (h*x[...,1:2]).sum(dim=1)
        result = self.head(rms(source)), h
        return (*result,early) if probe else result


def budget(task, arm, length, train):
    """Per-example forward scalar costs. MAC=2. Shape/loads/gathers are free here."""
    d, h = WIDTH, HIDDEN
    # RMS per vector: d squares, d reductions incl. divide, epsilon, rsqrt, d scales.
    norm = 3*d+2
    common = 2*norm + 2*(4*d*d + 8*d*d + 2*d*d)  # mix, token projections, merge
    if arm == "A":
        # 2 queries x 2 keys: QK and AV, query scaling, stable softmax
        interaction = 16*d + 2*d + 4*HEADS*5
    elif arm == "B":
        interaction = 2*h*6  # neg, exp, add, divide, SiLU product, value product
    else:
        interaction = 2*(h//7)*77  # 42 products, 21 subtractions and 14 sums
    update = 2*d if arm in ("A","B") else 3*d+2*(d//7)
    cell = common+interaction+update
    params = 10*d*d
    if task == "T1":
        params += 7*d+d*d
        cells = 1
        extra = 2*3*7*d+d+2*norm+2*d*d+2*d+1
    elif task == "T2":
        params += 16*d+d+24*(d+1)
        cells = length
        extra = 2*length*16*d+d+(length if train else 1)*(norm+2*d*24+24)
    else:
        params += 3*d+4*(d+1)
        cells = length**2
        extra = 2*length*3*d+length*d+(2*length-1)*d+norm+2*d*4+4
    return dict(params=params, cell_flops=cell, cells=cells, forward_flops=cells*cell+extra)
