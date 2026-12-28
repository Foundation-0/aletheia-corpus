"""CPU ablation on held-out 8 by 8 signed fields. No learned spatial edges."""
import json
import torch
from torch import nn

torch.set_num_threads(2)
cells = torch.arange(64)
dr, dc = [(v[:,None]-v).abs() for v in (cells//8,cells%8)]
dist = torch.maximum(dr,dc)
target = (dist == 2).float()
rays = ((dr==0)|(dc==0)|(dr==dc)) & (dist>0)
green = rays.float()*0.25**(dist-1)
green /= green.sum(1,keepdim=True)


def quant(w, export):
    scale = (w.detach().abs().max()/127).half().float()
    q = (w/scale).round().clamp(-127,127).to(torch.int8)
    rounded = q.float()*scale
    if export:
        return rounded
    return w+(rounded-w).detach()


def make(shape):
    return nn.Parameter(torch.randn(*shape)/shape[0]**0.5)


def forward(weights, x, g, gamma, export=False, direct=False):
    w = [quant(t,export) for t in weights]
    if len(w)==2:
        return (x @ w[0]).relu() @ w[1]
    # Propagate a basis of impulses once, then superpose each board.
    source = x if direct else torch.eye(64)
    u = source[:,:,None]*w[0]
    v = torch.zeros_like(u)
    for i in range(4):
        force = (g @ (u @ w[2+2*i])) @ w[3+2*i]
        u,v = u+0.5*v, gamma*v+force
    result = ((u+v) @ w[1]).squeeze(-1)
    return result if direct else x @ result


def trial(seed, arm):
    rng = torch.Generator().manual_seed(seed+200)
    x = torch.randn(6144,64,generator=rng)
    y = (x @ target > 0).float()
    perm = torch.randperm(64,generator=rng)
    g = green[perm][:,perm] if arm=='permuted' else green
    gamma = 1.0 if arm=='undamped' else 0.55
    torch.manual_seed(seed)
    shapes = ([(64,153),(153,64)] if arm=='dense' else
              [(1,200),(200,1)]+[(200,12),(12,200)]*4)
    weights = [make(s) for s in shapes]
    opt = torch.optim.Adam(weights,lr=0.004)
    for i in range(240):
        batch = torch.randint(4096,(128,),generator=rng)
        logits = forward(weights,x[batch],g,gamma)
        loss = nn.functional.binary_cross_entropy_with_logits(logits,y[batch])
        opt.zero_grad()
        loss.backward()
        opt.step()
    with torch.no_grad():
        logits = forward(weights,x[4096:],g,gamma,True)
        direct = forward(weights,x[4096:4104],g,gamma,True,True)
        torch.testing.assert_close(logits[:8],direct,atol=0.0002,rtol=0.0002)
        acc = (logits.gt(0)==y[4096:]).float().mean(1)
        return dict(seed=seed,arm=arm,bytes=sum(t.numel()+2 for t in weights),
                    accuracy=acc.mean().item(),board_se=acc.std().item()/len(acc)**0.5,
                    bce=nn.functional.binary_cross_entropy_with_logits(logits,y[4096:]).item(),
                    parity_max=(logits[:8]-direct).abs().max().item())


if __name__=='__main__':
    for seed in (11,22,33):
        for arm in ('damped','dense','undamped','permuted'):
            print(json.dumps(trial(seed,arm),allow_nan=False),flush=True)
