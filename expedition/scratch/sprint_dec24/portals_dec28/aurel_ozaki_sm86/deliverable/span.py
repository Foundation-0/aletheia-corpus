"""Upper bound for any four-step linear channel system on Gaussian fields."""
import json
from pathlib import Path
import sys
import torch

sys.path.insert(0,str(Path(__file__).resolve().parent))
from wave import green, target


def bound(g):
    g = g.double()
    basis = torch.stack([torch.eye(64,dtype=g.dtype),g,g@g],dim=2)
    # Allow separate polynomial coefficients at each output site.
    rows = target.double().unsqueeze(-1)
    pred = basis @ torch.linalg.lstsq(basis,rows,driver='gelsd').solution
    cosine = pred.norm(dim=1)/rows.norm(dim=1)
    return (1-cosine.clamp(0,1).acos()/torch.pi).mean().item()


if __name__=='__main__':
    print(json.dumps({'aligned':bound(green)}))
    for seed in (11,22,33):
        rng = torch.Generator().manual_seed(seed+200)
        torch.randn(6144,64,generator=rng)
        perm = torch.randperm(64,generator=rng)
        print(json.dumps(dict(seed=seed,permuted=bound(green[perm][:,perm]))))
