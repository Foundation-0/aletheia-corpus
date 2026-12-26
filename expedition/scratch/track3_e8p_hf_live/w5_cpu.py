"""Seeded, model-free preflight. Invoke with CUDA hidden and no Hub access."""
import ast
import hashlib
import json
import math
import os
import time
from pathlib import Path

import torch

import e8p_continuous_and_qat as w4
import w5_gpu as w5


def run():
    w5.require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "hide GPU before preflight")
    for f in (Path(__file__), Path(w5.__file__), Path(w4.__file__)):
        w5.require(not any(isinstance(x, ast.Assert) for x in ast.walk(ast.parse(f.read_text()))),
                   "bare assert")
    start = time.monotonic()
    torch.set_num_threads(4)
    gen = torch.Generator().manual_seed(71512)
    w4.torch = torch
    def normal(*s):
        return torch.randn(*s, generator=gen)
    # Correlated Gaussian features from eight latent factors plus independent noise;
    # calibration and held-out draws share the covariance, never the sample rows.
    mixing = normal(8, 64)/math.sqrt(8)
    def draw(n):
        return w4.fwht(normal(n,8) @ mixing + .2*normal(n,64))
    cal, test = draw(512), draw(512)
    h = cal.T @ cal / len(cal)
    g, o = normal(64,64), normal(64,64)
    o *= torch.where(torch.rand(o.shape, generator=gen) < .03, 8., 1.)
    w = w4.fwht(torch.cat((g,o)))
    books = w5.books(w4, "cpu")
    w5.require(hashlib.sha256(books[16].char().numpy().tobytes()).hexdigest() == w4.HASHES[16],
               "codebook mismatch")
    fac = {}
    for a in (.01,.15,0.):
        met, fb = w5.factors(h, a)
        ha = h.double() + a*h.double().diag().mean()*torch.eye(64).double()
        for j in range(0,64,8):
            b, r = slice(j,j+8), slice(j+8,None)
            f = torch.linalg.solve(ha[r,r], ha[r,b]).T if j<56 else ha[b,r]
            diag = ha[b,b]-f @ ha[r,b]
            w5.require(torch.allclose(fb[b,r].double(), f, atol=2e-6, rtol=2e-6)
                       and torch.allclose(met[j//8].double(), diag, atol=2e-6, rtol=2e-6),
                       "mismatch with trailing-system solve")
        fac[a] = met, fb
    _, null = w5.factors(torch.eye(64), 0.)
    w5.require(null.triu(1).count_nonzero().item() == 0, "spurious identity feedback")
    results = []
    for k,b in books.items():
        scale = (w.square().mean(1,keepdim=True).sqrt() *
                 {"int2":.50, "rect":.55, "ternary":1.22, 16:.26}[k]).half().float()
        u = w/scale
        quadratic = w5.project_setup(b)
        def selector(metrics):
            quad = quadratic(metrics)
            def pick(i, x, m):
                # Two-level argmin on GPU, materialized matrix on this tiny CPU fixture.
                ix = torch.addmm(quad[i], (-2*x) @ m, b.T).argmin(1)
                return b[ix]
            return pick
        def error(q):
            return ((w-q*scale) @ test.T).square().double().reshape(2,-1).sum(1)
        ids = torch.eye(8).expand(8,8,8)
        euc = selector(ids)
        rtn = error(torch.cat([euc(i,u[:,8*i:8*i+8],ids[i]) for i in range(8)],dim=1))
        for a,(met, fb) in fac.items():
            pick = selector(met)
            q = w5.solve(u, met, fb, pick, tile=32)
            loss = error(q)
            row = dict(kind=k, a=a, rtn_sse=rtn.tolist(), ldlq_sse=loss.tolist(),
                       reduction=(1-loss/rtn).tolist())
            if k == 16 and a == .01:
                nofb = error(torch.cat([pick(i,u[:,8*i:8*i+8],met[i]) for i in range(8)],dim=1))
                row["feedback_only_reduction"] = (1-loss/nofb).tolist()
            results.append(row)
    out = dict(seed=71512, devices=["cpu"], cases=["gaussian","gaussian+outliers"],
               bare_asserts=0, fixture_wall_s=time.monotonic()-start, arms=results)
    print(json.dumps(out,allow_nan=False),flush=True)
    w5.require(all(min(r["reduction"])>.30 and min(r.get("feedback_only_reduction",[1.]))>.30
                   for r in results), "30% held-out reconstruction gate failed")


if __name__ == "__main__":
    run()
