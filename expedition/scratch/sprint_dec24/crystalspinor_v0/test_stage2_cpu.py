"""Stage-2 CPU invariants and independent scan oracles."""
import json
import math
import os
from pathlib import Path
import sys
import time
from fractions import Fraction as Q

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import torch
import crystalspinor_model_v2 as m
import triton_crystalspinor_kernels as kernels


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def reference_pcs(u,b,p):
    path = []
    for t,(x,r) in enumerate(zip(u.unbind(1),b.unbind(1)),1):
        p = m.capply(m.pcs_matrices(x,r),p)
        path.append(m.hopf(p))
        if t%16 == 0:
            p = m.unit_spinor(p)
    return torch.stack(path,1), m.unit_spinor(p)


def reference_bank(k,q,v,g,i,decay):
    path = []
    for args in zip(*[x.unbind(1) for x in (k,q,v,g)]):
        y,i = m.ewald_write(*args,i,decay)
        path.append(y)
    return torch.stack(path,1),i


def parity(device):
    torch.random.default_generator.manual_seed(113)
    gpu = device.type == "cuda"
    errors = {}
    def record(key,err):
        errors[key] = float(err)
        check(errors[key]<1e-4, f"{key} max error {err}")
    for t in (5,32,37):
        def random(*shape):
            return torch.randn(*shape).to(device)
        u = m.unit_spinor(random(2,t,5,2,2))
        beta = m.stable_beta(random(2,t,5).abs()*.2, random(2,t,5)*.2)
        p = m.unit_spinor(random(2,5,2,2))
        for name,inputs in (("pcs",(u,beta,p)),("ewald",(m.project_unit_sphere(random(2,t,2,32)),
                            m.project_unit_sphere(random(2,t,2,32)),random(2,t,2,48)*.25,
                            random(2,t,2).sigmoid(),random(2,2,48,32)*.1))):
            decay = .85 if t==37 else 1.
            def reference(*xs):
                return reference_pcs(*xs) if name=="pcs" else reference_bank(*xs,decay)
            def scan(*xs):
                if name=="pcs":
                    return (kernels.pcs_wy_scan_triton if gpu else m.pcs_wy_scan_chunked)(*xs)
                return (kernels.ewald_delta_triton if gpu else m.ewald_delta_chunked)(
                    *xs[:4],m0=xs[4],alpha_recip=decay)
            inputs = [a.detach().requires_grad_() for a in inputs]
            out = scan(*inputs)
            grad = [random(*a.shape)*.125 for a in out]
            vjp = torch.autograd.grad(out,inputs,grad)
            for dtype in (torch.float32,torch.float64):
                xs = [x.detach().to(dtype).requires_grad_() for x in inputs]
                expected = reference(*xs)
                expected_grad = torch.autograd.grad(expected,xs,[a.to(dtype) for a in grad])
                for side,got,want in (("fwd",out,expected),("bwd",vjp,expected_grad)):
                    for j,(a,b) in enumerate(zip(got,want)):
                        record(f"{name}/{t}/{dtype}/{side}/{j}",(a.double()-b.double()).abs().max().item())
            if t==5:
                with torch.no_grad():
                    for j,g in enumerate(vjp):
                        direction = torch.randn_like(g)
                        direction /= direction.norm()
                        def loss(h):
                            ys = reference(*(x.detach().double()+(h*direction.double() if n==j else 0.)
                                             for n,x in enumerate(inputs)))
                            return sum((y*a.double()).sum() for y,a in zip(ys,grad))
                        slope = (loss(1e-5)-loss(-1e-5))/2e-5
                        record(f"{name}/finite_diff/{j}",abs((g.double()*direction).sum()-slope).item())
        matrix = m.pcs_matrices(m.unit_spinor(u.double()),beta.double())
        mat = torch.complex(*matrix.unbind(-3))
        det = torch.linalg.det(mat)
        record(f"det_raw/{t}",(det-(1-torch.view_as_complex(beta.double()))).abs().amax().item())
        record(f"det_SL/{t}",(torch.linalg.det(mat/det.sqrt()[...,None,None])-1).abs().amax().item())
    if gpu:
        zero = torch.zeros_like(p,requires_grad=True)
        y,f = kernels.pcs_wy_scan_triton(u,beta,zero)
        check(y.isfinite().all() and f.isfinite().all() and
              torch.autograd.grad(y.sum()+f.sum(),zero)[0].isfinite().all(), "zero PCS")
        mats = m.pcs_matrices(u,beta)
        for mode in (m.NEAREST,m.TRUNCATE,m.FEEDBACK):
            path,_ = m.pcs_recurrent(mats,zero.detach(),mode,16)
            check(path.isfinite().all() and (path[:,15,...,0,0]==m.RADIUS).all(), "zero store")
    return errors


import ast
import numpy as np
import run_stage2_rtx3080 as run
from test_stage1c_endpoints import cases


def cpu():
    check(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "disable CUDA for CPU checks")
    torch.set_num_threads(2)
    for path in [*ROOT.glob("*stage2*.py"), ROOT/"crystalspinor_model_v2.py"]:
        check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_text()))), str(path))
    errors = parity(torch.device("cpu"))
    counts = m.arm_counts()
    check(max(counts.values())/min(counts.values()) <= 1.05 and counts["L1"] == counts["L5"], "parity")
    net = m.model_for("L1")
    for block in net.blocks:
        check(bool((block.ewald_beta.bias == -4).all() and (block.mix_gate.sigmoid() == .5).all()), "init")
        x = torch.randn(2, 8, 192)
        changed = x.clone()
        changed[:, 5:] += 1
        check(torch.equal(block.convolve(x)[:, :5], block.convolve(changed)[:, :5]), "causality")
        check(torch.allclose(block.convolve(x)[:,1:], x[:,1:]+.5*x[:,:-1]), "binding")
    law = Q(2047, 2048)**960
    actual = (1 - 1/(1+math.exp(4))/32)**960
    check(law > Q(62,100) and actual < .62, "distinguish dyadic approximation")
    head = m.exit_stats(m.model_for("L5"))
    check(head["condition_number"] > 1 and abs(head["determinant"]-1) > 1e-4, "non-isometry")
    check(m.exit_stats(net)["condition_number"] == 1, "isometry")
    check(Q(1)-Q(1,32768)-Q(m.RADIUS)-Q(1,65536) == Q(1,65536), "feedback headroom")
    x = torch.tensor([-1., 1., 1.+2**-16])
    check((x >= -2).all() and (x < 2-m.Q214).all() and (x-m.q214(x)).abs().max() <= m.Q214/2, "sphere")
    x = cases("cpu")[:,None]
    y, scale = m.pow2_q115(x, -1)
    check(((x >= -scale) & (x <= scale*(1-m.LSB))).all() and
          ((x-y).abs() <= scale*m.LSB/2).all(), "linear endpoints")
    for dynamic in (True, False):
        audit = run.Audit()
        audit.dynamic = dynamic
        key = torch.ones(len(x),1,1,1)
        m.ewald_recurrent(key,key,x[:,None,None,:],key[...,0],key.new_zeros(len(x),1,1,1),
                          1.,m.NEAREST,audit)
        if dynamic:
            run.check_stores(audit.report())
        else:
            check(audit.report()["ewald_q411"]["saturation"] > 0, "overflow positive control")
    block = m.model_for("L4").blocks[0]
    x = torch.randn(2,4,192)
    def factors(gain, scale=1., dt=.5):
        return block.factors(x, x, None, m.direct_linear, m.identity_boundary, dt, scale, gain)
    u, _, rate = factors(1.)
    v, _, changed = factors(4.)
    check(torch.equal(rate, changed) and not torch.equal(u,v), "gain changes damping")
    check(torch.allclose(factors(4., 2.)[2], rate.square()), "alpha scaling")
    fit = run.bracket(-1.735, lambda alpha_scale,dt: -3 + alpha_scale*dt)
    check(fit["brackets"] and abs(fit["selected"]["fit_lambda"]+1.735)<.002, "bracket")
    n = torch.tensor([[0.,0.,1.]], dtype=torch.float64)
    s = torch.tensor([[60/109,0.,91/109]], dtype=torch.float64)
    mer,az = m.tangent_energy(n,s,torch.ones(1).double(),torch.ones(1).double()*2,1.)
    check(abs((mer+az).item()-18000/11881)<1e-14, "SpinorWY")
    for seed in run.SEEDS:
        x,y,p = run.training_batch("T2",seed,1,None)
        check(y.shape == p.shape == (32,8), "label count")
        for row,target,pos in zip(x,y,p):
            keys = row[pos]
            check(len(set(keys)) == len(set(pos)) == 8 and (row[pos-1]==112).all(), "queries")
            check(all(row[np.flatnonzero(row[:44]==k)[0]+1]==v for k,v in zip(keys,target)), "answers")
        x,y,p = run.training_batch("T3",seed,2,None)
        check((x[np.arange(32)[:,None],p] == 118).sum()==128 and y.size==256, "math layout")
    for task,case,batch,depths in run.eval_cases(101,run.corpus(False)[2],False):
        if task != "T1":
            check(len(batch[0])==256, case)
    track = {}
    run.track_e(torch.device("cpu"),False,track,lambda:None)
    check(len(track)==6 and all(t["passed"] for t in track.values()), "Track E")
    check(not torch.cuda.is_initialized(), "CPU isolation")
    print(json.dumps(dict(parity=len(errors),max_error=max(errors.values()),track_e=list(track),
                          counts=counts,dyadic_retention=float(law),sigmoid_retention=actual,
                          condition=head["condition_number"],invariants="PASS",cuda_initialized=False),
                     sort_keys=True))


if __name__=="__main__":
    cpu()
