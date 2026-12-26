"""Stage-1C numerical oracles, launch trace and guarded training benchmark."""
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
import crystalspinor_model_v1c as m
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
            check(path.isfinite().all() and (path[:,15,...,0,0]==1-m.LSB).all(), "zero store")
    return errors


import run_stage1c_rtx3080 as run


def cpu():
    check(os.environ.get("CUDA_VISIBLE_DEVICES")=="","disable CUDA for CPU checks")
    torch.set_num_threads(2)
    errors = parity(torch.device("cpu"))
    a,b = (Q(3,5),Q(4,5)),(Q(4,5),Q(-3,5))
    check(sum(x*y for x,y in zip(a,b))==0 and a[0]+b[0]==Q(7,5),"orthogonal witness")
    check((Q(8)-Q(1,2048))**2>32 and Q(7,5)>1,"Cauchy bound")
    # Rational determinant-one gauge for the exact pole with q=9/16.
    check(Q(4,3)*Q(3,4)==1 and Q(3,4)/Q(4,3)==Q(9,16),"SL lift")
    x = torch.linspace(-math.sqrt(32),math.sqrt(32),4096).reshape(128,32)
    check((m.q411(x)-x).abs().max()<=m.Q411/2,"Q4.11 range")
    y,s = m.pow2_q115(x,-1)
    check(((y-x).abs()<=s*m.LSB/2).all(),"row dyadic")
    check(1e-30>torch.finfo(torch.float32).tiny,"FTZ")
    zero = torch.zeros(3,2,2,requires_grad=True)
    for raw in (zero,zero+1e-21):
        psi = m.unit_spinor(raw)
        check((psi[:,0,0]==1).all() and torch.autograd.grad(psi.sum(),zero)[0].isfinite().all(),"pole")
    fit = run.bracket(-1.735,lambda state_gain,dt: -3+state_gain*dt)
    check(fit["brackets"] and abs(fit["selected"]["fit_lambda"]+1.735)<.002,"bisection")
    check(not run.bracket(-1,lambda state_gain,dt:-3)["brackets"],"ceiling")
    track = {}
    run.track_e(torch.device("cpu"),True,track,lambda:None)
    check(all(t["passed"] for t in track.values()) and len(track)==6,"track E")
    check(not torch.cuda.is_initialized(),"CPU isolation")
    print(json.dumps(dict(parity=len(errors),max_error=max(errors.values()),track_e=list(track),
                          invariants="PASS",cuda_initialized=False),sort_keys=True))


def trace(device):
    k = torch.randn(2,32,2,32,device=device)
    k = m.project_unit_sphere(k).requires_grad_()
    v = torch.randn(2,32,2,48,device=device,requires_grad=True)
    g = torch.full((2,32,2),.5,device=device,requires_grad=True)
    u = m.unit_spinor(torch.randn(2,32,5,2,2,device=device)).requires_grad_()
    b = torch.full((2,32,5,2),.1,device=device,requires_grad=True)
    p = u[:,0].detach().contiguous().requires_grad_()
    def call():
        y,f = kernels.pcs_wy_scan_triton(u,b,p)
        z,h = kernels.ewald_delta_triton(k,k,v,g)
        torch.autograd.grad((y,f,z,h),(u,b,p,k,v,g),tuple(torch.ones_like(x) for x in (y,f,z,h)))
    call()
    from torch.profiler import profile, ProfilerActivity
    with profile(activities=[ProfilerActivity.CPU,ProfilerActivity.CUDA]) as prof:
        call()
        torch.cuda.synchronize()
    names = [x.name for x in prof.events() if str(x.device_type).endswith("CUDA")]
    check(not any("bmm" in x.name.lower() or "cublas" in x.name.lower() for x in prof.events()),"bmm")
    scans = [n for n in names if any(key in n for key in ("_pcs_fwd","_pcs_bwd","_ewald"))]
    check(len(scans)==4,f"Expected four scan launches, got {names}")
    return scans


def gpu(device,data,sampler):
    data["errors"] = parity(device)
    data["launch_trace"] = trace(device)
    data["track_e"] = {}
    run.track_e(device,False,data["track_e"],lambda:None)
    train,cal,test,_ = run.corpus(False)
    glue = run.compile_glue()
    net,opt = run.training_pair("L1",101,device,glue)
    for i in range(3):
        run.train_update(net,opt,run.TASKS[i],101,i,train,device)
    torch.cuda.synchronize()
    start = time.monotonic()
    for i in range(3,21):
        run.train_update(net,opt,run.TASKS[i%3],101,i,train,device)
    torch.cuda.synchronize()
    end = time.monotonic()
    tokens = 18*32*256
    rate = tokens/(end-start)
    data["benchmark"] = dict(tokens_per_s=rate,stage1b=2650.88,speedup=rate/2650.88,
                             **run.energy(sampler.points,start,end,tokens))
    del net,opt
    gc_cpu = __import__("gc")
    gc_cpu.collect()
    torch.cuda.empty_cache()
    net = m.model_for("L1").to(device).eval()
    with torch.inference_mode():
        for mode in run.MODES:
            precision = run.Precision(mode)
            ids = torch.arange(64,device=device).reshape(2,32)
            state = net.embed(ids,precision.boundary)
            y = net.refine(state,state,precision.linear,precision.boundary,
                           mode=run.MODES[mode],audit=precision.audit)
            check(y.isfinite().all(),mode)
            data.setdefault("store_smoke",{})[mode] = precision.audit.report()
    check(rate>=50000,"profile before Phase B")


if __name__=="__main__":
    if len(sys.argv)==1:
        cpu()
    elif sys.argv[1] in ("--gpu","--worker"):
        result = run.guarded(__file__,ROOT/"STAGE1C_PHASE_A.json",gpu,260,"--worker" in sys.argv)
        if "--gpu" in sys.argv:
            print(len(result["errors"]),max(result["errors"].values()),result["benchmark"],
                  result["telemetry"],result["launch_trace"])
    else:
        raise ValueError("unknown argument")
