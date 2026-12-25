"""Post-campaign dyadic endpoint regression. Use the same GPU guard as Phase A."""
from pathlib import Path
import hashlib
import json
import os
import sys
import math

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import torch
import run_stage1c_rtx3080 as run
import crystalspinor_model_v1c as model


def cases(device):
    # Both poles and immediate FP32 neighbours for all plausible bank exponents.
    scales = torch.arange(-70,4,device=device,dtype=torch.float32).exp2()
    poles = torch.cat((-scales,scales*(1-model.LSB)))
    return torch.cat((poles,torch.nextafter(poles,torch.full_like(poles,math.inf)),
                      torch.nextafter(poles,torch.full_like(poles,-math.inf))))


def long_parity(device):
    from test_stage1c_kernels import reference_bank, reference_pcs
    torch.random.default_generator.manual_seed(202)
    errors = {}
    for t in (256,1024):
        def rand(*shape):
            return torch.randn(*shape).to(device)
        u = model.unit_spinor(rand(1,t,3,2,2))
        beta = model.stable_beta(rand(1,t,3).abs()*.1,rand(1,t,3)*.1)
        spin = model.unit_spinor(rand(1,3,2,2))
        k,q = [model.project_unit_sphere(rand(1,t,1,32)) for _ in range(2)]
        value = rand(1,t,1,32).tanh()
        gate = rand(1,t,1).sigmoid()
        bank = rand(1,1,32,32)*.05
        for name,inputs in (("pcs",(u,beta,spin)),("bank32",(k,q,value,gate,bank))):
            args = [x.requires_grad_() for x in inputs]
            ref = [x.detach().double().requires_grad_() for x in inputs]
            if name=="pcs":
                out = model.pcs_wy_scan_triton(*args)
                expected = reference_pcs(*ref)
            else:
                out = model.ewald_delta_triton(*args[:4],m0=args[4])
                expected = reference_bank(*ref,1.)
            w = [rand(*x.shape)/math.sqrt(t) for x in out]
            grad = torch.autograd.grad(out,args,w)
            gold = torch.autograd.grad(expected,ref,[x.double() for x in w])
            for side,result,target in (("fwd",out,expected),("bwd",grad,gold)):
                for i,(actual,want) in enumerate(zip(result,target)):
                    errors[f"{name}/{t}/{side}/{i}"] = (actual.double()-want).abs().amax().item()
    run.require(all(x<1.e-4 for x in errors.values()),str(errors))
    return errors


def verify(device,result,sampler):
    result["long_parity"] = long_parity(device)
    values = cases(device)
    n = len(values)
    keys = torch.zeros(n,1,1,32,device=device)
    keys[...,0] = 1
    val = values[:,None,None,None].expand(n,1,1,48).contiguous()
    bank = torch.zeros(n,1,48,32,device=device)
    audit = run.Audit()
    audit.dynamic = True
    y,m = model.ewald_recurrent(keys,keys,val,torch.ones_like(val[...,0]),bank,1.,model.NEAREST,audit)
    # Independent binary64 oracle using exact exponent extraction.
    def oracle(x):
        scale = math.ldexp(1.,math.frexp(abs(x))[1]-1)
        while x < -scale or x > scale*(1-model.LSB):
            scale *= 2
        return round(x*32768/scale)*scale*model.LSB
    expected = torch.tensor([oracle(x) for x in values.tolist()],dtype=torch.float64,
                            device=device)[:,None,None,None].expand_as(val)
    result["audit"] = audit.report()
    result["cases"] = n
    result["max_error"] = (y.double()-expected).abs().max().item()
    if result["max_error"]:
        bad = (y.double()!=expected).nonzero()[0].tolist()
        raise RuntimeError(f"Mismatch {bad} for {values[bad[0]]}: {y[tuple(bad)]} vs {expected[tuple(bad)]}")
    result["model_sha256"] = hashlib.sha256((HERE/"crystalspinor_model_v1c.py").read_bytes()).hexdigest()
    run.require(result["max_error"]==0 and not result["audit"]["ewald_pow2"]["saturation"]
                and not result["audit"]["ewald_pow2"]["nonfinite"],"endpoint mismatch")
    # Random nonorthogonal 1024-tick bank, using all heads and 48 value rows.
    torch.random.default_generator.manual_seed(1234)
    k,q = (model.project_unit_sphere(torch.randn(8,1024,4,32).to(device)) for _ in range(2))
    v = torch.rand(8,1024,4,48).to(device)*2-1
    g = torch.rand(8,1024,4).to(device)
    for dynamic in (True,False):
        audit = run.Audit()
        audit.dynamic = dynamic
        y,m = model.ewald_recurrent(k,q,v,g,k.new_zeros(8,4,48,32),1.,model.NEAREST,audit)
        info = audit.report()["ewald_pow2" if dynamic else "ewald_store"]
        result["row" if dynamic else "static"] = info
        run.require(info["nonfinite"]==info["saturation"]==0 and y.isfinite().all() and m.isfinite().all(),
                    "long-bank stress failed")


if __name__=="__main__":
    if os.environ.get("CUDA_VISIBLE_DEVICES")=="":
        v = cases("cpu")
        need = torch.maximum(v*(32768./32767.),-v)
        s = torch.ceil(need.log2()).exp2()
        s = torch.where(need>s,2*s,s)
        old = (v>s-s*model.LSB)|(v < -s)
        peak = torch.ceil(v.abs().log2()).exp2()
        corrected = torch.where((v>peak-peak*model.LSB)|(v < -peak),2*peak,peak)
        _,ref = model.pow2_q115(v.double().reshape(-1,1),-1)
        run.require(old.any() and torch.equal(corrected.double(),ref.flatten()),"pole regression")
        print(len(v),old.sum().item(),"old misses, zero corrected")
    else:
        data = run.guarded(__file__,HERE/"STAGE1C_ENDPOINTS.json",verify,100,"--worker" in sys.argv)
        if "--worker" not in sys.argv:
            print(json.dumps(data,indent=2))
