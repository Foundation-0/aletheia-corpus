"""Stage-2B CPU invariants and independent scan oracles."""
import json
import math
import os
from pathlib import Path
import sys
from fractions import Fraction as Q

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import torch
import crystalspinor_model_v2b as m


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


from test_stage2_cpu import parity
import ast
import numpy as np
import run_stage2b_rtx3080 as run
from test_stage1c_endpoints import cases


def initial_lambdas(device):
    cal = run.corpus(False)[1]
    result = {}
    for seed in run.SEEDS:
        ids = run.probe_ids("T1", seed, cal, device, True)
        row = result[str(seed)] = {}
        for arm, limit in (("L1", -.25), ("L4", -.50)):
            torch.random.default_generator.manual_seed(seed)
            net = m.model_for(arm).to(device).eval()
            value = run.recovery(net, ids, {})
            check(value is not None and value < limit, f"lambda_init {arm}/{seed}: {value}")
            row[arm] = value
    return result


def gradient_probe(net):
    # Isolate only the direct path by holding PCS fixed. Use a real delta read.
    b = net.blocks[0]
    x = net.embed(torch.from_numpy(run.training_batch("T2",101,1,None)[0][:4]))
    k,q,v,g = b.bank_inputs(x, m.direct_linear, m.identity_boundary)
    read,_ = m.ewald_delta_chunked(k,q,v,g)
    out = b.mix(x.detach().unflatten(-1,(-1,3)), m.direct_linear, m.identity_boundary, read)
    upstream = torch.randn_like(out)
    dr,*params = torch.autograd.grad(out, (read, b.ewald_res_proj.weight, b.ewald_k.weight,
                                            b.ewald_q.weight, b.ewald_v.weight), upstream)
    gain = (dr.norm()/upstream.norm()).item()
    check(gain >= 10*.052 and all(0 < p.norm() < math.inf for p in params), "direct VJP")
    return dict(read_to_workspace_vjp_gain=gain, relative_to_field_snr=gain/.052,
                projection_k_q_v_norms=[p.norm().item() for p in params])


@torch.inference_mode()
def store_probe(net):
    result = {}
    for mode in run.MODES:
        p = run.Precision(mode)
        x = net.embed(torch.arange(64).view(2,32), p.boundary)
        state = x
        for _ in range(4):
            state = net.refine(state, x, p.linear, p.boundary, mode=run.MODES[mode], audit=p.audit)
        net.readout(state, None, p.linear, p.boundary)
        sites = p.audit.report()
        run.check_stores(sites)
        if run.MODES[mode]:
            limits = dict(sphere_workspace=2-m.Q214, pcs_initial=1-m.LSB, pcs_store=1-m.LSB)
            if mode != "row_pow2":
                limits["ewald_q411"] = 8-m.Q411
            margins = {k:limit-sites[k]["pre_store_peak"] for k,limit in limits.items()}
            check(min(margins.values()) > 0, "store headroom")
            result[mode] = margins
    return result


def cpu():
    check(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "disable CUDA for CPU checks")
    torch.set_num_threads(2)
    for path in [*ROOT.glob("*stage2*.py"), ROOT/"crystalspinor_model_v2b.py"]:
        check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(path.read_text()))), str(path))
    errors = parity(torch.device("cpu"))
    counts = m.arm_counts()
    check(max(counts.values())/min(counts.values()) <= 1.05 and counts["L1"] == counts["L5"], "parity")
    lambdas = initial_lambdas(torch.device("cpu"))
    torch.random.default_generator.manual_seed(101)
    net = m.model_for("L1")
    transfer = gradient_probe(net)
    margins = store_probe(net)
    check(1 - .35*math.sqrt(3) - math.sqrt(3)*m.Q214/2 > .39, "origin margin")
    for block in net.blocks:
        check(bool((block.ewald_beta.bias == -2).all() and (block.mix_gate.sigmoid() == .5).all()), "init")
        x = torch.randn(2, 8, 192)
        changed = x.clone()
        changed[:, 5:] += 1
        check(torch.equal(block.convolve(x)[:, :5], block.convolve(changed)[:, :5]), "causality")
        check(torch.allclose(block.convolve(x)[:,1:], (2*x[:,1:]+x[:,:-1])/3, atol=1e-6), "binding")
        shifted = block.key_input(x)
        check(torch.equal(shifted[:,1:], x[:,:-1]) and not shifted[:,0].any(), "lag-1")
        check(torch.equal(block.key_input(x[:,4:5], x[:,1:4]), x[:,3:4]), "event lag")
        k, q, v, _ = block.bank_inputs(x, m.direct_linear, m.identity_boundary)
        check(torch.equal(k, m.project_unit_sphere(block.ewald_k(shifted).reshape_as(k))), "key wiring")
        check(torch.equal(q, m.project_unit_sphere(block.ewald_q(x).reshape_as(q))), "query wiring")
        check(torch.equal(v, m.stereographic_to_s2(block.ewald_v(x)).reshape_as(v)), "value wiring")
        with torch.no_grad():
            for conv in (block.local, block.ewald_k_conv):
                conv.weight.uniform_(-10, 10)
                check(block.taps(conv).abs().sum(-1).max() <= 1+2e-7, "tap bound")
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
        if task != "T1" or case=="1024":
            check(len(batch[0])==256, case)
    track = {}
    run.track_e(torch.device("cpu"),False,track,lambda:None)
    check(len(track)==6 and all(t["passed"] for t in track.values()), "Track E")
    check(not torch.cuda.is_initialized(), "CPU isolation")
    print(json.dumps(dict(parity=len(errors),max_error=max(errors.values()),track_e=list(track),
                          counts=counts,lambda_init=lambdas,gradient=transfer,margins=margins,
                          lag1_exact=True,bare_asserts=0,
                          condition=head["condition_number"],invariants="PASS",cuda_initialized=False),
                     sort_keys=True))


if __name__=="__main__":
    cpu()
