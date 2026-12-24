"""Post-freeze engineering diagnostic only. No fitting or gate substitution."""
import json
from pathlib import Path
import random
import sys
import time
import os
import gc

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(1, str(Path(__file__).resolve().parent.parent))
from inventory import check,save,digest
import torch
import torch.nn.functional as F
from port import Trunk, norm, generate, safe, BF, D
from safetensors.torch import load_file


@torch.no_grad()
def run():
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1','guard')
    torch.manual_seed(328)
    torch.cuda.set_per_process_memory_fraction(.89)
    torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
    torch.set_num_threads(2)
    primary = json.loads(Path('../results.json').read_text())
    check(digest('../fit.safetensors')==primary['fit_sha'],'fit')
    fit = load_file('../fit.safetensors',device='cuda:0')
    net = Trunk()
    for l in range(1,24):
        basis = fit[f'basis{l}']
        net.basis[l] = ((basis.float().T@net.layers[l][1][1024:].float()).to(BF),basis)
    heads = {False:fit['schur']}
    inp = torch.tensor([r['prefix'] for r in json.loads(Path('../inventory.json').read_text())],device=D)
    # Use identical 4x193 GEMMs for all lookup rows. RoPE stays position-dependent.
    ln,w,b,*_ = net.layers[0]
    n = net.e.size(0)
    torch.cuda.synchronize()
    t0 = time.perf_counter_ns()
    table = torch.empty(n,w.size(0),device=D,dtype=BF)
    for j in range(0,n,772):
        safe()
        ids = (torch.arange(772,device=D)+j).clamp_max(n-1).view(4,193)
        qkv = F.linear(norm(net.e[ids],ln),w,b)
        table[j:j+772].copy_(qkv.flatten(0,1)[:n-j])
    net.lookup = table
    torch.cuda.synchronize()
    build_ns = time.perf_counter_ns()-t0
    rng = random.Random(328)
    arms = ['schur','cache','refresh']
    dev = []
    for arm in arms:
        generate(net,inp[256:260],arm,heads,328,dev if arm=='cache' else None)
    print('table ns',build_ns,'dev',dev,flush=True)
    batches = []
    for i,batch in enumerate(primary['batches']):
        prefix = inp[batch['group']]
        order = rng.sample(arms,3)
        out = {arm:generate(net,prefix,arm,heads,328+4*i) for arm in order}
        audit = []
        checked = generate(net,prefix,'cache',heads,328+4*i,audit)
        check(checked['pred']==out['cache']['pred'] and checked['picks']==out['cache']['picks'],'cache audit')
        batches.append(dict(group=batch['group'],order=order,arms=out,drift=audit))
        if i%16==0:
            print('paired groups',i+1,flush=True)
    return dict(build_ns=build_ns,bytes=table.numel()*2,dev=dev,batches=batches,peak=torch.cuda.max_memory_allocated(),
                reserved=torch.cuda.max_memory_reserved(),fit_sha=digest('../fit.safetensors'))


if __name__ == '__main__':
    result = run()
    gc.collect()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()
    result['exit_allocated'] = torch.cuda.memory_allocated()
    save('results.json',result)
    print('exit allocation',result['exit_allocated'],flush=True)
