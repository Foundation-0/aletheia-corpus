"""Packed v4 projection with an optional sparse second plane."""
import ctypes as c
import json
from pathlib import Path
import sys
import torch
from safetensors import safe_open

sys.path.insert(0,str(Path(__file__).resolve().parent))
from bench import Meter, check, P, I


def main(packed,original):
    torch.cuda.set_per_process_memory_fraction(.45)
    torch.manual_seed(83)
    torch.set_float32_matmul_precision('highest')
    path = 'model.layers.1.mixer.down_proj'
    book = json.loads((packed/'config.json').read_text())['lut4_config']
    levels = torch.tensor(book['books'][path],dtype=torch.half,device='cuda')
    with safe_open(packed/'model.safetensors',framework='pt') as f:
        codes = f.get_tensor(path+'.qindices_u4').cuda()
        scales = f.get_tensor(path+'.scales_f16').cuda()
    with safe_open(original/'model-00001-of-00002.safetensors',framework='pt') as f:
        w = f.get_tensor(path+'.weight').cuda().float()
    n,k = w.shape
    seed = book['diagonal_seeds'][path]
    bits = torch.randint(0,2,(k,),generator=torch.Generator().manual_seed(seed))
    signs = (bits*2-1).half().cuda()
    idx = torch.stack([codes&15,codes>>4],dim=-1)
    q = (levels[idx.long()].reshape(-1,64)*scales.view(-1,1)).float()
    for offset in (1,2,4,8,16,32):
        u,v = q.reshape(-1,2,offset).unbind(1)
        q = torch.stack([u+v,u-v],dim=1)
    q = q.view(n,k)*signs.float()/8
    packet = codes.view(n//4,4,k//1024,4,128).permute(0,2,4,3,1).contiguous()
    lib = c.CDLL('./build/dory.so')
    lib.rotate_inputs.argtypes = [P]*3+[I,I,P]
    lib.multi.argtypes = [P]*5+[I]*3+[P]
    lib.correct.argtypes = [P]*4+[I]*4+[P]
    meter = Meter()
    x = torch.randn(256,k,device='cuda').bfloat16()
    target = x.double() @ w.double().T
    for arm in ('turbo','tail','norm'):
        score = ((w-q) if arm=='tail' else w).square().sum(1)
        ids = score.topk(n//50).indices.sort().values
        e = (w-q)[ids].half()
        ids = ids.int()
        extra = 0 if arm=='turbo' else 2*e.numel()+4*len(ids)
        for m in (1,8):
            tmp = torch.empty(m,k,device='cuda')
            y = torch.empty(m,n,device='cuda',dtype=torch.bfloat16)
            def run(a):
                check(lib.rotate_inputs(a.data_ptr(),signs.data_ptr(),tmp.data_ptr(),k,m,None))
                check(lib.multi(tmp.data_ptr(),packet.data_ptr(),scales.data_ptr(),
                                levels.data_ptr(),y.data_ptr(),n,k,m,None))
                if arm=='turbo':
                    return y
                z = y.float()
                check(lib.correct(a.half().data_ptr(),e.data_ptr(),ids.data_ptr(),z.data_ptr(),
                                  m,n,k,len(ids),None))
                return z.bfloat16()
            z = torch.cat([run(a).clone() for a in x.split(m)])
            if arm=='turbo':
                torch.testing.assert_close(z.float(),x.float() @ q.T,rtol=.005,atol=.0001)
            else:
                dense = q.clone()
                dense[ids.long()] += e.float()
                torch.testing.assert_close(z.float(),x.float() @ dense.T,rtol=.011,atol=.005)
            def repeat(count):
                for _ in range(count):
                    run(x[:m])
            for trial in range(3):
                r = meter.time(repeat)
                r.update(arm=arm,trial=trial,m=m,n=n,k=k,extra=extra,baseline=n*k*34//64,
                         l2=((z.double()-target).norm()/target.norm()).item(),
                         gflop_j=r['count']*2*m*n*k/1e9/r['energy_j'])
                print(json.dumps(r,allow_nan=False),flush=True)


if __name__=='__main__':
    main(*map(Path,sys.argv[1:]))
