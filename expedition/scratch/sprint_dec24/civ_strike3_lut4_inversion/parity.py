import ast,json,sys,gc,os,hashlib
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
import torch
import lut4 as lut
from safetensors import safe_open
def check(ok,msg):
    if not ok: raise ValueError(msg)
def shapes():
    hub=Path.home()/'.cache/huggingface/hub'
    for tag,repo in [('spark_x26','XHToken--Spark-X2.6-4B'),('gemma4_e4b','google--gemma-4-E4B-it'),('qwen35_9b','Qwen--Qwen3.5-9B')]:
        folder=next((hub/('models--'+repo)/'snapshots').iterdir())
        if tag=='spark_x26':
            wm=json.loads((folder/'model.safetensors.index.json').read_text())['weight_map']
            keys=[k for k in wm if k.startswith('model.layers.0.') and k.endswith('proj.weight') and not k.endswith('.g_proj.weight')]
        else:
            inv=json.loads((base.parent/(tag+'_v2_release')/'inventory.json').read_text())
            keys=[k for k,o in inv.items() if o['codec']=='ih4']
            wm={k:inv[k]['shard'] for k in keys}
        seen=set()
        for k in keys:
            with safe_open(folder/wm[k],framework='pt') as f:
                shape=tuple(f.get_slice(k).get_shape())
                if shape not in seen:
                    seen.add(shape)
                    yield tag,k,f.get_tensor(k)
        check(len(seen)==dict(spark_x26=4,gemma4_e4b=11,qwen35_9b=5)[tag],seen)
def test():
    out=[]
    h=lut.had()
    levels=torch.tensor(lut.S63,device='cuda')
    for i,(tag,name,w) in enumerate(shapes()):
        n,k=w.shape
        d=lut.signs(k,777+i)
        z=((w.cuda().float()*d).view(-1,64)@h).view(n,k)
        q,s=lut.encode(z)
        # Independent least-squares iteration on the first 8 rows.
        a=z[:8].view(-1,64)
        t=a.square().mean(-1,True).sqrt().half().float()
        for j in range(4):
            ix=torch.bucketize(a/t.clamp_min(1e-8),(levels[:-1]+levels[1:])/2)
            c=levels[ix]
            if j<3: t=((a*c).sum(-1,True)/c.square().sum(-1,True)).half().float()
        check(torch.equal((ix[:,::2]+16*ix[:,1::2]).view(8,-1),q[:8]),name+' codes')
        check(torch.equal(t.view(8,-1),s[:8]),name+' scales')
        rotated=lut.unpack(q,s,levels)
        check(torch.equal(lut.native(q,s,d,torch.float32),((rotated.view(-1,64)@h).view(n,k)*d)) or
              (lut.native(q,s,d,torch.float32)-((rotated.view(-1,64)@h).view(n,k)*d)).abs().max()<1e-6,name+' inverse')
        del z
        for dtype in (torch.float32,torch.bfloat16):
            x=torch.randn(25,k*2,device='cuda')[:,::2].to(dtype)
            # Dense direct inverse transform and matrix product in double.
            ref=[]
            for tile in rotated.split(1024):
                native=(tile.double().view(-1,64)@h.double()).view(-1,k)*d
                ref.append(x.double()@native.T)
            ref=torch.cat(ref,1)
            for count in (1,2,5,17):
                actual=lut.fused(x[:count],d,q,s).double()
                err=(actual-ref[:count]).abs().max().item()
                cos=torch.nn.functional.cosine_similarity(actual,ref[:count]).min().item()
                rec=dict(model=tag,key=name,shape=[n,k],dtype=str(dtype),M=count,max_abs=err,min_cos=cos)
                check(err<2e-5 if dtype==torch.float32 else cos>.99999,rec)
                out.append(rec)

    return out
if __name__=='__main__':
    check(os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1','guard')
    check(not any(isinstance(n,ast.Assert) for f in base.glob('*.py') for n in ast.walk(ast.parse(f.read_text()))),'bare assert')
    torch.manual_seed(20261226)
    with torch.inference_mode(): rows=test()
    gc.collect()
    torch._C._cuda_clearCublasWorkspaces()
    torch.cuda.empty_cache()
    check(torch.cuda.memory_allocated()==0,'teardown')
    print(json.dumps(dict(rows=rows,cleanup_bytes=0,source=hashlib.sha256((base/'lut4.py').read_bytes()).hexdigest()),allow_nan=False))
