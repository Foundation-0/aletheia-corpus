from common import *
sys.path.insert(0,str(DEST))
import gemma4_spheremap as rt
from torch.nn import functional as F
import quant_core as qc
def oracle(layer,start,end,dtype):
    data=layer.data[start:end]
    scales=layer.scales[start:end]
    if layer.kind==8:
        return (data.float()*scales.float()[:,None]).to(dtype)
    return qc.dequantize_tier2_tfp6_ih4(data,layer.aux[start:end],scales,out_dtype=dtype)
def cases(layer,sp):
    n,k=layer.data.size(0),sp.shape[1]
    rows=[]
    for dtype in (torch.float32,torch.bfloat16):
        xs=[torch.randn((m,k*2),device='cuda')[:,::2].to(dtype) for m in (1,2,5,17)]
        refs=[[] for x in xs]
        for i in range(0,n,4096):
            w=oracle(layer,i,i+4096,dtype)
            for x,chunks in zip(xs,refs):
                chunks.append(F.linear(x,w))
            del w
        for x,chunks in zip(xs,refs):
            actual=layer(x)
            ref=torch.cat(chunks,dim=-1)
            err=(actual.double()-ref.double()).abs().max().item()
            cos=F.cosine_similarity(actual.double(),ref.double()).min().item()
            passed=cos>0.9999 if dtype==torch.bfloat16 else err<1e-4 and cos>0.999999
            rows.append(dict(name=sp.name,shape=sp.shape,m=len(x),dtype=str(dtype),max_abs_err=err,min_cos=cos,passed=passed))
        if dtype==torch.bfloat16:
            x=xs[0].contiguous()
            stream=torch.cuda.Stream()
            stream.wait_stream(torch.cuda.current_stream())
            with torch.cuda.stream(stream):
                for _ in range(3): layer(x)
            torch.cuda.current_stream().wait_stream(stream)
            graph=torch.cuda.CUDAGraph()
            with torch.cuda.graph(graph,stream=stream):
                y=layer(x)
            x.neg_()
            graph.replay()
            check(torch.equal(y,layer(x)),sp.name+' graph')
    print(sp.name,max(r['max_abs_err'] for r in rows[:4]),min(r['min_cos'] for r in rows))
    return rows
def run(s,mode):
    model=rt.architecture(DEST)
    specs=list(rt.layout(model))
    results=[]
    seen=set()
    with safe_open(DEST/'model.safetensors',framework='pt') as ck:
        rt.inventory(specs,ck)
        for sp in specs:
            if sp.kind==16 or sp.shape in seen: continue
            seen.add(sp.shape)
            layer=rt.packed_module(ck,sp,'cuda')
            if sp.name==rt.PLE:
                check(layer.data.is_pinned() and layer.scales.is_pinned(), 'offload')
                # PLE only performs a lookup. Exercise its width on row tiles as a GEMV too.
                for i in range(0,sp.shape[0],16384):
                    tile=rt.PackedLinear(sp._replace(shape=(16384,sp.shape[1])),layer.data[i:i+16384].cuda(),layer.scales[i:i+16384].cuda(),None,torch.bfloat16)
                    for row in cases(tile,sp):
                        row['row_start']=i
                        results.append(row)
                    del tile
            elif sp.kind==8:
                results.extend(cases(rt.PackedLinear(sp,layer.data,layer.scales,None,torch.bfloat16),sp))
            else:
                results.extend(cases(layer,sp))
            del layer
    check(len(seen)==13,'distinct shapes')
    out=dict(cases=results,seed=20261226,reference='Independent sequential trellis decoder plus dense FP32 or BF16 linear in row tiles. W8 row scales. PLE width tested as a projection in 16384-row tiles. Actual lookup checked separately.',
        graph_replay_bf16_m1=True,runtime_sha256=sha(DEST/'gemma4_spheremap.py'),passed=all(r['passed'] for r in results))
    save('parity-'+mode+'.json',out)
    check(out['passed'],'kernel gate')
