"""Spark 180 projections + 36 gates + tied groupwise W8 head. Excludes activations, KV and norms."""
import torch,triton,time
import triton.language as tl

@triton.jit
def _head(X,Q,S,Y,K:tl.constexpr):
    row=tl.program_id(0)
    j=tl.arange(0,256)
    acc=tl.zeros((256,),tl.float32)
    for offset in range(0,K,256):
        idx=row*K+offset+j
        q=tl.load(Q+idx).to(tl.float32)
        s=tl.load(S+idx//64).to(tl.float32)
        w=(q*s).to(tl.float16).to(tl.float32).to(tl.bfloat16).to(tl.float32)
        acc+=w*tl.load(X+offset+j).to(tl.float32)
    tl.store(Y+row,tl.sum(acc,0))

def measure(m,rt,s,tel,arm):
    import gemma4_spheremap as gem
    items=[]
    for name,layer in m.named_modules():
        if not name.endswith('_proj'): continue
        if isinstance(layer,rt.PackedLinear):
            sp=gem.PackedSpec(name,(layer.out_features,layer.in_features),2,True,())
            layer=gem.PackedLinear(sp,layer.data,layer.scales,layer.aux,torch.bfloat16)
        x=torch.randn((1,layer.in_features),dtype=torch.bfloat16,device='cuda')
        items.append((layer,x))
    if len(items)!=216: raise ValueError(len(items))
    head=m.embedding
    hx=torch.randn((1,2560),device='cuda',dtype=torch.bfloat16)
    hy=hx.new_empty((131072,))
    def body():
        for mod,x in items: mod(x)
        _head[(131072,)](hx,head.data,head.scales,hy,2560,num_warps=4)
    st=torch.cuda.Stream()
    st.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(st):
        body()
    torch.cuda.current_stream().wait_stream(st)
    graph=torch.cuda.CUDAGraph()
    with torch.cuda.graph(graph,stream=st): body()
    for _ in range(8): graph.replay()
    torch.cuda.synchronize()
    start=time.monotonic()
    for _ in range(128): graph.replay()
    torch.cuda.synchronize()
    end=time.monotonic()
    s.through(end)
    tr=tuple(s.samples)
    tr=tr[max(i for i,x in enumerate(tr) if x.t<=start):next(i for i,x in enumerate(tr) if x.t>=end)+1]
    rep=tel.energy(tr,start,end,128,s.source)
    rep.update(window='Spark projection stream 128 CUDA graph replays',start=start,end=end,trace=tr,tok_s=128/(end-start),peak_mib=max(x.memory_mib for x in tr))
    print('projection',arm,rep['tok_s'],rep['nvml_avg_power_w'])
    return rep
