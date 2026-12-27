from quantize import *
from controls import ih4_fused
from dory_lut4 import PackedLinear

def benchmark(mods,x):
    # Rotate through eight distinct storage addresses for small matrices.
    for i in range(8): mods[i%len(mods)](x)
    torch.cuda.synchronize()
    measurements=[]
    for _ in range(7):
        a,b=torch.cuda.Event(enable_timing=True),torch.cuda.Event(enable_timing=True)
        a.record()
        for i in range(96): mods[i%len(mods)](x)
        b.record()
        b.synchronize()
        measurements.append(1000*a.elapsed_time(b)/96)
    return dict(median_us=float(__import__('statistics').median(measurements)),samples_us=measurements)
def parity(module,x,dense):
    expected=F.linear(x.float(),dense)
    z=module(x.float())
    err=(z-expected).norm()/expected.norm()
    cos=F.cosine_similarity(module(x).float(),expected,-1)
    check(err<2e-5 and cos.min()>0.9999,'GEMV mismatch')
    return dict(fp32_relative_rmse=err.item(),fp32_max_abs=(z-expected).abs().max().item(),bf16_cosine=cos.min().item())
def run(s,arm):
    srcs=Source()
    ih=safe_open(base/'model.safetensors',framework='pt')
    new=safe_open(tmp/'lut/model.safetensors',framework='pt')
    lut=new.get_tensor('lut4.levels').cuda()
    result={}
    for i,path,seed in projections(srcs):
        w=srcs[path+'.weight']
        n,k=w.shape
        shape=f'{n}x{k}'
        if shape in result: continue
        dense=nn.Linear(k,n,bias=False,device='meta')
        dense.weight=nn.Parameter(w.cuda(),requires_grad=False)
        spec=v2.PackedSpec(path,(n,k),2,True,())
        ihmod=v2.PackedLinear(spec,*[ih.get_tensor(path+'.'+suffix).cuda() for suffix in ('tfp6_coarse_u8','scales_f16','tfp6_fine_u8')],torch.bfloat16)
        proj=PackedLinear(*[new.get_tensor(path+'.'+suffix).cuda() for suffix in ('qindices_u4','scales_f16')],signvec(k,seed),lut,torch.bfloat16)
        x=torch.randn((1,k),device='cuda',dtype=torch.bfloat16)
        ref=expand(proj.data,proj.scales,proj.signs,lut,torch.float32,False)
        check(torch.equal(ref,proj.rows(0,n,torch.float32)),'dense fallback')
        a=parity(proj,x,ref)
        del ref
        b=parity(ih4_fused(ihmod),x,ihmod.decode_rows(0,n,torch.float32))
        row=dict(path=path,lut_parity=a,ih4_fused_parity=b)
        import copy
        for key,m in [('bf16',dense),('ih4',ihmod),('ih4_fused',ih4_fused(ihmod)),('lut',proj)]:
            replicas=[m]+[copy.deepcopy(m) for _ in range(min(7,16*2**20//(n*k)))]
            row[key]=benchmark(replicas,x)
            del replicas
        result[shape]=row
        print(shape,{key:round(row[key]['median_us'],2) for key in ('bf16','ih4','ih4_fused','lut')})
    save('micro.json',result)
