"""Verify and batch the exact FP32 arithmetic of the staged IH-4 decode path."""
from common import *
import ctypes as ct
import functools
from types import MethodType
from collections import defaultdict

lib=ct.CDLL(str(TMP/'ih4_exact.so'))
gemm=lib.gemm
gemm.restype=ct.c_int
gemm.argtypes=[ct.c_void_p]*3+[ct.c_int]*3+[ct.c_void_p,ct.c_int]

def operands(layer,x):
    _,rotate_x,_,_=rt.cuda_kernels()
    a=torch.empty_like(x,dtype=torch.float32,memory_format=torch.contiguous_format)
    rotate_x[(x.numel()//64,)](x.contiguous(),a,num_warps=1)
    w=rt.decode_block(layer.data,layer.scales,layer.aux,2,False,torch.float32)
    return a,w

def multiply(a,w,width):
    n,k=w.shape
    m=a.numel()//k
    y=torch.empty((*a.shape[:-1],n),device=a.device,dtype=torch.bfloat16)
    status=gemm(a.data_ptr(),w.data_ptr(),y.data_ptr(),m,n,k,torch.cuda.current_stream().cuda_stream,width)
    check(status==0,('dot product',status,m,n,k))
    return y

def fast(layer,x,table):
    if x.dtype!=torch.bfloat16 or x.numel()//x.size(-1)%128: return layer._gemv(x)
    a,w=operands(layer,x)
    return multiply(a,w,table[str(w.shape[1])])

def install(m):
    r=read('replay.json')
    check(sha('ih4_exact.cu')==r['source_sha256'] and sha(TMP/'ih4_exact.so')==r['binary_sha256'],'kernel')
    check(r['projections']==343 and r['different']==0 and r['positions']==512,'exactness')
    for layer in m.modules():
        if isinstance(layer,rt.PackedLinear) and layer.kind==2:
            layer.forward=MethodType(functools.partial(fast,table=r['chosen']),layer)

def run(s,mode):
    ids,_=corpus('test',tokenizer())
    x,_=batch(ids[:512])
    m=load_model('ih4')
    chosen={}
    rows=[]
    totals,wrong=0,0
    def verify(name,layer,args,out):
        nonlocal totals,wrong
        a,w=operands(layer,args[0])
        n,k=w.shape
        if str(k) not in chosen:
            speeds={}
            for width in (4,8,16):
                check(torch.equal(out,multiply(a,w,width)),('mismatch',name,width))
                start,end=torch.cuda.Event(enable_timing=True),torch.cuda.Event(enable_timing=True)
                start.record()
                for _ in range(4): multiply(a,w,width)
                end.record()
                end.synchronize()
                speeds[width]=start.elapsed_time(end)/4
            chosen[str(k)]=min(speeds,key=speeds.get)
            print('shape',n,k,speeds)
        b=multiply(a,w,chosen[str(k)])
        diff=(b!=out).sum()
        totals+=out.numel()
        rows.append((name,diff))
    hooks=[]
    for name,layer in m.named_modules():
        if isinstance(layer,rt.PackedLinear) and layer.kind==2:
            hooks.append(layer.register_forward_hook(functools.partial(verify,name)))
    t=time.monotonic()
    h=m.model(input_ids=x,use_cache=False).last_hidden_state
    for hook in hooks: hook.remove()
    different={name:int(diff) for name,diff in rows if int(diff)>0}
    print('checked',len(rows),'different',different,'elapsed',time.monotonic()-t)
    check(not different and len(rows)==343,'projection parity')
    stats=dict(projections=len(rows),output_elements=totals,positions=512,different=0,chosen=chosen,
        binary_sha256=sha(TMP/'ih4_exact.so'),source_sha256=sha('ih4_exact.cu'))
    save('replay.json',stats)
    install(m)
    torch.cuda.synchronize()
    t=time.monotonic()
    q=m.model(input_ids=x,use_cache=False).last_hidden_state
    torch.cuda.synchronize()
    check(torch.equal(h,q),'hidden states')
    stats.update(seconds=time.monotonic()-t,identical_hidden_states=True)
    print(stats)
    save('replay.json',stats)
