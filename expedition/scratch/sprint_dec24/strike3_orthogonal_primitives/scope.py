from common import *
import ctypes as ct, glob
from pathlib import Path
P=ct.c_void_p
I=ct.c_int
def kernels():
    names=glob.glob('/**/libnvrtc.so.12',recursive=False)
    paths=['libnvrtc.so.12']+glob.glob('/opt/conda/lib/python*/site-packages/nvidia/cuda_nvrtc/lib/libnvrtc.so*')+glob.glob('/usr/local/cuda*/lib64/libnvrtc.so*')
    for path in paths:
        try:
            nv=ct.CDLL(path)
            break
        except OSError: continue
    drv=ct.CDLL('libcuda.so.1')
    def ck(code):
        if code: raise RuntimeError('CUDA status '+str(code))
    prog=P()
    ck(nv.nvrtcCreateProgram(ct.byref(prog),Path('scope.cu').read_bytes(),b'scope.cu',0,None,None))
    code=nv.nvrtcCompileProgram(prog,1,(ct.c_char_p*1)(b'--gpu-architecture=compute_89'))
    size=ct.c_size_t()
    if code:
        nv.nvrtcGetProgramLogSize(prog,ct.byref(size))
        buf=ct.create_string_buffer(size.value)
        nv.nvrtcGetProgramLog(prog,buf)
        raise RuntimeError(buf.value)
    ck(nv.nvrtcGetPTXSize(prog,ct.byref(size)))
    ptx=ct.create_string_buffer(size.value)
    ck(nv.nvrtcGetPTX(prog,ptx))
    mod=P()
    ck(drv.cuModuleLoadData(ct.byref(mod),ptx))
    fs={}
    for key in ('serial','localprefix','carry'):
        f=P()
        ck(drv.cuModuleGetFunction(ct.byref(f),mod,key.encode()))
        fs[key]=f
    stream=P(t.cuda.current_stream().cuda_stream)
    def launch(key,grid,threads,*args):
        vals=[I(x) if isinstance(x,int) else P(x.data_ptr()) for x in args]
        ptrs=(P*len(vals))(*[ct.addressof(v) for v in vals])
        ck(drv.cuLaunchKernel(fs[key],grid,1,1,threads,1,1,0,stream,ptrs,None))
    return launch

def pack(x):
    return (x @ (8**np.arange(5))).astype(np.int16)
def recover(seed):
    perm=np.array(list(itertools.permutations(range(5))))
    raw=perm[random.Random(seed).sample(range(120),8)]
    def word(maps,ids):
        v=np.arange(5)
        for i in ids: v=maps[i,v]
        return v
    demos={w:word(raw,w) for n in (2,3) for w in itertools.product(range(8),repeat=n)}
    got=np.array([demos[0,0,e][demos[0,0].argsort()] for e in range(8)])
    assert all(np.array_equal(word(got,w),v) for w,v in demos.items())
    return raw,got

def traces(raw,seed,L,walk,n):
    rng=np.random.default_rng(seed+L+int(walk))
    x=rng.integers(8,size=(n,L),dtype=np.int16)
    steps=rng.integers(2,size=(n,L),dtype=np.int8)
    expected=np.empty((n,L),np.int16)
    # Independent serial CPU replay saves the pre-open images on a stack.
    allmaps=list(itertools.permutations(range(5)))
    table=[[tuple(p[i] for i in g) for g in allmaps] for p in raw.tolist()]
    index={g:i for i,g in enumerate(allmaps)}
    trans=[[index[g] for g in row] for row in table]
    codes=pack(np.array(allmaps)).tolist()
    for a in range(n):
        row=x[a].tolist()
        coins=steps[a].tolist()
        stack=[]
        g=0
        out=[]
        for j,e in enumerate(row):
            op=(not stack or (coins[j] and L-j>len(stack))) if walk else j<L//2
            if op:
                stack.append(g)
                g=trans[e][g]
            else:
                row[j]=-1
                g=stack.pop()
            out.append(codes[g])
        assert not stack and g==0
        x[a]=row
        expected[a]=out
    return t.tensor(x.T.copy(),device=D),t.tensor(expected,device=D)

def pair(x,tab):
    ids=x.T.contiguous().long()
    h=(2*(ids>=0).int()-1).cumsum(1,dtype=t.int32)+(ids<0).int()
    order=h.argsort(dim=1,stable=True)
    ev=ids.gather(1,order)[:,::2]
    z=t.stack((tab[ev],tab[ev+8]),2).flatten(1)
    return t.empty_like(z).scatter_(1,order,z)

def prefix(launch,x):
    L=x.size(1)
    assert L%256==0 and L<=65536 and x.is_contiguous()
    dst=t.empty_like(x)
    totals=x.new_empty((len(x),L//256))
    launch('localprefix',x.numel()//256,256,x,dst,totals,L)
    # second level fits one block per stream
    pad=F.pad(totals,(0,256-L//256),value=18056)
    sums=t.empty_like(pad)
    last=x.new_empty((len(x),))
    launch('localprefix',len(x),256,pad,sums,last,256)
    offsets=sums[:,:L//256].contiguous()
    launch('carry',x.numel()//256,256,dst,offsets,L)
    return dst

def trial(seed,launch):
    raw,maps=recover(seed)
    tab=t.tensor(pack(np.vstack((maps,maps.argsort(1)))),device=D)
    pairs=[(i,j) for i,j in itertools.permutations(range(8),2) if not np.array_equal(raw[i,raw[j]],raw[j,raw[i]])]
    # Compare both orders and deliberately violate nesting in a crossing control.
    ij=t.tensor(pairs,device=D)
    seq=t.cat((ij,ij+8),1)
    got=prefix(launch,F.pad(tab[seq],(0,252),value=18056))[:,:4].cpu().numpy()
    assert np.array_equal(got[:,1],pack(np.array([raw[j,raw[i]] for i,j in pairs])))
    emit('order',seed=seed,ordered_pairs=len(pairs),crossing_nonidentity=int((got[:,-1]!=18056).sum()),demo_words=576)
    for L in (1024,4096,8192,16384,65536):
        for walk in (False,True):
            n=64 if L==8192 else 32
            trace,expected=traces(raw,seed,L,walk,n)
            def serial(pairing):
                stack=t.empty_like(x)
                out=t.empty_like(x)
                launch('serial',1,32,x,tab,stack,out,L,int(pairing))
                return prefix(launch,out.T.contiguous()) if pairing else out.T
            funcs=dict(parallel=lambda:prefix(launch,pair(x,tab)),serial=lambda:serial(False),serial_pair=lambda:serial(True))
            errors={k:0 for k in funcs}
            restore=0
            for start in range(0,n,32):
                x=trace[:,start:start+32].contiguous()
                ref=expected[start:start+32]
                for name,fn in funcs.items():
                    diff=fn().int()^ref.int()
                    errors[name]+=sum(int(((diff>>(3*i))&7).count_nonzero()) for i in range(5))
                    if name=='parallel': restore+=int(((x.T<0)&(diff!=0)).sum())
                if start==0: ms=race(funcs)
            emit('B3a',seed=seed,L=L,walk=walk,n=n,errors=errors,restore=restore,ms=ms,
                 speed=min(ms['serial'],ms['serial_pair'])/ms['parallel'])
