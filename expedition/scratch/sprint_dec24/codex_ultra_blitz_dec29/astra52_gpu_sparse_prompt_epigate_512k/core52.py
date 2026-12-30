"""Packed CUDA ledger ABI and bounded batches."""
import ctypes as C
from engine52 import *
lib=C.CDLL(str(Path('build/ledger48.so').resolve()))
lib.apply_events.argtypes=[C.c_void_p]*3+[C.c_int]*3+[C.c_void_p]
lib.apply_events.restype=None
def ptrs(*tensors):
    check(all(x.is_contiguous() and x.is_cuda for x in tensors),'device layout')
    return [x.data_ptr() for x in tensors]
def scan(state,events,mode=2):
    b,n,width=events.shape
    check(width==5 and state.shape==(b,640) and state.dtype==torch.uint8 and events.dtype==torch.int64 and mode in range(3),'ledger')
    out=torch.empty(b,n,2,device='cuda',dtype=torch.int64)
    lib.apply_events(*ptrs(state,events,out),b,n,mode,torch.cuda.current_stream().cuda_stream)
    return out
def empty(b):return torch.zeros(b,640,device='cuda',dtype=torch.uint8)
from lock52 import fuse,orient,choose,raw
from design48 import obj,sha
WINDOW=8192
def chosen(m,seed,diagnostic=False):
    key=m+str(seed);lock=obj('LOCK.json')
    state=torch.load('raw/'+key+'.pt',map_location='cpu',weights_only=True)
    d=state['mix']['mean'].size(-1)
    def head(net,k):
        net.load_state_dict(state[k]);return net.eval().cuda()
    return dict(ptr=head(Biaffine(d),'ptr'),mix=head(Gate(d),'mix'),mlp=head(MLP(d),'mlp') if diagnostic else None,
        gate=lock['choices'][key]['hybrid'],w=lock['weights'][m],option=OPTIONS[int(lock['prompt'][1])-1],threshold=lock['direction'])
def batches(ss,es):
    # A clause always has the same (batch,token,span) shape. Padding rows never reach the ledger.
    check(len(ss)==len(es)<=WINDOW,'window')
    for lo,hi,size in [(0,32,96),(32,80,40),(80,256,12)]:
        ix=[j for j,e in enumerate(es) if lo<len(e.ids)<=hi]
        for i in range(0,len(ix),size):
            js=ix[i:i+size]
            take=js+[js[-1]]*(size-len(js))
            yield js,prep([ss[j] for j in take],[es[j] for j in take],width=hi,count=40 if hi<=80 else 48)
def stage1(enc,p,groups,n,full=False):
    out=[None]*n
    for js,(a,b,c,d) in groups:
        x=enc.embed(cuda(a),cuda(b),full)
        meta=cuda(c)
        ptr=decode_heads(p['ptr'],x,meta,cuda(d))[:len(js)].tolist()
        mask=meta[:,:,2]>0
        z=p['mix'](x,mask)[:len(js)].tolist()
        mlp=p['mlp'](x,mask)[:len(js)].tolist() if p['mlp'] is not None else [None]*len(js)
        for j,item in zip(js,zip(ptr,z,mlp,strict=True),strict=True):out[j]=item
        del x,meta,mask
    check(None not in out,'batch coverage')
    return list(zip(*out))
def resolve(enc,p,ss,stage,direction=False,diagnostic=False):
    operands,linear,mlp=stage
    # In deployment no gate or direction prompt is sent for a NULL or a query.
    # Isolated gate ablations use all task sentences, independent of extraction.
    indices=[i for i,v in enumerate(operands) if diagnostic or v[2]]
    prompts=enc.score([p['option'].format(clause=ss[i]) for i in indices])
    d=enc.direction(ss,operands) if direction or p['threshold'] is not None else [None]*len(ss)
    post=fuse(prompts,[linear[i] for i in indices],p['w'])
    acts=[1]*len(ss)
    details=[]
    for i,u,score in zip(indices,prompts,raw(post),strict=True):
        acts[i]=choose(score,p['gate'])
        details.append([i,u,d[i]])
    ev=[orient(op,b,p['threshold'])+[gate] for op,b,gate in zip(operands,d,acts,strict=True)]
    return ev,details
def infer(enc,p,ss,dir_ablation=False,diagnostic=False):
    es=enc.encode(ss)
    first=stage1(enc,p,batches(ss,es),len(ss))
    ev,info=resolve(enc,p,ss,first,dir_ablation,diagnostic)
    return dict(events=ev,ptr=first[0],mix=first[1],mlp=first[2],scores=info,lens=[len(e.ids) for e in es])
def scan_chunks(state,ev):
    return torch.cat([scan(state,x[None])[0] for x in cuda(ev).split(256)]).tolist()
