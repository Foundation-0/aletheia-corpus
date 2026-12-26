"""Offline ML-6 evaluation. Run ml6_core.py once for the dense reference factors."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ml6_core as core
from ml6_core import (ROOT,CACHE,SEEDS,LAYERS,D,L,PROJ,OUT,BUFF,Checkpoint,require,
                      digest,save,np,la,expit,now,odd,rough,haar,gram,bf16,panel,
                      moments,skew_direction,cayley,column_null,prod,Counter,json)
from scipy.special import softmax

BASE = ('I','KH','Random','B','M')
ARMS = BASE+('Dense','B+V','M+V','B+V+In','M+V+In')
EXACT = ('B','M')
CLOCK = {}
DEBUG = '--profile' in sys.argv
PREPARE = '--prepare' in sys.argv


def init():
    global kernel,blas
    # Reuse large temporary allocations within this short-lived process.
    libc=core.ct.CDLL(None)
    libc.mallopt(-3,350*1024**2)
    libc.mallopt(-1,512*1024**2)
    kernel,blas = core.helpers()
    core.kernel,core.blas = kernel,blas
    core.selftest()


def ptr(*a):
    return [x.ctypes.data if x is not None else None for x in a]


def stride(d):
    p = np.arange(d).reshape(-1,64).T.ravel()
    require(np.array_equal(np.sort(p),np.arange(d)) and
            all(len(np.unique(row//64))==d//64 for row in p.reshape(-1,64)),'transpose spread')
    return p


def fit(x):
    d,n=x.shape
    require(x.flags.c_contiguous and x.dtype==np.float32 and d%64==0,'QC layout')
    r = np.empty((d//64,64,64))
    log = np.empty((d//64,5,3))
    v = np.random.default_rng(13).standard_normal(d).astype('f')
    y = np.empty_like(x)
    blas.scipy_openblas_set_num_threads(1)
    t = now()
    kernel.qc(*ptr(x,y,r,log),d,n,blas.scipy_cblas_sgemm,blas.scipy_cblas_dgemm,
              blas.scipy_dgesv_,v.ctypes.data)
    CLOCK.setdefault(f'qc_{d}x{n}',[]).append(now()-t)
    blas.scipy_openblas_set_num_threads(8)
    require(np.all(log[:,:,2]>=0) and np.all(log[:,:,0]>log[:,:,1]),'QC descent')
    err = gram(r)
    require(err<1e-12,'QC orthogonality')
    return y,r,dict(gram=err,sha256=digest(r),phi=log[:,:,:2].sum(0).tolist(),
                    max_backtrack=int(log[:,:,2].max()))


def pair(kh,p,tag,seed):
    # Keep one complete seed live for QC timing and replay the other offline
    # factors only after matching their input matrices and factor hashes.
    dest=CACHE/(tag+'.npz')
    if PREPARE or seed==101 or not dest.exists():
        one,b,l1=fit(kh)
        trial,c,l2=fit(one[p])
        del trial,one
        if seed!=101:
            np.savez(dest,b=b,c=c,source=digest(kh),trace=json.dumps([l1,l2]))
    else:
        with np.load(dest,allow_pickle=False) as f:
            b,c=f['b'],f['c']
            l1,l2=json.loads(f['trace'].item())
            require(f['source'].item()==digest(kh) and digest(b)==l1['sha256']
                    and digest(c)==l2['sha256'],'offline QC hash')
    one=blocks(b,kh)
    two=blocks(c,one[p])
    return one,b,l1,two,c,l2


def blocks(b,w):
    d,n=w.shape
    a=np.ascontiguousarray(b,dtype=w.dtype)
    require(a.shape==(d//64,64,64) and d%64==0 and w.flags.c_contiguous and
            w.dtype in (np.float32,np.float64),'block layout')
    y=np.empty_like(w)
    blas.scipy_openblas_set_num_threads(1)
    kernel.apply_blocks(*ptr(a,w,y),d,n,w.itemsize,blas.scipy_cblas_sgemm,blas.scipy_cblas_dgemm)
    blas.scipy_openblas_set_num_threads(8)
    return y


def right(x,o):
    w=np.ascontiguousarray(x,'f').reshape(-1,D)
    a=np.ascontiguousarray(o,'f')
    y=np.empty_like(w)
    kernel.right_kh(*ptr(w,y,a),len(w))
    return y.reshape(x.shape)


def kh_vec(x,o):
    z=x.reshape(-1,x.shape[-1])
    pad=(-len(z))%8
    a=np.ascontiguousarray(np.pad(z,((0,pad),(0,0))).T,float)
    return rough(a,o).T[:len(z)].reshape(x.shape)


def inverse(x,o,b=None,c=None):
    w=x.reshape(-1,x.shape[-1]).T.copy()
    if c is not None:
        w=blocks(c.swapaxes(1,2),w)[np.argsort(stride(len(w)))]
    if b is not None:
        w=blocks(b.swapaxes(1,2),w) if b.ndim==3 else b.T @ w
    return kh_vec(w.T.reshape(x.shape),o.T)


def check_math():
    rng=np.random.default_rng(913)
    for d in (D,2304,1536):
        o=odd(101,d)
        x=rng.normal(size=(d,16))
        h=la.hadamard(d//len(o))/np.sqrt(d//len(o))
        ref=np.kron(h,o) @ x
        require(rel(rough(x,o),ref)<1e-13 and rel(rough(x.astype('f'),o),ref)<1e-6,'KH axes')
        if d==D:
            require(rel(right(x.T,o),ref.T)<1e-6,'input KH')
        p=stride(d)
        b=haar(rng,(d//64,64,64))
        c=haar(rng,b.shape)
        z=blocks(c,blocks(b,rough(x,o))[p])
        require(rel(inverse(z.T,o,b,c),x.T)<1e-13,'Monarch order')


def dense(seed,i,cp):
    tag=f'{seed}-{i}'
    log=json.loads((CACHE/(tag+'.json')).read_bytes())
    u=np.load(CACHE/(tag+'.npy'),allow_pickle=False)
    name=next(k for k in PROJ[cp.config['layer_types'][i]] if k in OUT)
    key=f'model.layers.{i}.mixer.{name}_proj.weight'
    require(log['seed']==seed and log['key']==key and log['source']==cp.meta['reads'][key]
            and log['odd']==odd(seed,D).tolist() and digest(u)==log['sha256']
            and log['gram']<1e-12 and len(log['trace'])==5 and
            all(a>b for a,b,_ in log['trace']),'dense reference')
    return u,log
def head_fit(w):
    v = np.broadcast_to(la.hadamard(128)/np.sqrt(128),(8,128,128)).copy()
    a = np.empty((8,128,4,D),'f')
    a[:,:,0] = w[5,'v'].reshape(8,128,D)
    a[:,:,1:] = w[5,'o'].T.reshape(8,3,128,D).transpose(0,2,1,3)
    a = v.astype('f') @ a.reshape(8,128,-1)
    steps = []
    for _ in range(5):
        g = BUFF[:a.size].reshape(a.shape)
        phi = moments(a,g)
        s = skew_direction(g @ a.swapaxes(1,2))
        for back in range(12):
            u = cayley(s*(.5**back))
            z = u.astype('f') @ a
            loss = moments(z)
            if loss < phi:
                a,v = z,u@v
                steps.append([phi,loss,back])
                break
        else:
            raise RuntimeError('V descent')
    return v,steps


def rms(x):
    return x/np.sqrt(np.mean(x*x,axis=-1,keepdims=True)+1e-5)


def rel(x,ref):
    e = x-ref
    return float(np.sqrt(np.square(e).sum()/np.square(ref).sum()))


def gdp(p,internal,verify=False):
    conv,dt,alog,gain = internal
    z = p['z']
    def convolve(key,offset):
        x=np.ascontiguousarray(p[key])
        y=np.empty_like(x)
        n=x.shape[-1]
        t=np.ascontiguousarray(conv[offset:offset+n])
        kernel.taps(*ptr(x,y,t),x.size//n,n)
        return y
    def unit(a):
        return a/np.sqrt(np.sum(a*a,axis=-1,keepdims=True)+1e-6)
    v=convolve('v',0).reshape(-1,3,96,32)
    k=unit(convolve('k',9216).reshape(-1,3,8,64))
    q=unit(convolve('q',10752).reshape(-1,8,64))/8
    decay = np.exp(-np.exp(alog)*np.logaddexp(0,p['a'].reshape(-1,96)+dt))
    beta = expit(p['b'].reshape(-1,3,96))
    out = np.empty((len(q),96,32))
    args = (q,k,v,decay,beta,out)
    require(all(t.flags.c_contiguous and t.dtype==np.float64 for t in args) and
            len(q)%16==0 and len({len(t) for t in args})==1,'GDP layout')
    kernel.recurrence(*(a.ctypes.data for a in args),len(q)//16)
    if verify:
        # Independent reference using all 96 heads on one actual 16-token sequence.
        state = np.zeros((96,64,32))
        for t in range(L):
            state *= decay[t,:,None,None]
            for j in range(3):
                key = np.repeat(k[t,j],12,axis=0)
                err = v[t,j]-np.einsum('hi,hij->hj',key,state)
                state += np.einsum('hi,hj->hij',key,beta[t,j,:,None]*err)
            check = np.einsum('hi,hij->hj',np.repeat(q[t],12,axis=0),state)
            require(rel(out[t],check)<1e-13,'GDP reference')
    gated = out.reshape(z.shape)*(z*expit(z))
    return rms(gated.reshape(-1,384)).reshape(z.shape)*gain


def attention(p):
    def heads(name,n):
        return p[name].reshape(-1,L,n,128).transpose(0,2,1,3)
    q = heads('q',24)
    k,v = (np.repeat(heads(k,8),3,axis=1) for k in ('k','v'))
    score = (q @ k.swapaxes(-1,-2))/np.sqrt(128)
    row,col = np.triu_indices(L,1)
    score[:,:,row,col] = -np.inf
    a = np.exp(score-score.max(-1,keepdims=True))
    return ((a/a.sum(-1,keepdims=True)) @ v).transpose(0,2,1,3).reshape(p['q'].shape)


def probes(cp):
    from tokenizers import Tokenizer
    corpus = (ROOT/'../../dory2_stage1a/cal_eval_corpora.json').read_bytes()
    tok = cp.path/'tokenizer.json'
    stream = Tokenizer.from_file(str(tok)).encode(json.loads(corpus)['wt2_eval_text'],
                                                  add_special_tokens=False).ids
    starts = [int(np.random.default_rng([s,100]).integers(len(stream)-L+1)) for s in SEEDS]
    ids = [stream[t:t+L] for t in starts]
    require(len({i for t in starts for i in range(t,t+L)})==L*len(SEEDS),'distinct held-out windows')
    x = np.empty((len(SEEDS),2,L,D))
    x[:,0] = cp.read('model.embed_tokens.weight',np.ravel(ids)).reshape(-1,L,D)
    for i,s in enumerate(SEEDS):
        x[i,1] = np.random.default_rng([s,D,101]).standard_t(4,(L,D))/np.sqrt(2)
    cp.meta['probes'] = dict(corpus_sha256=digest(corpus),source='wt2_eval_text',
                             tokenizer_sha256=digest(tok.read_bytes()),offsets=starts,ids=ids)
    return x.reshape(-1,D)


def inventory(cp):
    c = cp.config
    require((c['n_input_layers'],c['n_recurrent_layers'],c['n_output_layers'],
             c['n_recurrent_loops'],c['loop_input_mixing'])==(14,24,14,4,True) and
            c['hidden_act']=='relu2' and c['rms_norm_eps']==1e-5 and
            c['layer_types'][:6]==['linear_attention','mlp']*2+['linear_attention','full_attention']
            and not c['tie_word_embeddings'],'Dory config')
    expected = {'model.embed_tokens.weight':[131072,D],'lm_head.weight':[131072,D],
                'model.state_update.base_alpha_raw':[D],'model.norm_f.weight':[D],
                'model.loop_seam.entry_norm.weight':[D]}
    def affine(key,n,d):
        expected[key+'.weight'] = [n,d]
        expected[key+'.bias'] = [n]
    affine('model.state_update.proj',D,D)
    affine('model.loop_conditioner.mlp.0',256,512)
    affine('model.loop_conditioner.mlp.2',256,256)
    for k in ('entry_gamma','entry_beta','input_mix','exit_gate'):
        affine('model.loop_seam.'+k,D,256)
    for i,kind in enumerate(c['layer_types']):
        pre = f'model.layers.{i}.'
        expected[pre+'norm.weight'] = [D]
        for k,n in PROJ[kind].items():
            expected[pre+'mixer.'+k+'_proj.weight'] = [D,n] if k in OUT else [n,D]
        if kind=='linear_attention':
            for k,shape in [('A_log',[96]),('dt_bias',[96]),('norm.weight',[D]),('conv1d.weight',[11264,1,4])]:
                expected[pre+'mixer.'+k] = shape
        if i>=14:
            loop = pre+'loop_conditioning.'
            for k in ('gamma_head','beta_head','gate_head','adapter_gate'):
                affine(loop+k,256 if k=='adapter_gate' else D,256)
            expected[loop+'up_proj.weight'] = [D,256]
            expected[loop+'down_proj.weight'] = [256,D]
    require(expected.keys()==cp.entries.keys() and len(expected)==774,'unclassified Dory tensor')
    norms = {}
    for key,e in cp.entries.items():
        require(e['dtype']=='BF16' and e['shape']==expected[key] and e['bytes']==2*prod(e['shape']),key)
        if 'norm' in key:
            z = cp.read(key).astype(float)
            norms[key] = dict(min=float(z.min()),max=float(z.max()),unique=len(np.unique(z)),
                              l2=float(la.norm(z)))
    head,embed = [cp.entries[k] for k in ('lm_head.weight','model.embed_tokens.weight')]
    require(head['offset']+head['bytes']<=embed['offset'] or
            embed['offset']+embed['bytes']<=head['offset'],'embedding overlap')
    cp.meta.update(tensors=cp.entries,norms=norms,tensor_count=len(expected),
                   stored_parameters=sum(map(prod,expected.values())),
                   mixer_parameters=sum(prod(s) for k,s in expected.items() if '.mixer.' in k and '_proj.' in k),
                   layer_counts=dict(Counter(c['layer_types'])),tied=False)
    src = ROOT/'../../dory2_raw/github'
    cp.meta['automodel_sha256'] = {p.name:digest(p.read_bytes()) for p in
                                  (src/f'automodel_{s}.py' for s in ('layers','model','gdp'))}



def measure(p,n):
    s=p.sum(0)
    return dict(n=n,sse=s[:3].tolist(),peak2=float(s[4]*64/n),energy=float(s[3]))


def metrics(x,dory):
    z=x.reshape(len(x),2 if dory else 1,-1)
    return np.sqrt(np.sum((z-z[0])**2,axis=-1)/np.sum(z[0]**2,axis=-1))


class Trial:
    """Leading lanes are native and FP64 replays, then BF16/W3/W4 for each arm."""
    def __init__(self,seed,d):
        self.seed,self.d,self.o=seed,d,odd(seed,d)
        self.arms=ARMS if d==D else BASE
        self.fp=('ref','B','M','B+V','M+V') if d==D else ('ref','B','M')
        self.n=len(self.fp)
        self.count=self.n+3*len(self.arms)
        self.rng=np.random.default_rng([seed,d,17])
        self.stats={a:{} for a in self.arms}
        self.logs={}
        self.errors={}
        self.null={}

    def compact(self):
        self.arms=tuple(a for a in ARMS if not a.endswith('+V'))
        self.fp=('ref','B','M')
        self.n=len(self.fp)
        self.count=self.n+3*len(self.arms)
        return self

    def expand(self,x):
        # V cancels on O at L5 and has no effect whatsoever before this mixer.
        full=Trial(self.seed,D)
        def prior(a):
            return a[:-2] if a.endswith('+V') else a
        z=np.concatenate([x[[self.fp.index(prior(a)) for a in full.fp]],
                          self.split(x)[[self.arms.index(prior(a)) for a in ARMS]].reshape(-1,*x.shape[1:])])
        for a in ('B+V','M+V'):
            self.stats[a]=self.stats[prior(a)].copy()
            for e in self.errors.values():
                for group in e.values():
                    group[a]=group[prior(a)]
        self.arms,self.fp,self.n,self.count=full.arms,full.fp,full.n,full.count
        return z

    def start(self,x):
        return np.broadcast_to(x,(self.count,*x.shape))

    def split(self,h):
        return h[self.n:].reshape(len(self.arms),3,*h.shape[1:])

    def record(self,name,x):
        z=metrics(x,self.d==D)
        self.errors[name]=dict(fp64=dict(zip(self.fp,z[:self.n].tolist())),
                              staged=dict(zip(self.arms,self.split(z).tolist())))

    def report(self):
        return dict(stats=self.stats,errors=self.errors,fit=self.logs,column_null=self.null)

    def inputs(self,key,w,x,v=None,shared=False):
        # Quantize a shared projection once per group of arms, with separate states.
        y=np.empty((*x.shape[:-1],len(w)))
        f=1 if shared else self.n if v is None else 3
        y[:f]=(
            x[:f].reshape(-1,w.shape[1]) @ w.astype(float).T).reshape(y[:f].shape)
        if shared:
            y[1:self.n]=y[0]
        if v is not None:
            vw=(v @ w.reshape(8,128,D).astype(float)).reshape(-1,D)
            y[f:self.n]=(x[f:self.n].reshape(-1,D) @ vw.T).reshape(y[f:self.n].shape)
        groups={}
        for j,a in enumerate(self.arms):
            groups.setdefault((v is not None and '+V' in a,'+In' in a),[]).append(j)
        for (use_v,use_in),indices in groups.items():
            weight=vw.astype('f') if use_v else w
            h=self.split(x)[indices[:1] if shared else indices].swapaxes(0,1)
            if use_in:
                weight,h=right(weight,self.o),right(h,self.o)
            pad=(-len(w))%32
            if pad:
                weight=np.pad(weight,((0,pad),(0,0)))
            z,p=panel(weight,h)
            self.split(y)[indices]=z[:,:,:len(w)].reshape(3,h.shape[1],len(x[0]),-1).swapaxes(0,1)
            s=measure(p[:len(w)],w.size)
            for j in indices:
                self.stats[self.arms[j]][key]=s
        return y

    def output(self,key,w,x,layer=None,cp=None,v=None):
        d,n=w.shape
        y=np.empty((*x.shape[:-1],d))
        p=stride(d)
        kh=rough(w,self.o)
        one,b,l1,two,c,l2=pair(kh,p,f'{self.d}-{self.seed}-{key}',self.seed)
        self.logs[key]=dict(B=l1,M=l2)
        rand=haar(self.rng,b.shape)
        if layer in (0,1) and self.seed==101:
            benchmark(w,x[0,0],self.o,b,c)
        # FP64 replay constructs the transformed weights independently of the FP32 trials.
        a=w.astype(float)
        y[0]=x[0] @ a.T
        z=rough(a,self.o)
        del a
        first=blocks(b,z)
        del z
        if layer==0 and self.seed==101:
            require(rel(first[:64],one[:64])<1e-6,'fitted factor orientation')
        for stage in (1,2):
            if stage==2:
                tmp=first[p]
                del first
                first=blocks(c,tmp)
                del tmp
            t=c if stage==2 else None
            y[stage]=inverse(x[stage] @ first.T,self.o,b,t)
            if self.n==5:
                if v is None:
                    y[stage+2]=y[stage]
                else:
                    rotated=rotate_o(first,v)
                    y[stage+2]=inverse(x[stage+2] @ rotated.T,self.o,b,t)
            if stage==2 and layer==0 and self.seed==101:
                require(rel(first[:64],two[:64])<1.5e-6,'second fitted factor orientation')
        del first
        def project(arm,weight,r=None,t=None,with_v=False):
            ids=[j for j,a in enumerate(self.arms) if a.split('+')[0]==arm
                 and (v is None or ('+V' in a)==with_v)]
            if not ids:
                return
            if with_v:
                weight=rotate_o(weight,v.astype('f'))
            h=self.split(x)[ids].swapaxes(0,1)
            inspect=arm in EXACT and not with_v and self.d==D
            if inspect:
                h=np.concatenate((h,np.broadcast_to(x[0],(3,1,*x.shape[1:]))),axis=1)
            out,rows=panel(weight,h)
            if inspect:
                raw=out[0,-len(x[0]):]
                a=inverse(raw,self.o,r,t)
                z=inverse(raw,bf16(self.o),bf16(r),bf16(t) if t is not None else None)
                self.logs[key][arm]['local_bf16_W_only_vs_W_and_inverse']=metrics(np.stack((y[0],a,z)),True)[1:].tolist()
                out=out[:,:-len(x[0])]
            if arm!='I':
                # Full precision factors for the dense reference, BF16 for deployable arms.
                out=inverse(out,bf16(self.o),bf16(r) if r is not None and r.ndim==3 else r,
                            bf16(t) if t is not None else None)
            self.split(y)[ids]=out.reshape(3,len(ids),len(x[0]),d).swapaxes(0,1)
            stats=measure(rows,w.size)
            for j in ids:
                self.stats[self.arms[j]][key]=stats
            if layer is not None and not with_v and arm in ('I','KH','B','M'):
                scrambled=column_null(weight,np.random.default_rng([self.seed,layer,39]))
                self.null.setdefault(key,{})[arm]=measure(panel(scrambled)[1],w.size)
        project('I',w)
        project('KH',kh)
        project('Random',blocks(rand,kh),rand)
        project('B',one,b)
        project('M',two,b,c)
        if v is not None:
            project('B',one,b,with_v=True)
            project('M',two,b,c,with_v=True)
        if layer is not None:
            del one,two
            u,self.logs[key]['Dense']=dense(self.seed,layer,cp)
            project('Dense',u.astype('f') @ kh,u)
        return y


def rotate_o(w,v):
    a=w.reshape(D,8,3,128).transpose(1,2,0,3)
    return np.ascontiguousarray((a @ v.transpose(0,2,1)[:,None]).transpose(2,0,1,3).reshape(D,D))


def condition(cp):
    def read(key):
        return cp.read('model.'+key).astype(float)
    def affine(key,x):
        return x @ read(key+'.weight').T+read(key+'.bias')
    def pos(v):
        a=100*v*np.exp(-np.log(100)*np.arange(128)/128)
        return np.r_[np.cos(a),np.sin(a)]
    h=affine('loop_conditioner.mlp.0',np.r_[pos(.25),pos(1)])
    c=affine('loop_conditioner.mlp.2',h*expit(h))
    pre='layers.14.loop_conditioning.'
    gamma,beta,gate,ad=[affine(pre+k,c) for k in ('gamma_head','beta_head','gate_head','adapter_gate')]
    up,down=[read(pre+k+'_proj.weight') for k in ('up','down')]
    def apply(h):
        z=h*(1+gamma)+beta
        return z+((z.reshape(-1,D) @ down.T)*ad @ up.T).reshape(z.shape)
    return apply,1+gate,c


def dory():
    cp=Checkpoint('dory')
    inventory(cp)
    inputs=probes(cp).reshape(len(SEEDS),2*L,D)
    mod,gate,cond=condition(cp)
    report=dict(checkpoint=cp.meta,seeds={},condition=dict(progress=.25,budget=1,
                distinct=len(np.unique(gate)),gate_sha256=digest(gate),min=float(gate.min()),max=float(gate.max())))
    require(report['condition']['distinct']==D,'gate')
    exit_gate=1+cp.read('model.loop_seam.exit_gate.weight').astype(float) @ cond+cp.read('model.loop_seam.exit_gate.bias')
    step=expit(inputs @ cp.read('model.state_update.proj.weight').astype(float).T+
               cp.read('model.state_update.proj.bias'))*np.logaddexp(0,cp.read('model.state_update.base_alpha_raw').astype(float))
    fused=step*exit_gate
    report['condition']['state_exit_distinct']=len(np.unique(fused[0,0]))
    require(report['condition']['state_exit_distinct']==D,'fused gate diversity')
    trials=[Trial(s,D).compact() for s in SEEDS]
    states=[t.start(x) for t,x in zip(trials,inputs)]
    for i in LAYERS:
        st=now()
        kind=cp.config['layer_types'][i]
        pre=f'model.layers.{i}.'
        gain=cp.read(pre+'norm.weight')
        w={k:cp.read(pre+'mixer.'+k+'_proj.weight') for k in PROJ[kind]}
        internal=None
        v=None
        if kind=='linear_attention':
            internal=[cp.read(pre+'mixer.'+k).astype(float) for k in ('conv1d.weight','dt_bias','A_log','norm.weight')]
        elif i==5:
            v,trace=head_fit({(5,k):a for k,a in w.items()})
            report['V']=dict(trace=trace,gram=gram(v),sha256=digest(v))
        for j,t in enumerate(trials):
            x=states[j] if i!=14 else t.start(inputs[j])
            if i==5:
                x=t.expand(x)
            h=rms(x)*gain
            if i==14:
                h=mod(h)
            def linear(k):
                return t.inputs(f'{i}.{k}',w[k],h,v if k=='v' else None,shared=i in (0,14))
            if internal:
                a=gdp({k:linear(k) for k in ('z','v','k','q','b','a')},internal,i==j==0)
                name='out'
            elif i==5:
                a=attention({k:linear(k) for k in ('q','k','v')})
                name='o'
            else:
                a=np.maximum(0,linear('up'))**2
                name='down'
            y=t.output(f'{i}.{name}',w[name],a,i,cp,v)
            t.record(f'projection{i}',y)
            if i==14:
                gated=y*gate
                # Bitwise comparison to channel-by-channel diagonal application.
                check=np.einsum('...j,j->...j',y,gate)
                require(np.array_equal(gated,check),'gate bypass')
                t.record('gated14',gated)
                t.logs['D_error']=float(np.max(np.abs(gated-check)))
                y=gated
            states[j]=x+y
            t.record(f'L{i}',states[j])
            if i==14:
                # Auxiliary update on legal inputs; L14 output stands in for the
                # new state solely for this isolated diagonal operator check.
                state=inputs[j]/2
                delta=states[j]-state
                y=state+fused[j]*delta
                native=state+exit_gate*((state+step[j]*delta)-state)
                t.record('state_exit',y)
                t.logs['state_exit_fusion_roundoff']=rel(y,native)
                require(np.array_equal(fused[j]*delta,np.einsum('ij,kij->kij',fused[j],delta)),
                        'state diagonal')
                t.logs['state_exit_D_error']=float(np.max(abs(fused[j]*delta-np.einsum('ij,kij->kij',fused[j],delta))))
            del h,a,y
        del w
        CLOCK[f'L{i}']=now()-st
        if DEBUG:
            print(i,CLOCK[f'L{i}'],flush=True)
    report['seeds']={str(t.seed):t.report() for t in trials}
    return report


def benchmark(w,x,o,b,c):
    n=w.shape[1]
    vec=np.ascontiguousarray(x,'f')
    out=np.empty(D,'f')
    a,b1,b2=[np.ascontiguousarray(v,'f') for v in (o.T,b,c)]
    p=np.argsort(stride(D)).astype('i')
    m={}
    for name in ('mv','B','M'):
        args=ptr(vec,out,a,b1,b2 if name=='M' else None,p,w if name=='mv' else None)
        kernel.bench(*args,n,2)
        ref=w @ vec if name=='mv' else inverse(vec[:D].astype(float),o,b,c if name=='M' else None)
        require(rel(out,ref)<1e-5,'benchmark orientation')
        m[name]=[kernel.bench(*args,n,2 if name=='mv' else 128) for _ in range(9)]
    med={k:float(np.median(v)) for k,v in m.items()}
    CLOCK['mv'+str(n)]=dict(samples_s=m,median_s=med,ratio={k:med[k]/med['mv'] for k in EXACT})


def text_ids(cp,length):
    from tokenizers import Tokenizer
    tok=cp.path/'tokenizer.json'
    corpus=json.loads((ROOT/'../../dory2_stage1a/cal_eval_corpora.json').read_bytes())
    ids=Tokenizer.from_file(str(tok)).encode(corpus['wt2_eval_text'].strip()[:1000],
                                              add_special_tokens=False).ids[:length]
    require(len(ids)==length,'text window')
    cp.meta.update(tokenizer_sha256=digest(tok.read_bytes()),ids=ids)
    return ids


def norm(x):
    return x/np.sqrt(np.mean(x*x,-1,keepdims=True)+1e-6)


def gelu(x):
    return x*.5*(1+np.tanh(np.sqrt(2/np.pi)*(x+.044715*x**3)))


def gemma():
    cp=Checkpoint('gemma')
    root='model.language_model.'
    pre=root+'layers.0.'
    ids=text_ids(cp,L)
    x=cp.read(root+'embed_tokens.weight',ids).astype(float)*np.sqrt(1536)
    ple=cp.read(root+'embed_tokens_per_layer.weight',ids)[:,:256].astype(float)*16
    proj=cp.read(root+'per_layer_model_projection.weight',range(256))
    ple=(ple+norm(x @ proj.T/np.sqrt(1536))*cp.read(root+'per_layer_projection_norm.weight'))/np.sqrt(2)
    w={k[len(pre):]:cp.read(k) for k in cp.entries if k.startswith(pre)}
    gains=[w[s+'.weight'] for s in ('post_attention_layernorm','post_feedforward_layernorm',
                                      'post_per_layer_input_norm')]
    report=dict(checkpoint=cp.meta,seeds={},gain_distinct=[len(np.unique(g)) for g in gains])
    phase=np.arange(L)[:,None]*10000.**(-np.arange(128)/128)
    for seed in SEEDS:
        t=Trial(seed,1536)
        def linear(key,h,out=False):
            return (t.output if out else t.inputs)(key,w[key+'.weight'],h)
        hidden=t.start(x)
        h=norm(hidden)*w['input_layernorm.weight']
        def heads(k):
            z=linear('self_attn.'+k+'_proj',h).reshape(t.count,L,-1,256).transpose(0,2,1,3)
            z=norm(z)
            if k=='v':
                return z
            a,b=np.split(z*w['self_attn.'+k+'_norm.weight'],2,-1)
            return np.concatenate((a*np.cos(phase)-b*np.sin(phase),b*np.cos(phase)+a*np.sin(phase)),axis=-1)
        q,k,v=map(heads,'qkv')
        logits=q @ k.swapaxes(-1,-2)
        logits[:,:,*np.triu_indices(L,1)]=-np.inf
        h=(softmax(logits,axis=-1) @ v).transpose(0,2,1,3).reshape(t.count,L,-1)
        hidden=hidden+norm(linear('self_attn.o_proj',h,True))*gains[0]
        t.record('post_attention',hidden)
        h=norm(hidden)*w['pre_feedforward_layernorm.weight']
        mlp=gelu(linear('mlp.gate_proj',h))*linear('mlp.up_proj',h)
        hidden+=norm(linear('mlp.down_proj',mlp,True))*gains[1]
        t.record('post_mlp',hidden)
        h=gelu(linear('per_layer_input_gate',hidden))*ple
        hidden+=norm(linear('per_layer_projection',h,True))*gains[2]
        t.record('L0',hidden*w['layer_scalar'])
        report['seeds'][str(seed)]=t.report()
    return report


def conv(x,taps):
    y=x*(1+taps[:,0,-1].astype(float))
    for j in range(1,4):
        y[:,j:]+=x[:,:-j]*taps[:,0,-1-j]
    return y/np.sqrt(5)


def expert(cp,key,i):
    codes=cp.read(key,[i])[0]
    scales=cp.read(key+'_scale',[i])[0]
    peak=cp.read(key+'_amax')[i]
    require(cp.read(key+'_outer_scale_denominator')[0]==2688 and scales.max()<=126 and
            codes.size==8*scales.size,'NVFP4 layout')
    w=np.empty((len(codes),2*codes.shape[1]),'f')
    kernel.unpack(*ptr(codes,scales,w),w.size,float(peak))
    u=scales[0].astype(int)
    s=np.ldexp((u>=8).astype(float)+(u%8)/8,np.maximum(1,u//8)-7)
    table=np.array([0,.5,1,1.5,2,3,4,6],dtype='f')
    code=np.stack((codes[0]&15,codes[0]>>4),axis=-1)
    ref=np.r_[table,-table][code].reshape(-1,16)*(s*peak/2688).astype('f')[:,None]
    require(np.array_equal(ref.ravel(),w[0]),'NVFP4 decode')
    return w


def inkling():
    cp=Checkpoint('ink')
    pre='model.llm.layers.0.'
    ids=text_ids(cp,4)
    n=len(ids)
    x=norm(cp.read('model.llm.embed.weight',ids).astype(float))*cp.read('model.llm.embed_norm.weight')
    w={k[len(pre):]:cp.read(k) for k in cp.entries if k.startswith(pre) and 'experts' not in k}
    query=cp.read('model.llm.attn_res.mlp_queries.0').astype(float).ravel()
    taps=w['attn_sconv.weight'][:,0].astype(float)
    taps[:,-1]+=1
    taps/=taps[np.arange(len(taps)),abs(taps).argmax(1),None]
    require(len(np.unique(taps,axis=0))==2304,'filter diversity')
    report=dict(checkpoint=cp.meta,seeds={},distinct_attn_filters_up_to_scale=2304)
    def clipped(a,maxnorm):
        return a*np.minimum(1.,maxnorm/(np.linalg.norm(a,axis=-1,keepdims=True)+1e-6))
    for seed in SEEDS:
        t=Trial(seed,2304)
        h=norm(t.start(x))*w['attn_norm.weight']
        def linear(k):
            return t.inputs(k,w['attn.'+k+'.weight'],h)
        def heads(a,size=128):
            return a.reshape(t.count,n,-1,size).transpose(0,2,1,3)
        q=clipped(heads(linear('wq_du'))*w['attn.q_l2_clip.scale'][:,None],np.sqrt(512))
        k=clipped(heads(conv(linear('wk_dv'),w['attn.k_sconv.weight'])),np.sqrt(512))
        v=norm(heads(conv(linear('wv_dv'),w['attn.v_sconv.weight'])))
        r=clipped(heads(linear('wr_du'),16)*w['attn.rel_l2_clip.scale'][:,None],8)
        bias=r @ w['attn.rel_logits_proj.proj'][:,:n]
        dist=np.arange(n)[:,None]-np.arange(n)
        logits=q @ np.repeat(k,3,axis=1).swapaxes(-1,-2)/np.sqrt(128)
        logits+=np.take_along_axis(bias,np.maximum(0,dist)[None,None],-1)
        logits[:,:,dist<0]=-np.inf
        sinks=linear('attn_sink_proj').transpose(0,2,1)[...,None]
        weights=softmax(np.concatenate((logits,sinks),axis=-1),axis=-1)[...,:-1]
        a=(weights @ np.repeat(v,3,axis=1)).transpose(0,2,1,3).reshape(t.count,n,-1)
        out=t.output('o',w['attn.wo_ud.weight'],a*expit(linear('gate_attn')))
        residual=conv(out,w['attn_sconv.weight'])
        t.record('post_attn_conv',residual)
        stack=norm(np.stack((t.start(x),residual),axis=-2))
        mix=softmax(stack @ query/np.sqrt(2304),axis=-1)
        h=norm((stack*mix[...,None]).sum(-2))*w['mlp_norm.weight']
        scores=expit(t.inputs('router',w['mlp.gate.weight'],h))
        idx=np.argsort(-(scores+w['mlp.gate.bias']),axis=-1,kind='stable')[...,:8]
        weights=np.take_along_axis(scores,idx,axis=-1)
        weights*=8/(weights.sum(-1,keepdims=True)+1e-20)
        z=np.zeros_like(residual)
        # Use the union across arms so each MSE comparison has identical support.
        active=np.unique(idx)
        if DEBUG:
            print('experts',seed,len(active),flush=True)
        for i in active:
            name=pre+'mlp.experts.'
            up=expert(cp,name+'w13_weight',i)
            down=expert(cp,name+'w2_weight',i)
            a=t.inputs(f'up{i}',up,h)
            gate,u=a[...,::2],a[...,1::2]
            act=4*np.tanh(gate/4)*expit(gate)*25*np.tanh(u/25)
            z+=t.output(f'down{i}',down,act)*np.sum((idx==i)*weights,-1,keepdims=True)
        t.record('L0',residual+conv(z,w['mlp_sconv.weight']))
        report['seeds'][str(seed)]=dict(**t.report(),expert_union=active.tolist(),
                                        top8=idx.tolist(),route_changes=(np.sort(idx)!=np.sort(idx[:1])).any(-1).sum(-1).tolist())
    return report


def costs(cp):
    # Count one multiply-add as two FLOPs. Keep the design convention and also
    # charge all 3 products + 2 additions of the actual Haar dot, scale folded in.
    ckpt=Path.home()/'hf-releases/dory2-4b-crystalspec-stage1b/model.safetensors'
    size=ckpt.stat().st_size
    total=2*cp['stored_parameters']
    out={}
    for j,arm in enumerate(EXACT,1):
        per=D*(10+3+128*j)
        actual=per+2*D
        ram=2*(52*D*64*j+9)
        out[arm]=dict(design_per_layer=per,design_flops=52*per,design_ratio=52*per/total,
                      haar_per_layer=actual,haar_flops=52*actual,haar_ratio=52*actual/total,
                      factor_bytes=ram,ram_ratio=ram/size,design_ram_ratio=ram/(2.874*2**30),
                      analytic_ok=52*actual/total<=.015 and ram/size<=(.01 if j==1 else .015))
    return dict(model_flops=total,w4_bytes=size,checkpoint=ckpt.parent.name,arms=out)


def aggregate(seed,arm,scope):
    items=seed['stats'][arm]
    if scope=='prefix':
        items={k:v for k,v in items.items() if not k.startswith('14.')}
    elif scope=='L14':
        items={k:v for k,v in items.items() if k.startswith('14.')}
    elif scope=='14.out':
        items={'14.out':items['14.out']}
    count=sum(v['n'] for v in items.values())
    return np.sum([v['sse'] for v in items.values()],axis=0)/count


def table(model,arms,scope,endpoint):
    out={}
    for arm in arms:
        raw=[]
        for data in model['seeds'].values():
            mse=aggregate(data,arm,scope)
            drift=data['errors'][endpoint]['staged'][arm]
            raw.append(np.column_stack((mse,drift)))
        out[arm]=dict(means=np.mean(raw,axis=0).tolist(),by_seed=np.array(raw).tolist())
    return out


def votes(scores):
    def arm(a):
        return np.array(scores[a]['by_seed'])[:,2]
    out={}
    for a in ('B+V','M+V'):
        kh=1-arm(a)/arm('KH')
        identity=1-arm(a)/arm('I')
        ok=(kh>=[.1,.05,.05]) & (identity>=[.2,.1,.1])
        out[a]=dict(vs_KH=kh.tolist(),vs_I=identity.tolist(),joint=int(ok.all(1).sum()),
                    joint_per_seed=ok.all(1).tolist(),metric_counts=ok.sum(0).tolist())
    return out


def recovery(dory):
    out={}
    for key in ('0.out','1.down','2.out','3.down','4.out','5.o','14.out'):
        def vector(a,k='sse',scramble=False):
            v=[(s['column_null'][key][a] if scramble else s['stats'][a][key])[k]
               for s in dory['seeds'].values()]
            return np.array(v)[:,2] if k=='sse' else np.array(v)
        cuts={a:1-vector(a)/vector('I') for a in (*BASE,'Dense')}
        data=dict(cuts={a:v.tolist() for a,v in cuts.items()},
                  mean_cuts={a:float(v.mean()) for a,v in cuts.items()})
        for a in EXACT:
            rec=cuts[a]/cuts['Dense']
            beat=cuts[a]>cuts['Random']
            ok=(cuts['Dense']>0) & (rec>=.75) & beat
            if key in ('2.out','4.out'):
                ok &= cuts[a]>=.2
            data[a]=dict(recovery=rec.tolist(),mean_recovery=float(rec.mean()),
                         beat_random=int(beat.sum()),cut20=int((cuts[a]>=.2).sum()),passes=int(ok.sum()),
                         vs_KH=float((1-vector(a)/vector('KH')).mean()),
                         peak2_cut_KH=float((1-vector(a,'peak2')/vector('KH','peak2')).mean()),
                         scrambled_vs_KH=float((1-vector(a,scramble=True)/vector('KH',scramble=True)).mean()))
        out[key]=data
    return out


def peaks(model,layers,a):
    fp,staged=[],[]
    for seed in model['seeds'].values():
        for layer in layers:
            z=seed['errors'][layer]
            fp.extend(z['fp64'][a])
            staged.extend(z['staged'][a][0])
    return [max(fp),max(staged)]


def summarize(result):
    dory=result['dory']
    tables=dict(prefix=table(dory,ARMS,'prefix','L5'),L14=table(dory,ARMS,'L14','L14'),
                L14_output=table(dory,ARMS,'14.out','gated14'),
                inkling=table(result['inkling'],BASE,'all','L0'),
                gemma=table(result['gemma'],BASE,'all','L0'))
    rec=recovery(dory)
    tests={k:votes(tables[k]) for k in ('prefix','L14','L14_output')}
    tests['pooled_L5']=votes(table(dory,ARMS,'all','L5'))
    tests['pooled_L14']=votes(table(dory,ARMS,'all','L14'))
    gates={}
    for arm in EXACT:
        exact=dict(prefix=peaks(dory,[f'L{i}' for i in range(6)],arm),
                   plus_V=peaks(dory,['L5'],arm+'+V'),L14=peaks(dory,['L14','gated14'],arm),
                   state_exit=peaks(dory,['state_exit'],arm),
                   inkling=peaks(result['inkling'],['post_attn_conv','L0'],arm),
                   gemma=peaks(result['gemma'],['post_attention','post_mlp','L0'],arm))
        w_only=np.array([v[arm]['local_bf16_W_only_vs_W_and_inverse']
                         for s in dory['seeds'].values() for k,v in s['fit'].items() if k in rec])
        full=bool(np.all(np.array(list(exact.values()))<=[1e-12,3e-3]) and w_only[:,1].max()<=.003
                  and all(s['fit']['D_error']==s['fit']['state_exit_D_error']==0 for s in dory['seeds'].values()))
        recovered=all(v[arm]['passes']==5 for v in rec.values())
        joint=np.array([tests[k][arm+'+V']['joint_per_seed'] for k in ('pooled_L5','pooled_L14')])
        count=int(joint.all(0).sum())
        gates[arm]=dict(peaks=exact,local_BF16_W_only_and_full=w_only.max((0,2)).tolist(),
                        exact=full,recovery=recovered,pass_A=full and recovered,
                        pooled_joint=count,drift_ok=count>=4)
    a=any(g['pass_A'] for g in gates.values())
    b=any(g['drift_ok'] and result['overhead']['arms'][arm]['analytic_ok'] for arm,g in gates.items())
    return dict(tables=tables,recovery=rec,votes=tests,arms=gates,
                verdict={'KG-ML6A':'PASS' if a else 'FALSIFIED',
                         'KG-ML6B':'CHECK_MEASURED_R4' if b else 'FALSIFIED'})


def main():
    init()
    check_math()
    if PREPARE or any(not (CACHE/f'{s}-{i}.{suffix}').exists()
                      for s in SEEDS for i in LAYERS for suffix in ('npy','json')):
        core.prefit()
    results=dict(protocol_sha256=digest((ROOT/'PROTOCOL.md').read_bytes()),seeds=SEEDS,
        conventions=dict(stages=['BF16','W3','W4'],table_columns=['weight MSE','token L2','Dory t4 L2'],
            rotations='B=one stage, M=Monarch. P indices arange(d).reshape(-1,64).T.ravel().',
            reference='Native checkpoint weights in FP64. NVFP4 expert weights decoded to FP32 before use.',
            staged='FP32 products, FP64 nonlinearities. BF16 weights and inverse factors, dense U retained FP64. RTN-64 nearest-even with FP16 scales.',
            pooled='All mixer projections, count weighted. L14 probed independently on the same inputs. First loop condition. State/exit operator tested separately.',
            inkling='All selected top-8 experts. Matched MSE over their union per seed. Even/odd gate/up rows.',
            gates='Joint paired W4 over both endpoints. Only +V for B. Measured overhead recorded separately in r4.json.',
            input_ablation='Only arms ending +In use online KH and input-column KH. No vote.',
            timing='Single thread FP32 matvec and warm inverse, nine medians in R4. Analytic two FLOPs per stored parameter.'))
    results['cache']=dict(dense='All seed x layer orthogonals offline via ml6_core.py',
                           block='Seed 101 fit live, remaining seeds replay SHA-256 checked factors. Refit with --prepare.')
    for name,fn in [('dory',dory),('gemma',gemma),('inkling',inkling)]:
        start=now()
        results[name]=fn()
        CLOCK[name]=now()-start
    results['overhead']=costs(results['dory']['checkpoint'])
    results['summary']=summarize(results)
    sha=save('results_ml6.json',results)
    save('timings_ml6.json',CLOCK)
    print(json.dumps(dict(results_sha256=sha,verdict=results['summary']['verdict']),sort_keys=True))


if __name__=='__main__':
    main()
