"""Full local layers, no downloads, no torch. See PROTOCOL.md and verify_r4.py."""
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PY = '[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3'
if sys.executable != PY or os.getenv('CUDA_VISIBLE_DEVICES') != '' or os.getenv('HF_HUB_OFFLINE') != '1':
    raise RuntimeError('Use the specified offline CPU environment and interpreter')
os.environ.update(NUMPY_MADVISE_HUGEPAGE="0", OPENBLAS_NUM_THREADS='8', OMP_NUM_THREADS='8', OMP_DYNAMIC='FALSE',
                  OPENBLAS_THREAD_TIMEOUT='12', OMP_WAIT_POLICY='PASSIVE', OPENBLAS_MAIN_FREE='1')
os.sched_setaffinity(0, set(range(8)))
import ctypes as ct
import hashlib
import json
import struct
from collections import Counter
from math import prod
import subprocess
import tempfile
from time import perf_counter as now

import numpy as np
from scipy import linalg as la
from scipy.special import expit

SEEDS = (101, 202, 303, 404, 505)

D, L = 3072, 16
FIT = (0, 1, 5)
OUT = {'o','out','down'}
STAGES = ('bf16','w3','w4')
LAWS = ('token','t4')
SNAPS = {
    'dory': ('nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16','d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be'),
    'ink': ('thinkingmachines--Inkling-2-Mini','c9d028302cd0f035fdf8e7e91f089a4ce94d2195')}
PROJ = {'linear_attention':dict(z=3072,v=9216,k=1536,q=512,b=288,a=96,out=3072),
        'mlp':dict(up=12288,down=12288),'full_attention':dict(q=3072,k=1024,v=1024,o=3072)}
TIMES = {}
BUFF = np.empty(3072*12288, 'f')


def require(test, message):
    if not test:
        raise RuntimeError(message)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def save(name, data):
    out = json.dumps(data, sort_keys=True, indent=1, allow_nan=False) + '\n'
    (ROOT / name).write_text(out)
    return digest(out.encode())


def helpers():
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        path = Path(tmp) / 'helpers.so'
        subprocess.run(['g++', '-std=c++17', '-O3', '-march=native', '-mprefer-vector-width=512', '-fopenmp', '-fPIC',
                        '-shared', str(ROOT/'kernels.cpp'), '-o', str(path)], check=True,
                       env={**os.environ, 'TMPDIR': tmp})
        lib = ct.CDLL(str(path))
    p, n = ct.c_void_p, ct.c_int
    for f,args in [(lib.moments,[p,p,ct.c_long,p]),(lib.signed_kh,[p]*3+[n]*3),
                   (lib.project,[p]*5+[n]*3+[p]),(lib.recurrence,[p]*6+[n]),
                   (lib.store64,[p,ct.c_long]),(lib.skew,[p,p,n]),(lib.scramble,[p]*3+[n]*2)]:
        f.argtypes, f.restype = args, None
    from scipy import __file__ as scipy_path
    blas = ct.CDLL(str(next((Path(scipy_path).parent.parent/'scipy.libs').glob('libscipy_openblas*.so'))))
    blas.scipy_openblas_set_num_threads.argtypes=[n]
    blas.scipy_openblas_set_num_threads.restype=None
    return lib,blas


def panel(w, x=None):
    rows,cols = w.shape
    require(w.flags.c_contiguous and w.dtype==np.float32 and rows%32==cols%64==0
            and cols<=12288, 'panel layout')
    if x is None:
        x = np.empty((3,0,cols),'f')
    x = np.ascontiguousarray(x,'f').reshape(3,-1,cols)
    y = np.empty((3,x.shape[1],rows),'f')
    p = np.empty((rows,6))
    blas.scipy_openblas_set_num_threads(1)
    kernel.project(w.ctypes.data,x.ctypes.data,y.ctypes.data,BUFF.ctypes.data,p.ctypes.data,
                   rows,cols,x.shape[1],blas.scipy_cblas_sgemm)
    blas.scipy_openblas_set_num_threads(8)
    return y.astype(float),p


def bf16(a):
    u = a.astype('f',copy=False).view('u4')
    return ((u+32767+((u>>16)&1)) & 0xffff0000).view('f').astype(float)


def selftest():
    g = np.random.default_rng(42)
    w = g.normal(0,.02,(96,256)).astype('f')
    w[0] = 0
    w[1,:4] = [7,.5,1.5,-2.5]
    w[2,:4] = [3,.5,1.5,-2.5]
    w[3,:4] = [0.,-0.,1+2**-8,1+3*2**-8]
    temp = w.astype(float)
    kernel.store64(temp.ctypes.data,temp.size)
    require(np.array_equal(bf16(w),temp),'replay storage')
    b = bf16(w).reshape(-1,64)
    x = np.broadcast_to(np.eye(256),(3,256,256))
    y,p = panel(w,x)
    for j,cap in enumerate((0,3,7)):
        if cap:
            peak = np.max(np.abs(b),axis=1,keepdims=True)
            scale = np.where(peak>0,peak/cap,1).astype('f2').astype(float)
            ref = (scale*np.clip(np.rint(b/scale),-cap,cap)).reshape(w.shape)
        else:
            ref = b.reshape(w.shape)
        require(np.array_equal(y[j].T,ref) and np.allclose(p[:,j],np.sum((w-ref)**2,axis=1),
                rtol=2e-6,atol=1e-15),'RTN reference')
    c = np.empty_like(w)
    require(np.isclose(moments(w,c),np.sum(w.astype(float)**4)) and np.array_equal(c,w*w*w),'cube')


def moments(w, cube=None):
    require(w.dtype == np.float32 and w.flags.c_contiguous and w.size % 4096 == 0, 'moments')
    p = np.empty(w.size // 4096)
    kernel.moments(w.ctypes.data, cube.ctypes.data if cube is not None else None,
                   w.size, p.ctypes.data)
    return float(p.sum())


def gram(q):
    if q.ndim == 3:
        return float(la.norm(q.swapaxes(1,2) @ q - np.eye(q.shape[-1]), check_finite=False))
    z = la.blas.dsyrk(1., q.T, trans=0)
    z.flat[::len(q)+1] -= 1
    return float(np.sqrt(2*np.einsum('ij,ij->',z,z) - z.diagonal()@z.diagonal()))


def column_null(w,rng):
    p = rng.permutation(w.shape[1]).astype('i')
    y = np.empty_like(w)
    require(y.flags.c_contiguous and w.dtype==np.float32,'column null')
    kernel.scramble(w.ctypes.data,y.ctypes.data,p.ctypes.data,*w.shape)
    require(np.array_equal(w[0,p],y[0]),'scramble')
    return y


def rotate(weights, r, dest=None):
    z = r.astype('f')
    if dest is None:
        dest = {k:np.empty_like(w) for k,w in weights.items()}
    for k,w in weights.items():
        if k[1] in OUT:
            np.matmul(z,w,out=dest[k])
        else:
            np.matmul(w,z.T,out=dest[k])
    return dest


def skew_direction(a,diagnostic=None):
    # Estimate the spectral radius using a fixed probe. Backtrack against Phi itself.
    if a.ndim==2:
        require(a.dtype==np.float32 and a.flags.f_contiguous and len(a)%32==0,'skew layout')
        s = np.empty(a.shape,'f')
        kernel.skew(a.ctypes.data,s.ctypes.data,len(a))
    else:
        s = a - a.swapaxes(-2,-1)
    if diagnostic is not None:
        # Separate FP64 Lanczos check. The seven-step optimizer below is unchanged.
        from scipy.sparse.linalg import LinearOperator, eigsh
        start = now()
        m = s.astype(float)
        v0 = np.random.default_rng(13).standard_normal(len(s))
        op = LinearOperator(m.shape, matvec=lambda x: m.T @ (m @ x), dtype=float)
        ev,vec = eigsh(op,k=1,which='LA',v0=v0,tol=1e-10)
        residual = np.linalg.norm(op @ vec[:,0] - ev[0]*vec[:,0])/ev[0]
        require(residual<1e-8 and ev[0]>0,'gradient spectral norm')
        fro = float(np.sqrt(np.einsum('ij,ij->',m,m)))
        spectral = float(np.sqrt(ev[0]))
        diagnostic.update(fro=fro,op=spectral,ratio=fro/(np.sqrt(len(s))*spectral),
                          relative_eigen_residual=float(residual))
        TIMES['last_spectral_s'] = now()-start
    v = np.random.default_rng(13).standard_normal((*s.shape[:-1],1)).astype('f')
    for _ in range(7):
        v = s @ v
        length = np.linalg.norm(v, axis=-2, keepdims=True)
        v /= np.maximum(length, 1e-32)
    return np.multiply(s, .18 / np.maximum(length.astype(float),1e-32), dtype=float)


def cayley(a):
    if a.ndim == 3:
        eye = np.eye(a.shape[-1])
        return np.linalg.solve(eye + a, eye - a)
    # In current output coordinates the update multiplies on the left.
    p, m = a.copy(order='F'), np.negative(a, order='F')
    p.flat[::len(a)+1] += 1
    m.flat[::len(a)+1] += 1
    # General LU solve, no condition estimation (I + skew is nonsingular).
    _, _, u, info = la.lapack.dgesv(p, m, overwrite_a=True, overwrite_b=True)
    require(info == 0, 'Cayley solve')
    return u


def quartic(w):
    return sum(moments(v) for v in w.values())


def gradient(w, d, diagnostic=None):
    phi = 0.
    a = np.zeros((d,d), 'f', order='F')
    for name,x in w.items():
        g = BUFF[:x.size].reshape(x.shape)
        phi += moments(x,g)
        # All terms written as G^T W, with outgoing matrices logically transposed.
        is_in = name[1] not in OUT
        a = la.blas.sgemm(1.,g.T,x.T,trans_a=not is_in,trans_b=is_in,
                          beta=1.,c=a,overwrite_c=True)
        del g
    return phi,skew_direction(a,diagnostic)


def residual_step(w, r, dest, diagnostic):
    phi,direction = gradient(w,len(r),diagnostic)
    for back in range(10):
        u = cayley(direction if back==0 else direction * (.5**back))
        nxt = rotate(w,u,dest)
        loss = quartic(nxt)
        if loss < phi:
            return nxt, u @ r, [phi,loss,back]
        del nxt
    raise RuntimeError('R descent')


def kh(d,seed):
    odd = 3 if d==D else 9
    signs = np.random.default_rng([seed,d,1701]).choice([-1.,1.],d)
    h = la.hadamard(d//odd)/np.sqrt(d//odd)
    return np.kron(h,np.full((odd,odd),2/odd)-np.eye(odd))*signs,signs.astype('f')


def signed(w,signs):
    out = {}
    for key,x in w.items():
        left = key[1] in OUT
        n = x.size//D
        require(x.dtype==np.float32 and x.flags.c_contiguous and n%16==0 and
                x.shape==((D,n) if left else (n,D)), 'signed KH')
        y = np.empty_like(x)
        kernel.signed_kh(x.ctypes.data,y.ctypes.data,signs.ctypes.data,D,n,int(left))
        out[key] = y
    return out


def block(w):
    h = la.hadamard(64).astype('f')/8
    return {i: (h @ x.reshape(-1,64,x.shape[1])).reshape(x.shape) if i[1] in OUT else
            (x.reshape(-1,64) @ h).reshape(x.shape) for i,x in w.items()}


def vo(w,v):
    """One bilateral value basis per KV head, replicated on its three O inputs."""
    z = w[5,'v']
    a = v.astype(z.dtype,copy=False)
    o = w[5,'o'].reshape(D,8,3,128).transpose(1,2,0,3)
    vnew = (a @ z.reshape(8,128,D)).reshape(-1,D)
    onew = (o @ a.transpose(0,2,1)[:,None]).transpose(2,0,1,3)
    return {(5,'v'):vnew,(5,'o'):np.ascontiguousarray(onew.reshape(D,D))}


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


class Checkpoint:
    def __init__(self, name):
        repo,rev = SNAPS[name]
        self.path = Path.home()/'.cache/huggingface/hub'/('models--'+repo)/'snapshots'/rev
        cfg = (self.path/'config.json').read_bytes()
        idx = (self.path/'model.safetensors.index.json').read_bytes()
        self.config = json.loads(cfg)
        self.entries = {}
        self.meta = dict(repo=repo, revision=rev, config_sha256=digest(cfg),
                         index_sha256=digest(idx),config=self.config,shards={},reads={})
        mapping = json.loads(idx)['weight_map']
        for file in sorted(set(mapping.values())):
            path = self.path/file
            with path.open('rb') as f:
                start = struct.unpack('<Q',f.read(8))[0]
                header = f.read(start)
            self.meta['shards'][file] = dict(header_sha256=digest(header),blob=path.resolve().name)
            for key,e in json.loads(header).items():
                if key=='__metadata__':
                    continue
                require(mapping[key]==file and key not in self.entries,key)
                lo,hi = e['data_offsets']
                self.entries[key] = dict(file=file,offset=start+8+lo,bytes=hi-lo,
                                         shape=e['shape'],dtype=e['dtype'])
        require(mapping.keys()==self.entries.keys(),'shard index')

    def read(self,key,rows=None):
        e = self.entries[key]
        shape = e['shape']
        dt = {'BF16':'<u2','F32':'<f4','F8_E4M3':'u1','U8':'u1'}[e['dtype']]
        stride = prod(shape[1:])*np.dtype(dt).itemsize
        require(e['bytes']==prod(shape)*np.dtype(dt).itemsize,key)
        with (self.path/e['file']).open('rb') as f:
            if rows is None:
                f.seek(e['offset'])
                data = f.read(e['bytes'])
                self.meta['reads'][key] = digest(data)
            else:
                parts = []
                for i in rows:
                    require(0<=i<shape[0],key)
                    f.seek(e['offset']+int(i)*stride)
                    parts.append(f.read(stride))
                data = b''.join(parts)
                shape = [len(rows),*shape[1:]]
                self.meta['reads'][key+'[rows]'] = digest(data)
        a = np.frombuffer(data,dt).reshape(shape)
        if dt=='<u2':
            a = a.astype('u4')
            a <<= 16
            return a.view('f')
        return a


def load_prefix(cp,start_x):
    base,gains,internal = {},{},{}
    states = [start_x]
    for i,kind in enumerate(cp.config['layer_types'][:6]):
        path = f'model.layers.{i}.'
        gains[i] = cp.read(path+'norm.weight')
        if kind=='linear_attention':
            internal[i] = [cp.read(path+'mixer.'+k).astype(float)
                           for k in ('conv1d.weight','dt_bias','A_log','norm.weight')]
        def linear(h,name):
            # Native control applies original gains to activations in FP64.
            # Two BF16 operands give an exact FP32 product for the folded arm.
            a = cp.read(path+'mixer.'+name+'_proj.weight')
            y = (h*gains[i] if name not in OUT else h) @ a.astype(float).T
            if name not in OUT:
                a *= gains[i]
            base[i,name] = a
            return y
        states.append(layer(i,states[-1],linear,internal,True))
    return base,internal,states


def rms(x):
    return x/np.sqrt(np.mean(x*x,axis=-1,keepdims=True)+1e-5)


def rel(x,ref):
    e = x-ref
    return float(np.sqrt(np.square(e).sum()/np.square(ref).sum()))


def gdp(p,internal,verify=False):
    conv,dt,alog,gain = internal
    z = p['z']
    taps = np.concatenate((p['v'],p['k'],p['q']),axis=-1).reshape(-1,L,11264)
    y = taps*conv[:,0,3]
    for j in range(1,4):
        y[:,j:] += taps[:,:-j]*conv[:,0,3-j]
    y *= expit(y)
    def unit(a):
        return a/np.sqrt(np.sum(a*a,axis=-1,keepdims=True)+1e-6)
    v = y[:,:,:9216].copy().reshape(-1,3,96,32)
    k = unit(y[:,:,9216:10752].reshape(-1,3,8,64))
    q = unit(y[:,:,10752:].reshape(-1,8,64))/8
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


def layer(i,x,linear,internal,verify=False):
    u = rms(x)
    if i in internal:
        p = {k:linear(u,k) for k in ('z','v','k','q','b','a')}
        return x+linear(gdp(p,internal[i],verify),'out')
    if i==5:
        return x+linear(attention({k:linear(u,k) for k in ('q','k','v')}),'o')
    return x+linear(np.maximum(0,linear(u,'up'))**2,'down')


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


def null_reference(x,base,internal):
    states = [x]
    for i in range(6):
        x = layer(i,x,lambda h,name:h @ base[i,name].astype(float).T,internal)
        states.append(x)
    return states


def errors(y,ref):
    z = y.reshape(-1,len(ref)//(2*L),2,L,ref.shape[-1])
    native_frame = ref.reshape(z.shape[1:])
    return np.sqrt(np.sum((z-native_frame)**2,axis=(-2,-1))/
                   np.sum(native_frame**2,axis=(-2,-1)))


def start(x,r):
    z = x @ r.T
    b = z.copy().reshape(-1,2,L,D)
    b[:,0] = bf16(b[:,0])
    return z,b.reshape(-1,D)


def exact_replay(cp,base,internal,ref,r,v):
    z,b = start(ref[0],r)
    x = np.stack((z,b))
    history = [errors(x @ r,ref[0])]
    for i in range(6):
        def linear(h,name):
            a = base[i,name].astype(float)
            y = r @ a if name in OUT else a @ r.T
            if i==5 and name=='v':
                y = (v @ y.reshape(8,128,D)).reshape(y.shape)
            elif i==5 and name=='o':
                y = (y.reshape(D,8,3,128).transpose(1,2,0,3) @ v.transpose(0,2,1)[:,None]
                    ).transpose(2,0,1,3).reshape(y.shape)
            y = np.ascontiguousarray(y)
            first = h[0] @ y.T
            kernel.store64(y.ctypes.data,y.size)
            return np.stack((first,h[1] @ y.T))
        x = layer(i,x,linear,internal)
        history.append(errors(x @ r,ref[i+1]))
    # A separate readout test on the prefix. No intermediate layers are
    # silently elided in the residual score.
    g = cp.read('model.norm_f.weight')
    rows = np.random.default_rng([101,77]).choice(131072,4096,replace=False)
    head = cp.read('lm_head.weight',rows).astype(float)
    logits = (rms(ref[-1])*g) @ head.T
    w = (head*g) @ r.T
    h = rms(x)
    readout = errors(np.stack((h[0] @ w.T,h[1] @ bf16(w).T)),logits)
    base_error = errors(rms(ref[-1]) @ bf16(head*g).T,logits)
    hist = np.stack(history,axis=-1)
    return dict(rotation_seed=101,axes='precision [FP64,BF16], probe seed, law [token,t4], embed then L0..5',
                relative_l2=hist.tolist(),prefix_peaks=hist[:,:,:,-1].max(axis=(1,2)).tolist(),
                all_layer_peaks=hist.max(axis=(1,2,3)).tolist(),head_rows=len(rows),
                head_relative_l2=readout.tolist(),head_peaks=readout.max(axis=(1,2)).tolist(),
                native_head_fold_only=base_error.tolist())


def projection_stats(p,n):
    sums = p.sum(axis=0)
    return dict(count=n,sse=sums[:3].tolist(),energy=float(sums[3]),
                mean_group_peak_sq=float(sums[4]*64/n),peak=float(p[:,5].max()))


def aggregate(stats):
    n = sum(s['count'] for s in stats.values())
    return dict(count=n,mse=(np.sum([s['sse'] for s in stats.values()],axis=0)/n).tolist(),
                energy=float(sum(s['energy'] for s in stats.values())),
                peak2=float(sum(s['mean_group_peak_sq']*s['count'] for s in stats.values())/n))


def score(w,r,ref,internal,prior=None,rows=None):
    # R and R+V have identical prefixes through L4. Reuse those activations
    # and Q,K only within an exactly matched pair.
    if prior is None:
        _,b = start(ref[0],r)
        x = np.broadcast_to(b,(3,*b.shape))
        hist,stats,cache = [],{},{}
        # One GEMM for all reference frames. V only changes the final mixer.
        cache['ref'] = (np.concatenate(ref[1:]) @ r.T).reshape(6,*b.shape)
        first = 0
    else:
        x,hist,stats,cache = prior
        hist,stats = hist.copy(),stats.copy()
        first = 5
    for i in range(first,6):
        def linear(h,k):
            if prior is not None and k in ('q','k'):
                return cache[k]
            a = w[i,k]
            y,p = panel(a,h)
            stats[f'{i}.{k}'] = projection_stats(p,a.size)
            if rows is not None and k in OUT:
                rows[f'{i}.{k}'] = p
            if i==5 and k in ('q','k'):
                cache[k] = y
            return y
        if i==5:
            before = x,hist.copy(),stats,cache
        x = layer(i,x,linear,internal)
        # Orthogonality makes distances identical in either frame.
        hist.append(errors(x,cache['ref'][i]))
    return dict(**aggregate(stats),projections=stats,
                drift=np.stack(hist,axis=-1).tolist()),before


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


def diagonal_test(r,diags):
    # min_B ||R diag(d) R^T - B||_F / ||d||_2 for diagonal B.
    # The orthogonal projection onto the diagonal has coefficients R**2 @ d.
    flat = np.vstack(list(diags.values()))
    nearest = flat @ (r*r).T
    defect = np.sqrt(np.maximum(0,1-(nearest*nearest).sum(1)/(flat*flat).sum(1)))
    return {k:dict(relative_offdiag=float(e),min=float(v.min()),max=float(v.max()),
                   distinct=len(np.unique(v))) for (k,v),e in zip(diags.items(),defect,strict=True)}


def loop_audit(cp,r,ref):
    def affine(key,x):
        return x @ cp.read('model.'+key+'.weight').astype(float).T+cp.read('model.'+key+'.bias')
    def position(u):
        t = np.asarray(u)[:,None]*np.exp(-np.log(100)*np.arange(128)/128)*100
        return np.column_stack((np.cos(t),np.sin(t)))
    pos = np.column_stack((position([.25,.5,.75,1]),position([1]*4)))
    h = affine('loop_conditioner.mlp.0',pos)
    c = affine('loop_conditioner.mlp.2',h*expit(h))
    gains = {}
    for i in range(14,52):
        for key in ('gamma_head','gate_head'):
            y = 1+affine(f'layers.{i}.loop_conditioning.{key}',c if i<38 else c[-1:])
            for j,a in enumerate(y):
                gains[f'{i}.{key}.{j if i<38 else "output"}'] = a
    seam = cp.read('model.loop_seam.entry_norm.weight')
    for key in ('entry_gamma','input_mix','exit_gate'):
        for j,a in enumerate(affine('loop_seam.'+key,c)):
            if j or key=='exit_gate':
                gains[f'seam.{key}.{j}'] = ((1+a)*seam if key=='entry_gamma'
                                           else a+int(key=='exit_gate' and j==0))
    # Actual token-dependent nonlinear update at a legal input. Even new_basis
    # diagonal coefficients chosen by the best Frobenius projection cannot match.
    state,new = ref[0][:L],ref[-1][:L]
    z = 2*state
    a = np.logaddexp(0,cp.read('model.state_update.base_alpha_raw').astype(float))
    step = expit(affine('state_update.proj',z))*a
    gains['state.step.0'],gains['state.step.1'] = step[:2]
    fused = step*gains['seam.exit_gate.0']
    gains['state.with_exit.0'] = fused[0]
    report = diagonal_test(r,gains)
    delta = new-state
    target = (state+fused*delta) @ r.T
    w = cp.read('model.state_update.proj.weight').astype(float) @ r.T
    def counterexample(store):
        f = bf16 if store else lambda x:x
        st = f(state @ r.T)
        step_r = a*expit((2*st) @ f(w).T+cp.read('model.state_update.proj.bias'))
        guess = st+step_r*gains['seam.exit_gate.0']*(f(new @ r.T)-st)
        return rel(guess,target)
    return dict(diagonal_tests=report,conditioner_budget=4,
                layer_post_gates_nonconstant=sum(all(report[k]['distinct']>1 for k in report
                     if k.startswith(f'{i}.gate_head.')) for i in range(14,52)),
                state_input='2 * held-out token embeddings, prefix output as new_state (operator test)',
                state_exit_error_fp64=counterexample(False),state_exit_error_bf16=counterexample(True),
                state_step_token_difference=float(la.norm(step[0]-step[1])),
                obstruction=report['state.with_exit.0']['relative_offdiag']>1e-10)


def legacy():
    path = ROOT/'../strike_ml5_full_layer_cayley/results_ml5.json'
    blob = path.read_bytes()
    require(digest(blob)=='52042d40c075a8f90eca72ece3f42efd45210c2f98bc082991f63100f500f594',
            'ML-5 provenance')
    src = json.loads(blob)['models']['dory']['fits']
    n = PROJ['mlp'] | PROJ['full_attention']
    means = {}
    for arm in ('I','KH','KHQC5','KHQC5V'):
        fits = [src[arm if arm=='I' else f'{arm}.{s}']['projection_mse'] for s in SEEDS]
        means[arm] = {k:float(np.mean([f[k][-1] for f in fits])*d*D) for k,d in n.items()}
    return dict(sha256=digest(blob),w4_sse=means,attribution=attribute(means))


def attribute(sse):
    def diff(a,b):
        return {k:sse[a][k]-sse[b][k] for k in sse[a]}
    total = sum(diff('I','KHQC5V').values())
    return dict(net_sse=total,kh_fraction=sum(diff('I','KH').values())/total,
                qc_by_projection_fraction={k:v/total for k,v in diff('KH','KHQC5').items()},
                value_fraction=sum(diff('KHQC5','KHQC5V').values())/total,
                identity_to_final_fraction={k:v/total for k,v in diff('I','KHQC5V').items()})


def channel_test(before,after):
    result = {}
    for k,a in before.items():
        b = after[k]
        sse_delta = a[:,2]-b[:,2]
        top = np.argsort(a[:,5],kind='stable')[-int(np.ceil(.01*len(a))):]
        # Hold the KH SSE per unit peak^2 fixed and change only the scale proxy.
        full = float(sse_delta.sum())
        predicted = float(a[:,2].sum()*(1-b[:,4].sum()/a[:,4].sum()))
        result[k] = dict(saved_sse=full,top1pct_by_KH_channel_max_saved=float(sse_delta[top].sum()),
                         peak2_predicted_saving=predicted,
                         peak2_ratio=float(b[:,4].sum()/a[:,4].sum()),
                         energy_ratio=float(b[:,3].sum()/a[:,3].sum()),
                         peak_ratio=float(b[:,5].max()/a[:,5].max()))
    return result


def fit(w,r,diagnostic=None):
    # Own the input buffers. Alternate only after accepting a full trial.
    trace = []
    dest = {k:np.empty_like(a) for k,a in w.items()}
    for i in range(5):
        nxt,r,step = residual_step(w,r,dest,diagnostic if i==0 else None)
        dest,w = w,nxt
        trace.append(step)
    return w,r,trace


def evaluate_dory():
    t = now()
    cp = Checkpoint('dory')
    inventory(cp)
    x = probes(cp)
    base,it,ref = load_prefix(cp,x)
    TIMES['native_s'] = now()-t
    t = now()
    for a in base.values():
        panel(a)
    TIMES['quant_panels_s'] = now()-t
    t = now()
    rng = np.random.default_rng(20261225)
    scrambled = {k:column_null(a,rng) for k,a in base.items()}
    ref_null = null_reference(x,scrambled,it)
    TIMES['null_s'] = now()-t
    results = dict(checkpoint=cp.meta,clean={},scrambled={},fits={},channels={})
    spectral = results['step1_skew'] = {'I':{},'KH':{}}
    t = now()
    gradient({k:w for k,w in base.items() if k[0] in FIT},D,spectral['I'])
    TIMES.pop('last_spectral_s')
    TIMES['identity_gradient_s'] = now()-t
    sources = [('clean',base,ref),('scrambled',scrambled,ref_null)]
    t = now()
    for title,w,native_ref in sources:
        results[title]['I'] = score(w,np.eye(D),native_ref,it)[0]
        block64 = np.kron(np.eye(D//64),la.hadamard(64)/8)
        results[title]['Block64'] = score(block(w),block64,native_ref,it)[0]
    TIMES['fixed_s'] = now()-t
    TIMES['seeds'] = {}
    for j,seed in enumerate(SEEDS):
        start_time = now()
        key = str(seed)
        clock = TIMES['seeds'][key] = {}
        prefix = [a[2*L*j:2*L*(j+1)] for a in ref]
        null = [a[2*L*j:2*L*(j+1)] for a in ref_null]
        clean = results['clean'][key] = {}
        other = results['scrambled'][key] = {}
        r,s = kh(D,seed)
        init = signed(base,s)
        clock['kh_s'] = now()-start_time
        if j==0:
            for k,w in base.items():
                a,b = (w.T,init[k].T) if k[1] in OUT else (w,init[k])
                require(rel(a[:4] @ r.T,b[:4])<2e-6,'KH orientation')
        before,after = {},{}
        clean['KH'] = score(init,r,prefix,it,rows=before)[0]
        init = {k:a for k,a in init.items() if k[0] in FIT}
        other['KH'] = score(signed(scrambled,s),r,null,it)[0]
        t = now()
        spectral['KH'][key] = {}
        converted,r,trace = fit(init,r,spectral['KH'][key])
        del init
        clock['spectral_s'] = TIMES.pop('last_spectral_s')
        clock['qc_s'] = now()-t-clock['spectral_s']
        t = now()
        held = {k:a for k,a in base.items() if k[0] not in FIT}
        converted.update(rotate(held,r))
        clock['held_rotate_s'] = now()-t
        t = now()
        v,steps = head_fit(converted)
        clock['v_s'] = now()-t
        results['fits'][key] = dict(R_trace=trace,V_trace=steps,R_gram=gram(r),V_gram=gram(v),
                                    R_sha256=digest(r.tobytes()),V_sha256=digest(v.tobytes()))
        t = now()
        clean['KHQC5'],cache = score(converted,r,prefix,it,rows=after)
        clean['KHQC5V'] = score(vo(converted,v),r,prefix,it,prior=cache)[0]
        clock['score_s'] = now()-t
        results['channels'][key] = channel_test(before,after)
        t = now()
        # Column permutation on outputs commutes with left multiplication.
        rng = np.random.default_rng(20261225)
        permuted = {}
        for k,a in base.items():
            if k[1] in OUT:
                permuted[k] = column_null(converted[k],rng)
            else:
                rng.permutation(a.shape[1])
        del converted
        permuted.update(rotate({k:a for k,a in scrambled.items() if k[1] not in OUT},r))
        other['KHQC5'],cache = score(permuted,r,null,it)
        other['KHQC5V'] = score(vo(permuted,v),r,null,it,prior=cache)[0]
        del permuted,cache
        clock['null_hybrid_s'] = now()-t
        if j==0:
            t = now()
            results['loop'] = loop_audit(cp,r,ref)
            results['replay'] = exact_replay(cp,base,it,ref,r,v)
            clock['audit_s'] = now()-t
        clock['total_s'] = now()-start_time
    results['fit_elements'] = sum(a.size for k,a in base.items() if k[0] in FIT)
    return results


def expert0(cp,key):
    # ModelOpt NVFP4, packed low nibble first, E4M3 scale per 16 weights.
    codes = cp.read(key,[0])[0]
    u = cp.read(key+'_scale',[0])[0]
    amax = cp.read(key+'_amax')[0]
    denom = cp.read(key+'_outer_scale_denominator')[0]
    require(denom==2688 and u.max()<=126,'NVFP4 scale')
    exp = (u//8).astype('i')
    scales = np.ldexp(np.where(exp==0,0.,1.)+(u%8)/8,np.maximum(exp,1)-7)
    table = np.array([0,.5,1,1.5,2,3,4,6],dtype='f')
    values = np.r_[table,-table][np.stack((codes&15,codes>>4),axis=-1)]
    w = (values.reshape(*u.shape,16)*(scales*amax/denom).astype('f')[:,:,None]).reshape(len(u),-1)
    require(abs(np.max(np.abs(w))/amax-1)<1e-5,'NVFP4 dynamic range')
    return w


def inkling():
    t = now()
    cp = Checkpoint('ink')
    pre = 'model.llm.layers.0.'
    cp.meta['layer0'] = {k:e for k,e in cp.entries.items() if k.startswith(pre)}
    cp.meta['loop_gates'] = {k:e for k,e in cp.entries.items() if k.startswith('model.llm.layers.6.controllers.')}
    path = Path(sys.prefix)/'lib/python3.12/site-packages/transformers/models/inkling2_loop/modeling_inkling2_loop.py'
    cp.meta['transformers_sha256'] = digest(path.read_bytes())
    norms = {k:cp.read(pre+k+'_norm.weight') for k in ('attn','mlp')}
    w = {}
    names = dict(q='wq_du',k='wk_dv',v='wv_dv',o='wo_ud',gate='gate_attn',rel='wr_du',sink='attn_sink_proj')
    for name,source in names.items():
        a = cp.read(pre+'attn.'+source+'.weight')
        if name!='o':
            a *= norms['attn']
        # Extra zeros only satisfy kernel row alignment. Dropped in statistics.
        w[0,name] = np.pad(a,((0,8),(0,0))) if name=='sink' else a
    w[0,'router'] = cp.read(pre+'mlp.gate.weight')*norms['mlp']
    w[0,'up'] = expert0(cp,pre+'mlp.experts.w13_weight')*norms['mlp']
    w[0,'down'] = expert0(cp,pre+'mlp.experts.w2_weight')
    def measure(data):
        stats = {}
        for (_,name),x in data.items():
            a = panel(x)[1]
            if name=='sink':
                a = a[:24]
            stats[name] = projection_stats(a,len(a)*x.shape[1])
        dense = {k:v for k,v in stats.items() if k not in ('up','down')}
        return dict(**aggregate(stats),dense_only=aggregate(dense),projections=stats)
    stats = {'I':measure(w)}
    r,_ = kh(2304,101)
    a = rotate(w,r)
    stats['KH'] = measure(a)
    a,r,trace = fit(a,r)
    stats['KHQC5'] = measure(a)
    taps = {}
    for k in ('attn','mlp'):
        z = cp.read(pre+k+'_sconv.weight')[:,0].astype(float)
        z[:,-1] += 1
        taps.update({f'{k}.{i}':u for i,u in enumerate(z.T)})
    # Distinct impulse responses (also test modulo scale, as a static
    # channel gain could otherwise move into the preceding projection).
    coeff = np.stack(list(taps.values()),axis=1)
    joint = len(np.unique(coeff,axis=0))
    u = coeff[:,:4]
    ratios = u/u[np.arange(len(u)),np.argmax(abs(u),axis=1),None]
    distinct = len(np.unique(ratios,axis=0))
    tests = diagonal_test(r,taps)
    TIMES['inkling_s'] = now()-t
    return dict(checkpoint=cp.meta,seed=101,stats=stats,R_trace=trace,R_gram=gram(r),
                tap_tests=tests,distinct_joint_taps=joint,distinct_attn_taps_up_to_scale=distinct,
                norm_unique={k:len(np.unique(v)) for k,v in norms.items()},
                dense_offline=bool(distinct==1 and joint==1),
                scope='L0 all attention maps, router and NVFP4 expert 0 decoded to FP32. Weight diagnostic only.')


def arm_data(section,j,arm):
    return section[arm] if arm in ('I','Block64') else section[str(SEEDS[j])][arm]


def summary(section):
    arms = ('I','Block64','KH','KHQC5','KHQC5V')
    out = {}
    for stage,bit in enumerate(STAGES):
        scores,means,votes = {},{},{}
        for arm in arms:
            values = []
            for j in range(len(SEEDS)):
                a = arm_data(section,j,arm)
                b = j if arm in ('I','Block64') else 0
                token,t4 = np.array(a['drift'])[stage,b,:,-1]
                values.append([a['mse'][stage],token,t4])
            scores[arm] = np.array(values)
            means[arm] = np.mean(values,axis=0).tolist()
        if stage:
            for arm in arms[3:]:
                gains = {k:1-scores[arm]/scores[k] for k in arms[:3]}
                ok = (gains['I']>=[.2,.1,.1]) & (gains['KH']>=[.1,.05,.05])
                passed = np.column_stack((ok[:,0],ok[:,0]&ok[:,1],ok[:,0]&ok[:,2],ok.all(axis=1)))
                votes[arm] = dict(counts=passed.sum(0).tolist(),per_seed=passed.tolist(),
                                  gains={k:v.tolist() for k,v in gains.items()},
                                  mean_paired_gain={k:v.mean(0).tolist() for k,v in gains.items()})
        out[bit] = dict(means=means,votes=votes)
    return out


def attribution(section):
    def group(k):
        i,n = k.split('.')
        if i in ('0','2','4'):
            return 'GDP.out' if n=='out' else 'GDP.in'
        return ('MLP.' if i in ('1','3') else 'GQA.')+n
    scores = {}
    for arm in ('I','Block64','KH','KHQC5','KHQC5V'):
        by_name = {}
        for j in range(len(SEEDS)):
            for name,p in arm_data(section,j,arm)['projections'].items():
                by_name.setdefault(name,[]).append(p['sse'][2])
        scores[arm] = {k:float(np.mean(v)) for k,v in by_name.items()}
    grouped = {a:{g:sum(v for k,v in data.items() if group(k)==g)
                  for g in sorted(set(map(group,data)))} for a,data in scores.items()}
    return dict(w4_sse=scores,groups=grouped,projection_shares=attribute(scores),group_shares=attribute(grouped))


def verdict(dory,clean):
    replay = dory['replay']
    peaks = {arm:max(float(np.max(np.array(arm_data(dory['clean'],j,arm)['drift'])[0,:,:,-1]))
                     for j in range(len(SEEDS))) for arm in ('I','Block64','KH','KHQC5','KHQC5V')}
    fp64,bf = replay['prefix_peaks']
    exact = fp64<=1e-12
    storage = max(bf,peaks['KHQC5V'])<=5e-3
    blocked = dory['loop']['obstruction']
    g1 = exact and storage and not blocked
    wins = {bit:{arm:v['counts'][-1] for arm,v in clean[bit]['votes'].items()} for bit in STAGES[1:]}
    prefix_win = any(count>=4 and peaks[arm]<=5e-3 for arm,count in wins['w4'].items())
    g2 = g1 and prefix_win
    return dict(KG_ML5B_1='PASS' if g1 else 'FALSIFIED',
                KG_ML5B_2='PASS' if g2 else ('PARTIAL' if prefix_win else 'FALSIFIED'),
                prefix_fp64=exact,prefix_bf16=storage,full_architecture_blocked=blocked,
                clean_bf16_peak=peaks,joint_votes=wins)


def main():
    global kernel,blas
    kernel,blas = helpers()
    selftest()
    history = legacy()
    dory = evaluate_dory()
    ink = inkling()
    clean = summary(dory['clean'])
    gates = verdict(dory,clean)
    result = dict(protocol=dict(sha256=digest((ROOT/'PROTOCOL.md').read_bytes()),seeds=SEEDS,
                    fit_layers=FIT,scored_layers=list(range(6)),sequence_length=L,stages=STAGES,laws=LAWS,
                    drift_axes='stage, seed (one for signed arms), law, layer',
                    summary_order='element MSE, token relative L2, t4 relative L2',
                    vote_order='MSE, MSE + token, MSE + t4, all (both controls)',
                    units='gains and shares are fractions, W3/W4 include BF16 staging and FP16 scales',
                    arithmetic='FP32 working weights and panel GEMM, FP64 nonlinearities, native and exact replay. '
                               'BF16 storage RNE via FP32. The internal GDP parameters remain BF16.'),
                  dory=dory,inkling=ink,summary=clean,scrambled_summary=summary(dory['scrambled']),
                  legacy=history,sop25=attribution(dory['clean']),gates=gates)
    sha = save('results_ml5b.json',result)
    save('timings_ml5b.json',TIMES)
    print(json.dumps(dict(gates=gates,summary={k:v['means'] for k,v in clean.items()},
                          results_sha256=sha),sort_keys=True,allow_nan=False))


if __name__=='__main__':
    main()
