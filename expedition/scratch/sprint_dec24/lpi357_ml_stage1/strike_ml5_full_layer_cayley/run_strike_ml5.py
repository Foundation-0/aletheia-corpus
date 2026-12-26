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
import subprocess
import tempfile
from time import perf_counter as now

import numpy as np
from scipy import linalg as la

SEEDS = (101, 202, 303, 404, 505)
LAWS = ('normal', 't4')
L = 16
BITS = ('w3', 'w4')
STAGES = ('float', 'bf16', 'direct3', 'direct4', *BITS)
CHECK = (1, 3, 5)
SNAPS = {
    'gemma': ('google--gemma-4-E2B-it', '4adf15748de9e1a0097b6274cee9c15836c41c37'),
    'dory': ('nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16', 'd6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be')}
OUT = {'o', 'down', 'aux_out'}
TIMES = {}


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
        subprocess.run(['g++', '-std=c++17', '-O3', '-march=native', '-fopenmp', '-fPIC',
                        '-shared', str(ROOT/'kernels.cpp'), '-o', str(path)], check=True,
                       env={**os.environ, 'TMPDIR': tmp})
        lib = ct.CDLL(str(path))
    for f in (lib.moments, lib.variants):
        f.argtypes = [ct.c_void_p, ct.c_void_p, ct.c_long, ct.c_void_p]
        f.restype = None
    ptr, num = ct.c_void_p, ct.c_int
    lib.signed_kh.argtypes = [ptr,ptr,ptr,num,num,num]
    lib.tile_o.argtypes = [ptr,ptr,num,num,num,num,num]
    lib.scramble.argtypes = [ptr,ptr,ptr,num,num]
    for f in (lib.signed_kh,lib.tile_o,lib.scramble):
        f.restype = None
    return lib


def moments(w, cube=None):
    require(w.dtype == np.float32 and w.flags.c_contiguous and w.size % 4096 == 0, 'moments')
    p = np.empty(w.size // 4096)
    kernel.moments(w.ctypes.data, cube.ctypes.data if cube is not None else None,
                   w.size, p.ctypes.data)
    return float(p.sum())


def panel_init():
    from scipy import __file__ as scipy_path
    blas = ct.CDLL(str(next((Path(scipy_path).parent.parent/'scipy.libs').glob('libscipy_openblas*.so'))))
    blas.scipy_openblas_set_num_threads.argtypes=[ct.c_int]
    blas.scipy_openblas_set_num_threads.restype=None
    kernel.project.argtypes = [ct.c_void_p]*5+[ct.c_int]*4+[ct.c_void_p]
    kernel.project.restype=None
    return blas


def panel(x,w):
    rows,cols=w.shape
    n=x.shape[-2]
    require(w.flags.c_contiguous and w.dtype==np.float32 and rows%64==cols%64==0
            and cols<=12288 and x.shape in ((n,cols),(6,n,cols)), 'panel')
    p = np.empty((w.size//4096,5))
    y = np.empty((6,n,rows),'f')
    x = np.ascontiguousarray(x,'f')
    blas.scipy_openblas_set_num_threads(1)
    kernel.project(w.ctypes.data,x.ctypes.data,y.ctypes.data,BUFF.ctypes.data,p.ctypes.data,
                   rows,cols,n,int(x.ndim==2),blas.scipy_cblas_sgemm)
    blas.scipy_openblas_set_num_threads(8)
    return y.astype(float),np.r_[0.,p.sum(axis=0)]


BUFF = np.empty(3072*12288, np.float32)

def variants(w):
    require(w.dtype == np.float32 and w.flags.c_contiguous and w.size % 4096 == 0
            and w.shape[1] % 64 == 0, 'RTN layout')
    v = np.empty((5,*w.shape),np.float32)
    p = np.empty((w.size // 4096, 5))
    kernel.variants(w.ctypes.data, v.ctypes.data, w.size, p.ctypes.data)
    return (w, *v), np.r_[0., p.sum(axis=0)]


def check_kernels():
    w = np.random.default_rng(42).normal(0, .02, (256, 256)).astype('f')
    w[0] = 0
    w[1, :4] = [7, .5, 1.5, -2.5]
    w[2, :4] = [3, .5, 1.5, -2.5]
    w[3, :4] = [0., -0., 1+2**-8, 1+3*2**-8]
    v, e = variants(w)
    u = w.view('u4')
    bf = ((u + 32767 + ((u >> 16) & 1)) & 0xffff0000).view('f')
    require(np.array_equal(bf, v[1]), 'BF16 RNE')
    for i, src in enumerate((w, bf)):
        b = src.reshape(-1, 64).astype(float)
        for j, cap in enumerate((3, 7)):
            peak = np.max(np.abs(b), axis=1, keepdims=True)
            s = np.where(peak > 0, peak/cap, 1).astype('f2').astype(float)
            ref = (s * np.clip(np.rint(b/s), -cap, cap)).reshape(w.shape)
            k = 2+2*i+j
            require(np.array_equal(ref, v[k]) and np.isclose(e[k], np.sum((w-ref)**2),
                    rtol=2e-6), 'RTN reference')
    x = np.random.default_rng(505).standard_normal((6,32,256),dtype=np.float32)
    y,f = panel(x,w)
    require(np.array_equal(e,f) and np.allclose(y,np.stack([a@b.T for a,b in zip(x,v)]),
            rtol=1e-5,atol=2e-5), 'panel reference')
    c = np.empty_like(w)
    require(np.isclose(moments(w, c), np.sum(w.astype(float)**4))
            and np.array_equal(c, w*w*w), 'quartic reference')


class Layers:
    def __init__(self, model):
        self.model = model
        self.gem = model == 'gemma'
        repo, rev = SNAPS[model]
        root = Path.home()/'.cache/huggingface/hub'/('models--'+repo)/'snapshots'/rev
        cfg = (root/'config.json').read_bytes()
        config = json.loads(cfg)
        c = config.get('text_config', config)
        self.d, self.h = c['hidden_size'], c['head_dim']
        self.n, self.k = c['num_attention_heads'], c['num_key_value_heads']
        self.rep, self.eps = self.n//self.k, c['rms_norm_eps']
        self.mid = c['intermediate_size']
        self.meta = dict(repo=repo, revision=rev, config_sha256=digest(cfg), config=c, tensors={})
        if self.gem:
            require(c['layer_types'][0] == 'sliding_attention' and c['sliding_window'] >= L
                    and c['hidden_activation'] == 'gelu_pytorch_tanh', 'Gemma L0')
            self.theta = c['rope_parameters']['sliding_attention']['rope_theta']
            base = 'model.language_model.layers.0.'
            src = root/'model.safetensors'
            a, m = base+'self_attn.', base+'mlp.'
            norm = dict(na=base+'input_layernorm', nm=base+'pre_feedforward_layernorm',
                        pa=base+'post_attention_layernorm', pm=base+'post_feedforward_layernorm',
                        px=base+'post_per_layer_input_norm', nq=a+'q_norm', nk=a+'k_norm')
        else:
            require(c['layer_types'].index('full_attention') == 5 and c['layer_types'][1] == 'mlp'
                    and c['hidden_act'] == 'relu2' and c['n_input_layers'] > 5, 'Dory L1,L5')
            src = root/'model-00001-of-00002.safetensors'
            a, m = 'model.layers.5.mixer.', 'model.layers.1.mixer.'
            norm = dict(na='model.layers.5.norm', nm='model.layers.1.norm')
        names = {i: a+i+'_proj' for i in ('q', 'k', 'v', 'o')}
        names.update(up=m+'up_proj', down=m+'down_proj')
        if self.gem:
            names.update(gate=m+'gate_proj', aux_in=base+'per_layer_input_gate',
                         aux_out=base+'per_layer_projection')
        with src.open('rb') as f:
            off = struct.unpack('<Q', f.read(8))[0]
            header = json.loads(f.read(off))

            def load(key):
                entry = header[key]
                lo, hi = entry['data_offsets']
                pos = 8+off+lo
                f.seek(pos)
                data = f.read(hi-lo)
                require(entry['dtype'] == 'BF16' and len(data) == hi-lo, key)
                self.meta['tensors'][key] = dict(file=src.name, start=pos, bytes=len(data),
                                                 shape=entry['shape'], sha256=digest(data))
                w = np.frombuffer(data, '<u2').astype('u4')
                return (w << 16).view('f').reshape(entry['shape'])
            self.g = {i: load(key+'.weight') for i, key in norm.items()}
            self.raw = {i: load(key+'.weight') for i, key in names.items()}
            if self.gem:
                self.scalar = float(load(base+'layer_scalar')[0])
                gains = np.stack([self.g[i] for i in ('pa','pm','px')], axis=1)
                _, ids, cnt = np.unique(gains, axis=0, return_inverse=True, return_counts=True)
                self.groups = [np.flatnonzero(ids == i) for i in np.flatnonzero(cnt > 1)]
                self.meta['post_gain_classes'] = dict(unique=len(cnt), mixed=cnt[cnt>1].tolist())
                require(all(np.ptp(self.g[i]) == 0 for i in ('nq', 'nk')), 'QK gains')
        self.count = sum(w.size for w in self.raw.values())
        self.meta.update(weights=self.count, grid_bits={b: self.count*(i+3)+self.count//4
                                                      for i,b in enumerate(BITS)})
        t = now()
        self.w = self.raw.copy()
        for i in ('q','k','v','up','gate'):
            if i in self.w:
                self.w[i] = self.w[i] * self.g['na' if i in ('q','k','v') else 'nm']
        self.fold = now()-t

    def probes(self, seeds):
        def draw(seed, d, stream):
            rng = np.random.default_rng([seed, self.d, stream])
            return [rng.standard_normal((L,d)), rng.standard_t(4,(L,d))/np.sqrt(2)]
        self.seeds = seeds
        self.x = np.concatenate([draw(s, self.d, 100) for s in seeds]).reshape(-1, self.d)
        if self.gem:
            self.aux = np.concatenate([draw(s, 256, 101) for s in seeds]).reshape(-1,256)


def gram(q):
    if q.ndim == 3:
        return float(la.norm(q.swapaxes(1,2) @ q - np.eye(q.shape[-1]), check_finite=False))
    z = la.blas.dsyrk(1., q.T, trans=0)
    z.flat[::len(q)+1] -= 1
    return float(np.sqrt(2*np.einsum('ij,ij->',z,z) - z.diagonal()@z.diagonal()))


def orth3(d, seed, weights):
    signs = np.random.default_rng([seed,d,1701]).choice([-1.,1.], d)
    r = np.kron(la.hadamard(d//3)/np.sqrt(d//3), np.full((3,3), 2/3)-np.eye(3))*signs
    signs = signs.astype('f')
    out = {}
    for i,x in weights.items():
        n = x.size//d
        require(x.dtype==np.float32 and x.flags.c_contiguous and d in (1536,3072)
                and x.shape==((d,n) if i in OUT else (n,d)) and n%16==0,'KH shape')
        y = np.empty_like(x)
        kernel.signed_kh(x.ctypes.data,y.ctypes.data,signs.ctypes.data,d,n,int(i in OUT))
        sample = x[:8] if i not in OUT else x.T[:8]
        check = y[:8] if i not in OUT else y.T[:8]
        ref = sample @ r.T
        require(la.norm(check-ref) < 2e-6*la.norm(ref),'KH factorization')
        out[i] = y
    return r,out


def column_null(w,rng):
    p = rng.permutation(w.shape[1]).astype('i')
    y = np.empty_like(w)
    require(y.flags.c_contiguous and w.dtype==np.float32,'column null')
    kernel.scramble(w.ctypes.data,y.ctypes.data,p.ctypes.data,*w.shape)
    require(np.array_equal(w[0,p],y[0]),'scramble')
    return y


def rotate(weights, r):
    z = r.astype('f')
    return {i: z @ w if i in OUT else w @ z.T for i,w in weights.items()}


def skew_direction(a):
    # Estimate the spectral radius using a fixed probe. Backtrack against Phi itself.
    s = a - a.swapaxes(-2,-1)
    v = np.random.default_rng(13).standard_normal((*s.shape[:-1],1)).astype('f')
    for _ in range(7):
        v = s @ v
        length = np.linalg.norm(v, axis=-2, keepdims=True)
        v /= np.maximum(length, 1e-32)
    return s.astype(float) * (.18 / np.maximum(length.astype(float),1e-32))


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


def residual_step(w, r):
    d = r.shape[0]
    phi = 0.
    a = np.zeros((d,d), 'f', order='F')
    for name,x in w.items():
        g = BUFF[:x.size].reshape(x.shape)
        phi += moments(x,g)
        # All terms written as G^T W, with outgoing matrices logically transposed.
        is_in = name not in OUT
        a = la.blas.sgemm(1.,g.T,x.T,trans_a=not is_in,trans_b=is_in,
                          beta=1.,c=a,overwrite_c=True)
        del g
    direction = skew_direction(a)
    for back in range(10):
        u = cayley(direction * (.5**back))
        nxt = rotate(w,u)
        loss = quartic(nxt)
        if loss < phi:
            return nxt, u @ r, [phi,loss,back]
        del nxt
    raise RuntimeError('R descent')


def exact_gemma_step(model, w, r):
    # Projection onto the Lie algebra preserving all three diagonal gains.
    planes = []
    for idx in model.groups:
        a = np.concatenate([x[idx] if name in OUT else x[:,idx].T
                            for name,x in w.items()], axis=1).astype(float)
        planes.append((idx, skew_direction((a*a*a) @ a.T)))
    phi = quartic(w)
    for back in range(15):
        nr = r.copy()
        nxt = {name:x.copy() for name,x in w.items()}
        for idx,s in planes:
            u = cayley(s*(.5**back))
            nr[idx] = u @ r[idx]
            for name,x in nxt.items():
                v = x if name in OUT else x.T
                v[idx] = u @ v[idx]
        loss = quartic(nxt)
        if loss < phi:
            return nxt,nr,[phi,loss,back]
    raise RuntimeError('restricted R descent')


def pack_vo(m, w):
    # Each KV head owns one V block and rep contiguous O column blocks.
    v = w['v'].reshape(m.k,m.h,m.d)
    if v.dtype == np.float32:
        a = np.empty((m.k,m.h,m.rep+1,m.d),'f')
        a[:,:,0] = v
        transfer_o(m,w['o'],a,False)
        return a.reshape(m.k,m.h,-1)
    o = w['o'].T.reshape(m.k,m.rep,m.h,m.d).transpose(0,2,1,3)
    return np.ascontiguousarray(np.concatenate((v[:,:,None,:],o),axis=2)
                                .reshape(m.k,m.h,-1))


def transfer_o(m,o,a,inverse):
    require(m.n==m.rep*m.k and m.h%32==m.d%32==0 and o.shape==(m.d,m.n*m.h)
            and a.shape==(m.k,m.h,m.rep+1,m.d) and a.flags.c_contiguous
            and o.flags.c_contiguous and o.dtype==a.dtype==np.float32,'V/O layout')
    kernel.tile_o(o.ctypes.data,a.ctypes.data,m.d,m.n,m.h,m.rep,int(inverse))


def unpack_vo(m, w, a):
    y = a.reshape(m.k,m.h,m.rep+1,m.d)
    v = np.ascontiguousarray(y[:,:,0].reshape(-1,m.d))
    if y.dtype == np.float32:
        o = np.empty_like(w['o'])
        transfer_o(m,o,y,True)
        return dict(w,v=v,o=o)
    o = np.ascontiguousarray(y[:,:,1:].transpose(0,2,1,3).reshape(-1,m.d).T)
    return dict(w,v=v,o=o)


def head_fit(m,w,k,had):
    t = now()
    a = pack_vo(m,w)
    v = np.broadcast_to(la.hadamard(m.h)/np.sqrt(m.h) if had else np.eye(m.h),
                        (m.k,m.h,m.h)).copy()
    if had:
        a = v.astype('f') @ a
    steps = []
    for _ in range(k):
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
    out = unpack_vo(m,w,a)
    elapsed = now()-t
    return out,v,steps,elapsed


def qk_pairs(m, w):
    # Split-half SO(2) planes commute with Gemma rotary embedding. Both gains
    # are exactly scalar on this layer. The NoPE model admits this subgroup too.
    angle = np.random.default_rng(202).uniform(-np.pi,np.pi,(m.k,1,m.h//2,1))
    c,s = np.cos(angle),np.sin(angle)
    y = w.copy()
    for name in ('q','k'):
        a,b = np.split(w[name].reshape(m.k,-1,m.h,m.d),2,axis=2)
        y[name] = np.concatenate((c*a-s*b,s*a+c*b),axis=2).reshape(w[name].shape).astype('f')
    return y


def intermediate(m,w):
    y = w['down'].reshape(-1,64) @ (la.hadamard(64).astype('f')/8)
    return dict(w,down=y.reshape(w['down'].shape))


def norm(x,eps):
    return x / np.sqrt(np.mean(x*x,axis=-1,keepdims=True)+eps)


def gelu(x):
    return (.5*x)*(1+np.tanh(np.sqrt(2/np.pi)*(x+.044715*x*x*x)))


def attention(m, q,k,v):
    # Leading dimension can batch multiple storage arms and probe seeds.
    q,k,v = [x.reshape(-1,L,n,m.h).transpose(0,2,1,3)
             for x,n in ((q,m.n),(k,m.k),(v,m.k))]
    if m.gem:
        freq = m.theta**(-np.arange(0,m.h,2)/m.h)
        p = np.outer(np.arange(L),freq)
        c,s = np.cos(p),np.sin(p)

        def rope(x,key):
            a,b = np.split(norm(x,m.eps)*m.g[key],2,axis=-1)
            return np.concatenate((c*a-s*b,s*a+c*b),axis=-1)
        q,k,v = rope(q,'nq'),rope(k,'nk'),norm(v,m.eps)
    q = q.reshape(-1,m.k,m.rep,L,m.h)
    z = q @ k[:, :, None].swapaxes(-1,-2)
    if not m.gem:
        z /= np.sqrt(m.h)
    z[...,np.triu_indices(L,1)[0],np.triu_indices(L,1)[1]] = -np.inf
    z = np.exp(z-np.max(z,axis=-1,keepdims=True))
    y = (z/z.sum(axis=-1,keepdims=True)) @ v[:,:,None]
    return y.reshape(-1,m.n,L,m.h).transpose(0,2,1,3).reshape(-1,m.n*m.h)


def reference(m,w,raw=False,online=False):
    # FP64 independent native frame, with the original gain placement.
    def linear(x,i):
        return x @ w[i].astype(float,copy=False).T
    a = norm(m.x,m.eps)
    b = a*m.g['na'] if raw else a
    att = linear(attention(m,*(linear(b,i) for i in ('q','k','v'))),'o')
    if m.gem:
        residual = m.x + norm(att,m.eps)*m.g['pa']
        a = norm(residual,m.eps)
    if raw:
        a = a*m.g['nm']
    u = linear(a,'up')
    hidden = u*gelu(linear(a,'gate')) if m.gem else np.maximum(u,0)**2
    if online:
        hidden = (hidden.reshape(-1,64) @ (la.hadamard(64)/8)).reshape(hidden.shape)
    down = linear(hidden,'down')
    if m.gem:
        residual += norm(down,m.eps)*m.g['pm']
        z = linear(gelu(linear(residual,'aux_in'))*m.aux,'aux_out')
        block = (residual+norm(z,m.eps)*m.g['px'])*m.scalar
    else:
        block = np.concatenate((m.x+att,m.x+down),axis=-1)
    return dict(att=att,down=down,block=block)


def errors(m,pred,truth):
    a = (pred-truth).reshape(-1,len(m.seeds),2,L*truth.shape[-1])
    b = truth.reshape(len(m.seeds),2,-1)
    return np.linalg.norm(a,axis=-1)/np.linalg.norm(b,axis=-1)


def evaluate(m,w,r,exact,online=False,cache=None):
    """Stream one matrix at a time. Share only unchanged projections in V ablations."""
    nr = len(STAGES)
    n = len(m.x)
    shared = {} if cache is None else cache
    sse = {}
    def project(x,i,reuse=False):
        if reuse and i in shared:
            y,sse[i] = shared[i]
            return y
        y,sse[i] = panel(x,w[i])
        if reuse:
            shared[i] = y,sse[i]
        return y
    # Only test boundaries perform basis changes on an exact arm.
    identity = r is m.eye
    if 'inputs' not in shared:
        x = m.x if identity else m.x @ r.T
        shared['inputs'] = x,norm(x,m.eps)
    x,a = shared['inputs']
    def apply(z, rotation):
        if identity:
            return z
        return (z.reshape(-1,m.d) @ rotation).reshape(z.shape)
    q,k,v = (project(a,i,i!='v') for i in ('q','k','v'))
    h = attention(m,q,k,v).reshape(nr,n,-1)
    att = project(h,'o')
    def post(z,key):
        b = norm(z,m.eps)
        if exact:
            return b*m.g[key]
        # This diagnostic costs online FLOPs. Never grant it a free-gauge vote.
        return apply(apply(b,r)*m.g[key],r.T)
    if m.gem:
        residual = x+post(att,'pa')
        a = norm(residual,m.eps)
    if not m.gem and 'mlp' in shared:
        decoded,sse['up'],sse['down'] = shared['mlp']
    else:
        u = project(a,'up')
        t = u*gelu(project(a,'gate')) if m.gem else np.maximum(u,0)**2
        if online:
            t = (t.reshape(-1,64) @ (la.hadamard(64)/8)).reshape(t.shape)
        down = project(t,'down')
        decoded = apply(down,r)
        if not m.gem:
            shared['mlp'] = decoded,sse['up'],sse['down']
    pred = dict(att=apply(att,r),down=decoded)
    if m.gem:
        residual += post(down,'pm')
        z = project(gelu(project(residual,'aux_in'))*m.aux,'aux_out')
        pred['block'] = apply((residual+post(z,'px'))*m.scalar,r)
    else:
        pred['L1'] = pred['down']+m.x
        pred['L5'] = pred['att']+m.x
        pred['block'] = np.concatenate((pred['L5'],pred['L1']),axis=-1)
    refs = m.ref.copy()
    if not m.gem:
        refs.update(L1=m.x+refs['down'],L5=m.x+refs['att'])
    err = {i:errors(m,y,refs[i]) for i,y in pred.items()}
    mse = sum(sse[i] for i in w) / m.count
    core = [i for i in w if not i.startswith('aux')]
    core_mse = sum(sse[i] for i in core) / sum(w[i].size for i in core)
    stats = {}
    for j,key in enumerate(STAGES):
        stats[key] = dict(mse=float(mse[j]),core_mse=float(core_mse[j]),
                          **{i:y[j].tolist() for i,y in err.items()})
    return dict(metrics=stats,projection_mse={i:(sse[i]/w[i].size).tolist() for i in w}),shared


def fp64_control(m,r,v):
    """Replay a nontrivial exact gauge in double, including all post gains."""
    w = {i:(r @ x.astype(float) if i in OUT else x.astype(float) @ r.T)
         for i,x in m.w.items()}
    w = unpack_vo(m,w,v @ pack_vo(m,w))
    x = m.x
    m.x = x @ r.T
    y = reference(m,w)
    m.x = x
    out = {}
    for name,z in y.items():
        z = (z.reshape(-1,m.d) @ r).reshape(z.shape)
        out[name] = float(errors(m,z,m.ref[name]).max())
    require(max(out.values()) < 1e-11, 'FP64 exact control')
    return out


def run_model(name):
    start = now()
    m = Layers(name)
    times = TIMES[name] = {'fold_s': m.fold, 'cases': {}}
    rows = {str(s): {} for s in SEEDS}
    fits, controls = {}, {}
    eye = m.eye = np.eye(m.d)
    m.probes(SEEDS)
    m.ref = reference(m,m.raw,True)
    full_ref = m.ref
    base = m.w
    phi0 = quartic(base)

    def trial(key, w, r, exact, seconds, trace=(), err=None, head=None,
              online=False, reuse=None, check64=False):
        if err is None:
            err = gram(r)
        v_err = 0.
        v_trace = []
        if head is not None:
            w,v,v_trace,cost = head_fit(m,w,*head)
            seconds += cost
            v_err = gram(v)
            if check64:
                controls['fp64_' + key] = fp64_control(m,r,v)
        uid = key if len(m.seeds)>1 else f'{key}.{m.seeds[0]}'
        data,cache = evaluate(m,w,r,exact,online=online,cache=reuse)
        times['cases'][uid] = seconds + m.fold
        fits[uid] = dict(exact_offline=exact and not online, intermediate_online=online,
                         r_defect=err, v_defect=v_err, r_phi=list(trace), vo_phi=v_trace,
                         projection_mse=data['projection_mse'])
        for j,s in enumerate(m.seeds):
            rows[str(s)][key] = dict(fit=uid,**{
                stage: {metric:(val[j] if isinstance(val,list) else val) for metric,val in stat.items()}
                for stage,stat in data['metrics'].items()})
        return cache

    def trajectory(prefix,w,r,exact,seconds,had=False,restricted=False,stop=5):
        trace = []
        for k in range(1,stop+1):
            t = now()
            if restricted:
                w,r,step = exact_gemma_step(m,w,r)
            else:
                w,r,step = residual_step(w,r)
            seconds += now()-t
            trace.append(step)
            if k not in CHECK:
                continue
            err = gram(r)
            key = f'{prefix}{k}'
            cache = trial(key,w,r,exact,seconds,trace,err)
            trial(key+'V',w,r,exact,seconds,trace,err,(k,had),reuse=cache,
                  check64=(k==1 and exact and prefix in ('QC','restricted')))
            if k==1 and prefix=='QC' and m.gem:
                # Retain the original gains, with no conjugation, to expose the mismatch.
                test,_ = evaluate(m,w,r,True,cache=cache)
                controls['naive_R_no_correction'] = test['metrics']['float']['block']
            del cache
            if k==stop:
                return

    cache = trial('I',base,eye,True,0.,err=0.)
    trial('headH',base,eye,True,0.,err=0.,head=(0,True),reuse=cache)
    t = now()
    pair = qk_pairs(m,base)
    trial('QKpair',pair,eye,True,now()-t,err=0.,
          reuse=None if m.gem else {'mlp':cache['mlp']})
    del pair,cache
    t = now()
    online = intermediate(m,base)
    trial('online64',online,eye,True,now()-t,err=0.,online=True)
    del online
    t = now()
    block = np.kron(np.eye(m.d//64),la.hadamard(64)/8)
    h64 = la.hadamard(64).astype('f')/8
    w = {i: (h64 @ x.reshape(-1,64,x.shape[1])).reshape(x.shape) if i in OUT else
         (x.reshape(-1,64) @ h64).reshape(x.shape) for i,x in base.items()}
    trial('Block64',w,block,not m.gem,now()-t)
    del w,block
    if m.gem:
        # Even at R=I, absorbing a post gain before RMS changes the denominator.
        wrong = base.copy()
        post = {'o':'pa','down':'pm','aux_out':'px'}
        for i,g in post.items():
            wrong[i] = base[i]*m.g[g][:,None]
        saved = m.g
        m.g = {k: np.ones_like(x) if k in post.values() else x for k,x in saved.items()}
        controls['naive_post_fold'] = errors(m,reference(m,wrong)['block'],m.ref['block'])[0].tolist()
        m.g = saved
        del wrong
        trajectory('restricted',base,eye,True,0.,restricted=True)
    trajectory('QC',base,eye,not m.gem,0.)
    times['fixed_real_s'] = now()-start
    t0 = now()
    rng = np.random.default_rng([m.d,2000])
    scrambled = {i:column_null(x,rng) for i,x in base.items()}
    m.ref = reference(m,scrambled)
    trial('nullI',scrambled,eye,True,0.,err=0.)
    trajectory('nullQC',scrambled,eye,not m.gem,0.,stop=1)
    del scrambled
    times['null_s'] = now()-t0
    for j,s in enumerate(SEEDS):
        t0 = now()
        m.probes((s,))
        m.ref = {i:x[2*j*L:2*(j+1)*L] for i,x in full_ref.items()}
        t = now()
        kh,w = orth3(m.d,s,base)
        cost = now()-t
        err = gram(kh)
        cache = trial('KH',w,kh,not m.gem,cost,err=err)
        trial('KHH',w,kh,not m.gem,cost,err=err,head=(0,True),reuse=cache)
        del cache
        trajectory('KHQC',w,kh,not m.gem,cost,had=True)
        del kh,w
        times[f'kh_{s}_s'] = now()-t0
    times['total_s'] = now()-start
    return dict(inputs=m.meta, controls=controls, phi_identity=phi0, fits=fits, seeds=rows)


def read_metric(model, key, stage, metric):
    return np.array([model['seeds'][str(s)][key][stage][metric] for s in SEEDS])


def score(model):
    read = lambda k,b,i: read_metric(model,k,b,i)
    keys = tuple(model['seeds']['101'])
    means, gates, valid = {}, {}, {}
    for key in keys:
        fits = [model['fits'][model['seeds'][str(s)][key]['fit']] for s in SEEDS]
        means[key] = {}
        valid[key] = dict(offline=all(t['exact_offline'] for t in fits),
                          gram=max(max(t['r_defect'], t['v_defect']) for t in fits))
        for i in ('block','att'):
            for stage in ('float','bf16'):
                valid[key][stage+'_'+i] = float(read(key,stage,i).max())
        for j,b in enumerate(BITS):
            direct = 'direct'+b[-1]
            row = {}
            for i in ('mse','block','att','down'):
                v = read(key,b,i)
                row[i] = v.mean(axis=0).tolist()
                row[i+'_store_ratio'] = (v/read(key,direct,i)).mean(axis=0).tolist()
            means[key][b] = row
        if not key.startswith(('QC','KHQC','restricted')):
            continue
        by_bit = {}
        for b in BITS:
            ratios = {}
            for ref in ('I','Block64','KH'):
                ratios[ref] = {}
                for i in ('mse','block'):
                    a = read(key,b,i)/read(ref,b,i)
                    ratios[ref][i] = dict(paired=a.tolist(),mean=a.mean(axis=0).tolist())
            vs_i = (ratios['I']['mse']['mean'] <= .75 and
                    max(ratios['I']['block']['mean']) <= .85)
            def vote(metric,targets,limit):
                paired = [ratios[ref][metric]['paired'] for ref in targets]
                return np.all(np.array(paired).reshape(len(targets),5,-1) <= limit,
                              axis=(0,2)).tolist()
            A = dict(vs_identity=vs_i, mse=vote('mse',['KH','Block64'],.95),
                     l2=vote('block',['KH','Block64'],.95),
                     any_mse_gain=vote('mse',['KH'],np.nextafter(1.,0.)),
                     any_l2_gain=vote('block',['KH'],np.nextafter(1.,0.)))
            B = None
            if key.endswith('V'):
                refs = [key[:-1],'KHH']
                if key.startswith('restricted'):
                    refs.append('headH')
                paired = np.stack([read(key,b,'att')/read(ref,b,'att') for ref in refs])
                B = dict(controls=refs,paired=paired.tolist(),mean=paired.mean(axis=1).tolist(),
                         joint=(paired<=.97).all(axis=(0,2)).tolist(),
                         any_gain=(paired<1).all(axis=(0,2)).tolist())
            by_bit[b] = dict(A=A,B=B,ratios=ratios)
        gates[key] = by_bit
    return dict(means=means,checks=valid,votes=gates)


def decide(scores):
    outcomes = {}
    for gate in ('A','B'):
        pairs = {}
        partial = False
        passed = False
        for key in scores['dory']['votes']:
            if gate == 'B' and not key.endswith('V'):
                continue
            for gkey in ([key,key.replace('QC','restricted')] if key.startswith('QC') else [key]):
                eligibility = True
                joint = np.ones((2,5),bool)
                counts = {}
                for name,candidate in (('gemma',gkey),('dory',key)):
                    model = scores[name]
                    checks = model['checks'][candidate]
                    feasible = checks['offline'] and checks['gram'] <= 1e-12
                    eligibility &= feasible
                    counts[name] = {}
                    for b in BITS:
                        v = model['votes'][candidate][b][gate]
                        if gate=='A':
                            eligibility &= v['vs_identity'] and checks['bf16_block'] <= 1e-3
                            joint &= np.array([v['mse'],v['l2']])
                            partial |= feasible and max(sum(v['any_mse_gain']),sum(v['any_l2_gain']))>=4
                            counts[name][b] = dict(identity=v['vs_identity'],mse=sum(v['mse']),
                                                   l2=sum(v['l2']))
                        else:
                            eligibility &= checks['float_att'] < 1e-4
                            joint &= np.array(v['joint'])
                            partial |= feasible and sum(v['any_gain'])>=4
                            counts[name][b] = sum(v['joint'])
                wins = joint.sum(axis=1).tolist()
                ok = eligibility and max(wins)>=4
                passed |= ok
                pairs[gkey+'/'+key] = dict(counts=counts, eligible=bool(eligibility),
                                          joint=wins if gate=='A' else wins[0],passed=bool(ok))
        outcomes[gate] = dict(verdict='PASS' if passed else 'PARTIAL' if partial else 'FALSIFIED',
                              candidates=pairs)
    return outcomes


def main():
    global kernel, blas
    kernel = helpers()
    blas = panel_init()
    check_kernels()
    models = {name:run_model(name) for name in SNAPS}
    scores = {name:score(data) for name,data in models.items()}
    gates = decide(scores)
    plan = dict(protocol_sha256=digest((ROOT/'PROTOCOL.md').read_bytes()),
                seeds=SEEDS,law_order=LAWS,tokens_per_law=L,projection_mse_order=STAGES,
                quantizer='RTN FP16 max/cap scale (zero group 1, minimum 2^-24), caps 3 and 7, contiguous 64',
                traces='[Phi before, Phi after, halvings] per step. vo_phi omits terms constant in V.',
                controls='float is FP32 working weights versus original FP64 reference. bf16 is unquantized store. '
                         'direct3/4 quantize FP32. w3/4 quantize after storage. B before post-norm/add.',
                gates='A joint order [MSE, L2], B both laws, no cherry-picking across bits or seeds. '
                      'Eligibility includes exact offline absorption. Joint counts before eligibility.',
                null='One independent permutation per folded projection without replacement, fixed across '
                     'five probe seeds. Refit QC-1 and QC-1V vs nullI, no gate votes.',
                precision='FP32 matrix products for fitting and probes, double orthogonals, solves, attention, '
                          'activations and norms. FP64 nontrivial gauge replay per model. No activation quantization.')
    sha = save('results_ml5.json',dict(protocol=plan,models=models,scores=scores,gates=gates))
    save('timings_ml5.json',TIMES)
    print('KG-ML5A',gates['A']['verdict'],'KG-ML5B',gates['B']['verdict'])
    print('results_ml5.json',sha)


if __name__ == '__main__':
    main()
