"""Full local layers, no downloads, no torch. See PROTOCOL.md and verify_r4.py."""
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if os.getenv('CUDA_VISIBLE_DEVICES') != '' or os.getenv('HF_HUB_OFFLINE') != '1':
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
LAYERS = (0,1,2,3,4,5,14)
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
                        '-shared', str(ROOT/'kernels_ml6.cpp'), '-o', str(path)], check=True,
                       env={**os.environ, 'TMPDIR': tmp})
        lib = ct.CDLL(str(path))
    p, n = ct.c_void_p, ct.c_int
    for f,args in [(lib.moments,[p,p,ct.c_long,p]),(lib.rough,[p]*3+[n]*3),
                   (lib.project,[p]*5+[n]*3+[p]),(lib.recurrence,[p]*6+[n]),
                   (lib.store64,[p,ct.c_long]),(lib.skew,[p,p,n]),(lib.scramble,[p]*3+[n]*2)]:
        f.argtypes, f.restype = args, None
    lib.qc.argtypes = [p]*4+[n,n]+[p]*4
    lib.apply_blocks.argtypes = [p]*3+[n]*3+[p]*2
    lib.right_kh.argtypes = [p]*3+[n]
    lib.taps.argtypes,lib.taps.restype = [p]*3+[n,n],None
    lib.unpack.argtypes = [p]*3+[n,ct.c_double]
    lib.bench.argtypes,lib.bench.restype = [p]*7+[n,n],ct.c_double
    for f in (lib.qc,lib.apply_blocks,lib.right_kh,lib.unpack):
        f.restype = None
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


def skew_direction(a):
    # Estimate the spectral radius using a fixed probe. Backtrack against Phi itself.
    if a.ndim==2:
        require(a.dtype==np.float32 and a.flags.f_contiguous and len(a)%32==0,'skew layout')
        s = np.empty(a.shape,'f')
        kernel.skew(a.ctypes.data,s.ctypes.data,len(a))
    else:
        s = a - a.swapaxes(-2,-1)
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


class Checkpoint:
    def __init__(self, name):
        repo,rev = SNAPS[name]
        self.path = Path.home()/'.cache/huggingface/hub'/('models--'+repo)/'snapshots'/rev
        cfg = (self.path/'config.json').read_bytes()
        index = self.path/'model.safetensors.index.json'
        idx = index.read_bytes() if index.exists() else b''
        self.config = json.loads(cfg)
        self.entries = {}
        self.meta = dict(repo=repo, revision=rev, config_sha256=digest(cfg),
                         index_sha256=digest(idx) if idx else None,config=self.config,shards={},reads={})
        mapping = json.loads(idx)['weight_map'] if idx else {'__single__':'model.safetensors'}
        for file in sorted(set(mapping.values())):
            path = self.path/file
            with path.open('rb') as f:
                start = struct.unpack('<Q',f.read(8))[0]
                header = f.read(start)
            self.meta['shards'][file] = dict(header_sha256=digest(header),blob=path.resolve().name)
            for key,e in json.loads(header).items():
                if key=='__metadata__':
                    continue
                require((not idx or mapping[key]==file) and key not in self.entries,key)
                lo,hi = e['data_offsets']
                self.entries[key] = dict(file=file,offset=start+8+lo,bytes=hi-lo,
                                         shape=e['shape'],dtype=e['dtype'])
        require(not idx or mapping.keys()==self.entries.keys(),'shard index')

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
                self.meta['reads'][key+'['+','.join(map(str,rows))+']'] = digest(data)
        a = np.frombuffer(data,dt).reshape(shape)
        if dt=='<u2':
            a = a.astype('u4')
            a <<= 16
            return a.view('f')
        return a


SNAPS['gemma'] = ('google--gemma-4-E2B-it','4adf15748de9e1a0097b6274cee9c15836c41c37')
CACHE = ROOT/'.fits'


def haar(rng, shape):
    q,r = np.linalg.qr(rng.standard_normal(shape))
    return q*np.sign(r.diagonal(axis1=-2,axis2=-1))[...,None,:]


def odd(seed,d):
    k = 9 if d==2304 else 3
    return haar(np.random.default_rng([seed,d,1701]), (k,k))


def rough(w,o):
    d,n = w.shape
    require(d in (D,1536,2304) and w.dtype in (np.float32,np.float64) and
            n%(64//w.itemsize)==0 and w.flags.c_contiguous and
            o.shape==((9,9) if d==2304 else (3,3)),'KH layout')
    out = np.empty_like(w)
    m = np.ascontiguousarray(o,w.dtype)
    kernel.rough(w.ctypes.data,out.ctypes.data,m.ctypes.data,d,n,w.itemsize)
    return out


def dense_fit(w):
    # Optimize each full output independently, accumulating the exact Cayley factors.
    d = len(w)
    r = None
    trace = []
    for _ in range(5):
        g = BUFF[:w.size].reshape(w.shape)
        phi = moments(w,g)
        s = skew_direction(la.blas.sgemm(1.,g.T,w.T,trans_a=True))
        for back in range(12):
            u = cayley(s*(.5**back))
            z = u.astype('f') @ w
            loss = moments(z)
            if loss < phi:
                trace.append([phi,loss,back])
                w,r = z,u if r is None else u@r
                break
        else:
            raise RuntimeError('dense descent')
    return np.ascontiguousarray(r),trace


def prefit():
    cp = Checkpoint('dory')
    CACHE.mkdir(exist_ok=True)
    for seed in SEEDS:
        for i in LAYERS:
            tag = f'{seed}-{i}'
            path = CACHE/(tag+'.npy')
            meta = CACHE/(tag+'.json')
            if meta.exists() and path.exists():
                continue
            start = now()
            name = next(k for k in PROJ[cp.config['layer_types'][i]] if k in OUT)
            key = f'model.layers.{i}.mixer.{name}_proj.weight'
            x = rough(cp.read(key),odd(seed,D))
            r,trace = dense_fit(x)
            np.save(path,r)
            report = dict(seed=seed,key=key,source=cp.meta['reads'][key],
                          odd=odd(seed,D).tolist(),trace=trace,gram=gram(r),sha256=digest(r))
            meta.write_text(json.dumps(report,sort_keys=True,allow_nan=False))
            print(tag,round(now()-start,3),report['gram'],flush=True)


if __name__=='__main__':
    kernel,blas = helpers()
    selftest()
    prefit()
