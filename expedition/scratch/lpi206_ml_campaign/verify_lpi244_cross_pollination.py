#!/usr/bin/env python3
"""Public-safe LPI-244 probes. Floating experiments are not proofs."""
import itertools
import json
import math
from fractions import Fraction as F
import numpy as np


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def e8_roots():
    roots = []
    for i, j in itertools.combinations(range(8), 2):
        for a, b in itertools.product((-2, 2), repeat=2):
            x = [0]*8
            x[i], x[j] = a, b
            roots.append(x)
    for signs in itertools.product((-1, 1), repeat=8):
        if signs.count(-1) % 2 == 0:
            roots.append(signs)
    return np.array(roots, dtype=np.int64)


def byte_coords(b):
    a, c = b >> 4, b & 15
    xc = ((c << 1) & 15) ^ (3 if c & 8 else 0)
    return (a, 16+c, 32+(a ^ c), 48+(a ^ xc))


def run():
    primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]
    freq = {'geometric': 10000.0**(-np.arange(32)/32),
            'prime_log': np.log(np.array(primes, dtype=float)),
            'golden': np.mod(np.arange(1,33)*(math.sqrt(5)-1)/2,1)*2*math.pi}
    rng = np.random.default_rng(244)
    x = rng.normal(size=(64,32))
    x /= np.sqrt(1 + (x*x).sum(axis=1))[:,None]
    records = []
    for L in (64,256,1024,4096):
        pos = np.arange(L, dtype=float)
        lags = np.arange(1,L, dtype=float)[:,None]
        for name, fs in freq.items():
            phases = pos[:,None]*fs
            z = np.exp(1j*phases)
            gram = (z.conj().T @ z)/L
            coh = float(np.max(np.abs(gram-np.eye(32))))
            wrap = np.remainder(lags*fs+math.pi,2*math.pi)-math.pi
            single = float(np.min(np.abs(wrap)))
            joint = float(np.min(np.sqrt(np.mean(4*np.sin(wrap/2)**2,axis=1))))
            # Actual head is 16 pairs; 64 synthetic sites span the requested L.
            positions = np.floor(np.linspace(0,L-1,64))[:,None]
            head_fs = 10000.0**(-np.arange(16)/16) if name == "geometric" else fs[:16]
            ph = positions*head_fs
            c,s = np.cos(ph),np.sin(ph)
            u = np.empty_like(x)
            u[:,0::2] = x[:,0::2]*c-x[:,1::2]*s
            u[:,1::2] = x[:,0::2]*s+x[:,1::2]*c
            S = u.T @ u / 64
            cond = [float(np.linalg.cond(np.eye(32)+v*S)) for v in (8,32)]
            records.append(dict(L=L, frequency=name, gram_coherence=coh, single_phase_floor=single, joint_chord_floor=joint, pressure_cond=cond))
    roots = e8_roots()
    require(len(roots)==240 and np.all((roots*roots).sum(axis=1)==8), 'E8 construction')
    dots = roots @ roots.T
    require(int(np.max(dots-np.eye(240,dtype=int)*100))==4, 'E8 minimum')
    codes = [byte_coords(b) for b in range(256)]
    overlaps = [len(set(a)&set(b)) for i,a in enumerate(codes) for b in codes[i+1:]]
    require(max(overlaps)==1, 'byte separation')
    # E8 product fixes each block norm to 1/sqrt(8), as specified.
    # Compare one deterministic normalized isotropic sample; W4 packs scales in fp16.
    samples = rng.normal(size=(256,64)); samples /= np.linalg.norm(samples,axis=1)[:,None]
    unitroots = roots/math.sqrt(8)
    block = samples.reshape(-1,8)
    choice = np.argmax(block @ unitroots.T, axis=1)
    recon = (unitroots[choice]/math.sqrt(8)).reshape(-1,64)
    e8mse = float(np.mean((samples-recon)**2))
    blocks = samples.reshape(-1,32)
    scales = (np.max(np.abs(blocks),axis=1)/7).astype(np.float16).astype(float)
    w4 = (np.clip(np.rint(blocks/scales[:,None]),-7,7)*scales[:,None]).reshape(-1,64)
    w4mse = float(np.mean((samples-w4)**2))
    def merge(a,b):
        s = a+b
        return s/np.linalg.norm(s)
    u=np.array([1.,0.]); v=np.array([0.,1.]); w=np.array([-1.,0.])
    left=merge(merge(u,v),w); right=merge(u,merge(v,w))
    # Signed residual operations on a normalized state; anti-aligned update.
    q=np.array([-0.8,0.6]); z=np.array([0.,1.])
    a=merge(merge(u,q),z); b=merge(merge(u,z),q)
    euclid_difference = float(np.linalg.norm((u+q+z)-(u+z+q)))
    require(euclid_difference < 1e-14, "Euclidean order control")
    require(F(2,3)/F(5,7) == (F(3)*F(2,3))/(F(3)*F(5,7)), "positive gauge")
    def recurrence(rho,K):
        e=F(0)
        for _ in range(K): e=rho*e+F(1,50)
        return e
    stable=recurrence(F(1,2),6); linear=recurrence(F(1),6); expanding=recurrence(F(3,2),6)
    require(stable==F(63,1600) and linear==F(3,25) and expanding==F(133,320), 'recurrence')
    out={'rope': records, 'codec': {'E8_roots':240,'E8_block_chord_squared':'1','E8_product_chord_squared':'1/8','byte_chord_squared':'3/2','byte_codewords':256,'E8_product_bits_per_dim':8*math.log2(240)/64,'E8_fixed_index_bits_per_dim':1.0,'W4_bits_per_weight_including_scale':4.5,'E8_sample_mse':e8mse,'W4_sample_mse':w4mse,'sample_count':256},'merge_proxy':{'associator_norm':float(np.linalg.norm(left-right)),'negative_cosine':float(u@q),'euclidean_order_difference':euclid_difference,'update_order_difference':float(np.linalg.norm(a-b))},'slack':{'delta':'1/100','K':6,'rho_half':str(stable),'rho_one':str(linear),'rho_three_halves':str(expanding),'rho_half_limit':'1/25'}}
    print(json.dumps(out, sort_keys=True, indent=2, allow_nan=False))

if __name__=='__main__':
    run()
