#!/usr/bin/env python3
"""Exploratory, scalar simulated arithmetic; no kernel or model claims."""
import json, math, random, struct
from pathlib import Path
P=Path(__file__).resolve().parent
D=json.loads((P/'matmul-explicit-schemes/r10/orly_2026-2x10x12_m184.json').read_text())
def f32(x): return struct.unpack('f',struct.pack('f',x))[0]
def bf(x):
 x=f32(x); i=struct.unpack('I',struct.pack('f',x))[0]; i=(i+0x7fff+((i>>16)&1))&0xffff0000
 return struct.unpack('f',struct.pack('I',i))[0]
def quant(v,bits):
 q=(1<<(bits-1))-1; mx=max(map(abs,v),default=0); scale=mx/q if mx else 1.0
 return [max(-q,min(q,round(x/scale)))*scale for x in v]
def run(A,B,mode,gauge=False):
 m,n,p=D['n']; r=D['m']; fs=[]
 for name in ('u_sparse','v_sparse','w_sparse'):
  fs.append([[(i,float(c)) for i,c in zip(D[name][str(j)]['i'],D[name][str(j)]['c'])] for j in range(r)])
 u,v,w=fs
 if gauge:
  for j in range(r):
   a,b,c=[max(abs(k) for _,k in f[j]) for f in fs]; t=(a*b*c)**(1/3); aa=t/a; bb=t/b
   u[j]=[(i,k*aa) for i,k in u[j]];v[j]=[(i,k*bb) for i,k in v[j]];w[j]=[(i,k/(aa*bb)) for i,k in w[j]]
 bits={'int8':8,'int4':4}.get(mode); rnd=bf if mode=='bf16' else f32
 if bits: A=quant(A,bits);B=quant(B,bits)
 else: A=list(map(rnd,A));B=list(map(rnd,B))
 def form(arr,term):
  s=0.0
  for i,c in term: s=rnd(s+rnd(c*arr[i]))
  return s
 U=[form(A,t) for t in u]; V=[form(B,t) for t in v]
 if bits: U=quant(U,bits);V=quant(V,bits)
 pr=[rnd(a*b) for a,b in zip(U,V)]
 if bits: pr=quant(pr,bits)
 out=[0.]*(m*p)
 for j,t in enumerate(w):
  for z,c in t: out[z]=rnd(out[z]+rnd(c*pr[j]))
 # W uses column-major, convert to row-major.
 return [out[i+m*j] for i in range(m) for j in range(p)]
def school(A,B,mode):
 m,n,p=D['n']; bits={'int8':8,'int4':4}.get(mode); rnd=bf if mode=='bf16' else f32
 if bits: A=quant(A,bits);B=quant(B,bits)
 else: A=list(map(rnd,A)); B=list(map(rnd,B))
 prod=[rnd(A[i*n+k]*B[k*p+j]) for i in range(m) for j in range(p) for k in range(n)]
 if bits: prod=quant(prod,bits)
 return [sumrnd(prod[t*n:(t+1)*n],rnd) for t in range(m*p)]
def sumrnd(xs,rnd):
 s=0.
 for x in xs:s=rnd(s+x)
 return s
rng=random.Random(271828); rows=[]
for distribution in ('gaussian','heavy_tail'):
 for trial in range(8):
  def draw():
   if distribution=='gaussian': return rng.gauss(0,1)
   return rng.gauss(0,1)*min(20.,rng.random()**(-0.45))
  A=[draw() for _ in range(20)];B=[draw() for _ in range(120)]
  truth=[sum(A[i*10+k]*B[k*12+j] for k in range(10)) for i in range(2) for j in range(12)]
  denom=sum(x*x for x in truth)
  for mode in ('fp32','bf16','int8','int4'):
   for method in ('schoolbook','scheme','scheme_balanced'):
    out=school(A,B,mode) if method=='schoolbook' else run(A,B,mode,method=='scheme_balanced')
    rows.append({'distribution':distribution,'trial':trial,'mode':mode,'method':method,'relative_mse':sum((x-y)**2 for x,y in zip(out,truth))/denom})
summary=[]
for dis in ('gaussian','heavy_tail'):
 for mode in ('fp32','bf16','int8','int4'):
  for method in ('schoolbook','scheme','scheme_balanced'):
   values=[x['relative_mse'] for x in rows if (x['distribution'],x['mode'],x['method'])==(dis,mode,method)]
   summary.append({'distribution':dis,'mode':mode,'method':method,'mean_relative_mse':sum(values)/len(values)})
(P/'quantized_sample.json').write_text(json.dumps({'description':'Exploratory deterministic scalar simulation; dynamic per-array symmetric RTN and calibrated product scale; no measured kernel','summary':summary,'samples':rows},indent=2,sort_keys=True)+'\n')
print(json.dumps(summary,indent=2))
