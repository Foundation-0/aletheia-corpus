import ctypes as ct
from pathlib import Path
import runpy, subprocess, json
from array import array

d=Path(__file__).resolve().parent
v=runpy.run_path("verify.py")
src=Path('scan.cuh').read_text().replace('#pragma once','')
edit=[
 ('clean', '', ''),
 ('reversed_composition','compose(v, prev)','compose(prev, v)'),
 ('omitted_tile_carry','if (blockIdx.x && pos < length)', 'if (false)'),
 ('wrong_identity', 'identity = 0 |', 'identity = 1 |'),
 ('omitted_warp_carry','return w ? compose(v, ends[w - 1]) : v;', 'return v;'),
 ('skipped_local_composition', 'x[i] = compose(x[i], x[i - 1]);', 'x[i] = x[i];'),
]
body=''
dispatch=''
for i,(key,s,t) in enumerate(edit):
 if s and src.count(s)!=1: raise RuntimeError(s)
 body+=src.replace(s,t).replace('namespace s5',f'namespace test{i}')+'\n'
 dispatch+=f'case {i}: err=test{i}::scan(x,y,tmp,32,L); break;\n'
body+="""
extern "C" int probe(int i, int L, uint16_t *input, uint16_t *out) {
    uint16_t *x,*y,*tmp;
    auto bytes=32*L*sizeof(uint16_t);
    if (cudaMalloc(&x,bytes)||cudaMalloc(&y,bytes)||cudaMalloc(&tmp,bytes))return -1;
    if (cudaMemcpy(x,input,bytes,cudaMemcpyHostToDevice)) return -2;
    cudaError_t err=cudaSuccess;
    switch (i) {
"""+dispatch+"""
    }
    if (err || cudaMemcpy(out,y,bytes,cudaMemcpyDeviceToHost)) return -3;
    cudaFree(tmp);cudaFree(y);cudaFree(x);return 0;
}
"""
(d/'probe.cu').write_text(body)
subprocess.run(['nvcc','-O3','-arch=sm_86','-std=c++17','-Xcompiler=-fPIC','-shared',str(d/'probe.cu'),'-o',str(d/'probe.so')],check=True)
fn=ct.CDLL(str(d/'probe.so')).probe
fn.argtypes=[ct.c_int, ct.c_int, ct.c_void_p, ct.c_void_p]
result={}
for i,(key,_,_) in enumerate(edit):
 wrong=0
 for L in (1024,2048,4096,65535):
  x,ref=v['fixture'](17,L,'packed',None)
  out=array('H',[0])*len(x)
  rc=fn(i,L,x.buffer_info()[0],out.buffer_info()[0])
  if rc: raise RuntimeError(rc)
  wrong+=sum(a!=b for a,b in zip(ref,out))
 if bool(wrong)!=bool(i): raise RuntimeError((key,wrong))
 result[key]=wrong
 print(key,wrong,flush=True)
(d/'mutations.json').write_text(json.dumps(result,indent=2)+'\n')
