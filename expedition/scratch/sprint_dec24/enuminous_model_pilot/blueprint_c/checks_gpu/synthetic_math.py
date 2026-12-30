"""Exercise the frozen math code on CPU fixtures only, without loading any model."""
from pathlib import Path
from types import SimpleNamespace
import json, os, sys
import numpy as np
import torch
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import pilot_c_stage1 as p
import stage1_runtime as runtime
p.require(os.environ['CUDA_VISIBLE_DEVICES']=='','requires hidden GPU')
runtime.set_runtime('cpu')
rng=np.random.Generator(np.random.PCG64(421))
x=torch.from_numpy(rng.integers(-8,9,(20,128)).astype(np.float32)/8)
w=torch.from_numpy(rng.integers(-8,9,(17,128)).astype(np.float32)/8)
layers=[SimpleNamespace(weight=w,in_features=128) for _ in runtime.LAYERS]
projections=runtime.Projections(SimpleNamespace(get_submodule=dict(zip(runtime.LAYERS,layers)).__getitem__))
angles=[-2,-1,1,2]*4
receipt=runtime.math_gate(projections,angles,x)
p.require(receipt['orthogonality_inf']<1e-6 and receipt['fp32_normalized_error']<=1e-5 and receipt['dense_inverse_fold_normalized_error']<=1e-5 and receipt['swiglu_noncommutation_max_abs']>0,'fixture math')
diff=[]
for d,theta in zip(projections.signs,projections.split(angles)):
    state,_=p.quantize(p.rotate(w,d,theta))
    cpu=p.decode(*state)
    ref=p.numpy_decode(*(t.numpy() for t in state))
    perm=p.numpy_decode(*p.numpy_relabel(*(t.numpy() for t in state)))
    p.require(cpu.numpy().tobytes()==ref.tobytes()==perm.tobytes(),'synthetic relabel')
    diff.append(float(np.max(np.abs(cpu.numpy()-perm))))
print(json.dumps(dict(scope='synthetic CPU only, four sign draws, repeated 17x128 fixture',angles=angles,math=receipt,fiber=p.fiber_checks(),torch_vs_numpy_permuted_max_abs=max(diff)),indent=2))
