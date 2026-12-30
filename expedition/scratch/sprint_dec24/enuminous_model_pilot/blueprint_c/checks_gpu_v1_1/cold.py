"""Independent CPU codebook and rotation-metadata check, including a direct NumPy lookup."""
from pathlib import Path
import sys, os, json, hashlib
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import numpy as np
import torch
from safetensors import safe_open
from safetensors.torch import load_file
import pilot_c_stage1_v1_1 as p
import stage1_runtime_v1_1 as rt
import zoo_replay_c_v1_1 as zoo

def direct(q, scale, table):
    codes = np.empty((len(q), q.shape[1]*2),dtype=np.uint8)
    codes[:,::2] = q % 16
    codes[:,1::2] = q // 16
    return np.multiply(table[codes].reshape(-1,64), scale.reshape(-1,1),
                       dtype=np.float32).astype(np.float16).reshape(codes.shape)

@torch.inference_mode()
def check():
    p.require(os.environ['CUDA_VISIBLE_DEVICES']=='','requires CPU')
    rt.set_runtime('cpu')
    f,ang = rt.read_run()
    zoo.verify_search(f)
    ang[rt.FIXED]=f['fixed_angles']
    p.require(ang[rt.FIXED]==[0]*16,'fixed angles drift')
    base=p.model_pins(full=True)
    signs=p.signs_for([7680]*4)
    result={}
    with safe_open(str(base/'model.safetensors'), framework='pt',device='cpu') as src:
        for arm,vec in ang.items():
            path=p.ROOT/(arm+'.safetensors')
            saved=load_file(str(path),device='cpu')
            reopened=load_file(str(path),device='cpu')
            p.require(len(saved)==12 and all(p.bitwise(saved[k],reopened[k]) for k in saved),'reload drift')
            details=[]
            for j,key in enumerate(rt.LAYERS):
                q,s,lut = (reopened[key+suffix] for suffix in ('.packed','.scales_f16','.lut_f16'))
                p.require(q.shape==(2048,3840) and s.shape==(2048,120) and
                          p.bitwise(lut,torch.tensor(p.CFG['reference_lut4']['levels'],dtype=torch.float16)),
                          'invalid layout')
                decoded=p.decode(q,s,lut)
                p.require(torch.isfinite(decoded).all() and (s>=0).all(),'invalid weight')
                relabeled=p.decode(*p.relabel(q,s,lut))
                p.require(p.bitwise(decoded,relabeled),'torch permutation')
                for lo in range(0,2048,128):
                    sl=slice(lo,lo+128)
                    data=(q[sl].numpy(),s[sl].numpy(),lut.numpy())
                    for arr in (direct(*data),direct(*p.numpy_relabel(*data))):
                        p.require(p.bitwise(decoded[sl],torch.from_numpy(arr)),'independent decode')
                angles=None if vec is None else vec[j*4:j*4+4]
                w=src.get_tensor(key+'.weight').float()
                if angles is not None:
                    w=p.rotate(w,signs[j],angles)
                err=(decoded.float()-w).square().sum(dtype=torch.float64)
                norm=w.square().sum(dtype=torch.float64)
                details.append(dict(layer=20+j,angles=angles,relative_l2=float((err/norm).sqrt()),
                                    max_abs_diff=float((decoded-relabeled).abs().max()),
                                    decoded_sha256=hashlib.sha256(decoded.numpy().data).hexdigest()))
            result[arm]=dict(sha256=p.sha(path),layers=details)
    return dict(device='cpu',freeze_sha256=p.sha(p.ROOT/'freeze.json'),models=result,
                raw_reload_bitwise=True,torch_numpy_bitwise=True,s16_bitwise=True,
                max_abs_diff=max(v['max_abs_diff'] for m in result.values() for v in m['layers']))
print(p.canonical(check()))
