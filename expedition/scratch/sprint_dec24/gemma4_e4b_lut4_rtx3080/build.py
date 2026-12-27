from quantize import *
import shutil
from safetensors.torch import save_file
from gemma4_lut4 import diagonal

def save_arm(arm,out,seeds,pins):
    directory=TMP/arm
    directory.mkdir(exist_ok=True)
    config=read(DEST/'config.json')
    recipe=dict(group_size=64,codebook='normal-lloyd-max-f16',scale_refits=2,
        transform='identity' if arm=='raw' else 'D64 then H64',diagonal_seeds=seeds,
        w8=sorted(pins),embedding='symmetric row W8',base_revision=BASE.name)
    config['lut4_config']=recipe
    save(directory/'config.json',config)
    dest=directory/'model.safetensors'
    payload=sum(v.nbytes for v in out.values())
    print(arm,'saving',payload)
    save_file(out,str(dest),metadata={'format':'pt'})
    check(dest.stat().st_size-payload<1024*1024,'header')
    info=dict(arm=arm,recipe=recipe,payload_bytes=payload,file_bytes=dest.stat().st_size,
              sha256=sha(dest),config_sha256=sha(directory/'config.json'),tensors=len(out))
    print(arm,info['file_bytes'],info['sha256'])
    save(f'build-{arm}.json',info)
def source(name):
    return load(name.replace('model.','model.language_model.',1)+'.weight').cuda().float()
def run(s,arm):
    check(arm in ['A','B','raw'],'arm')
    names=read('validation.json')['active']
    lut=levels(arm)
    h=had()
    ih=safe_open(DEST/'model.safetensors',framework='pt')
    out={'lut4.levels':lut.cpu()}
    meta=rt.architecture(DEST)
    keys={k for k in meta.state_dict() if k!='lm_head.weight'}
    for key in sorted(keys):
        if key.endswith('.weight') and key[:-7] in names: continue
        if key in (rt.EMBED+'.weight',rt.PLE+'.weight'):
            for suffix in ('.qweight_i8','.scales_f16'):
                name=key[:-7]+suffix
                out[name]=ih.get_tensor(name)
        else:
            t=load(key.replace('model.','model.language_model.',1))
            check(t.ndim<2 and torch.equal(t,ih.get_tensor(key)),key)
            out[key]=t
    pins=set()
    if arm=='B':
        pins=set(read('sensitivity.json')['protected'])
        orig=safe_open(TMP/'A/model.safetensors',framework='pt')
    seeds,records={},{}
    for i,path in enumerate(names):
        if arm=='B' and path not in pins:
            seeds[path]=20261227+i
            for suffix in ('.qindices_u4','.scales_f16'):
                out[path+suffix]=orig.get_tensor(path+suffix)
            continue
        w=source(path)
        n,k=w.shape
        check(n%8==0 and k%256==0,path)
        d=None
        if arm=='B':
            q,sc=protect(w)
            out[path+'.qweight_i8']=q.cpu()
        else:
            if arm!='raw':
                seeds[path]=20261227+i
                d=diagonal(k,seeds[path],'cuda')
            z=rotate(w*d,h) if d is not None else w
            q,sc=pack(z,lut,2)
            out[path+'.qindices_u4']=q.cpu()
            test=validate_pack(z,q,sc,lut,2)
            del z
        out[path+'.scales_f16']=sc.cpu()
        dense=expand(q,sc,d,lut,torch.float32)
        x=get_tensor(TMP/'cal'/path).reshape(-1,k).float()
        def power(v): return v.square().sum(dtype=torch.float64).item()
        error=dense-w
        metrics=dict(shape=[n,k],relative_squared_error=power(error)/power(w),
            relative_activation_error=power(F.linear(x,error))/power(F.linear(x,w)),
            zero_scales=int((sc==0).sum()),max_scale=float(sc.max()))
        if arm!='B': metrics['sample_repack']=test
        records[path]=metrics
        del w,q,sc,x,dense,error
        if i%40==0: print(arm,i,path,metrics)
    save('distortion-'+arm+'.json',records)
    save_arm(arm,out,seeds,pins)
