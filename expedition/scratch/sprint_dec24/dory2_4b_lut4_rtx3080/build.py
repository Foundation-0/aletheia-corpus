from quantize import *
from safetensors.torch import save_file
import shutil
import numpy as np

def kurt(x):
    v=x-x.mean()
    return (v.pow(4).mean()/v.square().mean().square()).item()
def sqnr(w,recon):
    e=lambda v:v.square().sum(dtype=torch.float64)
    def db(x): return (10*torch.log10(e(w)/e(w-x))).item()
    return dict(db=db(recon),bf16_db=db(recon.bfloat16().float()))
def summary(values):
    return dict(mean=float(np.mean(values)),min=float(np.min(values)),p10=float(np.percentile(values,10)))
def report(rows):
    out={}
    for tag in ('all','input','recurrent','output','down','recurrent_down','recurrent_householder','recurrent_k','recurrent_v','recurrent_b'):
        sub=[r for r in rows.values() if tag in r['tags']]
        out[tag]=dict(count=len(sub),kurtosis={k:summary([r['kurtosis'][k] for r in sub]) for k in ('raw','h64','d64_h64')},
            sqnr={a:{scale:summary([r['sqnr'][a][scale] for r in sub]) for scale in ('db','bf16_db')} for a in ('ih4','lut','protected')})
    return out
def validate_pack(w,q,s,lut,steps):
    # Independent first and last row reconstruction of assignment and scale fit.
    ix=[0,len(w)-1]
    g=w[ix].reshape(-1,64)
    sf=g.square().mean(-1,keepdim=True).sqrt().half().float()
    mids=0.5*(lut.float()[1:]+lut.float()[:-1])
    for t in range(steps+1):
        ids=torch.bucketize(g/sf.clamp_min(1e-8),mids)
        if t==steps: break
        code=lut[ids].float()
        sf=((g*code).sum(1,keepdim=True)/code.square().sum(1,keepdim=True)).half().float()
    b=(ids[:,::2]|(ids[:,1::2]<<4)).byte().reshape_as(q[ix])
    return dict(bytes_different=(b!=q[ix]).sum().item(),scales_different=(sf.flatten()!=s[ix].flatten()).sum().item())
def run(s,arm):
    check(arm in ('lut','protected','metal','raw','rms'),'configuration')
    source=Source()
    ih=safe_open(base/'model.safetensors',framework='pt')
    folders=tmp/arm
    folders.mkdir(exist_ok=True)
    h,lut=had(),levels(arm)
    out={'lut4.levels':lut.cpu()}
    config=read(src/'config.json')
    pins=read('protection.json')['pins']
    recipe=dict(group_size=64,w8_down=pins if arm=='protected' else [],scale_iterations=0 if arm in ('raw','rms') else 3,
        codebook='S63' if arm in ('metal','raw') else 'normal-lloyd-max',transform='H64 except down' if arm=='raw' else 'D64 then H64',
        base_revision=rev)
    recipe['diagonal_seeds']={p:seed for _,p,seed in projections(source) if p not in recipe['w8_down']} if arm!='raw' else {}
    config['lut4_config']=recipe
    save(folders/'config.json',config)
    for filename in ['configuration_dory2.py','modeling_dory2.py']:
        shutil.copyfile(base/filename,folders/filename)
    for path in ('model.embed_tokens','lm_head'):
        for suffix in ('.qweight_i8','.scales_f16'): out[path+suffix]=ih.get_tensor(path+suffix)
    projs=list(projections(source))
    ignore={path+'.weight' for _,path,_ in projs}|{'model.embed_tokens.weight','lm_head.weight'}
    for name in set(source.keys)-ignore:
        w=source[name]
        check(w.dtype==torch.bfloat16 and torch.equal(w,ih.get_tensor(name)),name)
        out[name]=w
    check(len(out)==546,'retained inventory')
    rows={}
    for i,path,seed in projs:
        if arm=='protected' and path not in pins: continue
        w=source[path+'.weight'].cuda().float()
        d=signvec(w.shape[1],seed) if arm!='raw' else torch.ones(w.shape[1],device=w.device,dtype=torch.int8)
        raw=arm=='raw' and path.endswith('down_proj')
        z=w if raw else rotate(w*d,h)
        if arm=='protected':
            q,sc=protect(w)
            out[path+'.qweight_i8']=q.cpu()
        else:
            q,sc=pack(z,lut,recipe['scale_iterations'])
            out[path+'.qindices_u4']=q.cpu()
        out[path+'.scales_f16']=sc.cpu()
        if arm=='lut':
            tag='input' if i<14 else 'output' if i>=38 else 'recurrent'
            tags=['all',tag]
            role=config['layer_types'][i]
            if path.endswith('down_proj'): tags+=['down',tag+'_down']
            if role=='linear_attention':
                tags+=[tag+'_householder',tag+'_'+path.split('.')[-1].split('_')[0]]
            coarse,scale,fine=[ih.get_tensor(path+'.'+k).cuda() for k in ('tfp6_coarse_u8','scales_f16','tfp6_fine_u8')]
            a=sqnr(w,v2.decode_block(coarse,scale,fine,2,True,torch.float32))
            b=sqnr(w,expand(q,sc,d,lut,torch.float32))
            c=sqnr(w,expand(*protect(w),None,lut,torch.float32)) if path in pins else b
            rows[path]=dict(layer=i,role=role,shape=list(w.shape),seed=seed,tags=tags,uses=4 if tag=='recurrent' else 1,
                kurtosis=dict(raw=kurt(w),h64=kurt(rotate(w,h)),d64_h64=kurt(z)),sqnr=dict(ih4=a,lut=b,protected=c),
                validation=validate_pack(z,q,sc,lut,3),protected=path in pins)
            del coarse,scale,fine
        del w,z,d,q,sc
        if len(rows) and len(rows)%30==0: print('projections',len(rows))
    if rows:
        stats=report(rows)
        save('diagnostics.json',dict(summary=stats,projections=rows))
        print(stats['all'])
    if arm=='protected':
        original=safe_open(tmp/'lut/model.safetensors',framework='pt')
        for _,path,_ in projs:
            if path not in pins:
                for suffix in ('.qindices_u4','.scales_f16'):
                    out[path+suffix]=original.get_tensor(path+suffix)
    sizes={}
    for key,value in out.items():
        kind=key.rsplit('.',1)[-1] if value.dtype!=torch.bfloat16 else 'bf16'
        sizes[kind]=sizes.get(kind,0)+value.nbytes
    payload=sum(sizes.values())
    check(payload<=2.75*2**30,'payload')
    dest=folders/'model.safetensors'
    save_file(out,str(dest),metadata={'format':'pt'})
    del out
    result=dict(arm=arm,config=recipe,payload_bytes=payload,parts=sizes,file_bytes=dest.stat().st_size,sha256=digest(dest))
    check(result['file_bytes']<=2.75*2**30,'file bytes')
    save('build-'+arm+'.json',result)
    print(dest.name,payload,result["file_bytes"],result["sha256"])
