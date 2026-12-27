import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
import numpy as np
from scipy.stats import rankdata
features=['col_max_rms_mean','row_max_rms_mean','kurtosis','max_rms','s1_s2','s1_bulk']
targets=['lut4_db','ih4_db','ih4_minus_lut4_db']
plan=dict(revision=BASE.name,layers=list(range(42)),predictors=features,targets=targets,
          primary='lut4_db',seed=20261226,shuffles=2000,
          method='Raw float64, Fisher excess, absolute maxima, full Gram eigvalsh, bulk = median singular value. Average ranks, two-sided shared PCG64 permutations with plus-one correction. Unadjusted p. S63 LUT4 raw vs H64 IH4 beam 8 both g64, FP16 RMS. Gain confounds rotation and codec.')
def raw():
    save('preregistration.json',plan)
    save('inventory.json',inventory())
    import quant_core as qc
    rows=[]
    for i in plan['layers']:
        w=load(down(i))
        x=w.double()
        s=torch.linalg.eigvalsh(x@x.T).clamp_min_(0).sqrt_().flip(0).numpy()
        check(s[-1]>0,'rank deficient')
        def ratio(dim): return (x.abs().amax(dim=dim)/x.square().mean(dim=dim).sqrt()).mean().item()
        z=x-x.mean()
        row=dict(layer=i,col_max_rms_mean=ratio(0),row_max_rms_mean=ratio(1),
                 kurtosis=(z.square().square().mean()/z.square().mean().square()-3).item(),
                 max_rms=ratio(None),s1_s2=s[0]/s[1],s1_bulk=s[0]/np.median(s),
                 s1=s[0],s2=s[1],bulk=np.median(s))
        del x,z
        _,score,_=qc._quantize_blocks(w,64,(2,64),lambda b:qc._quantize_tier1_block(
            b,rotate_h64=False,group_size=64,codebook=qc.SPHEREMAP_S63_4B),'cpu')
        row['lut4_db']=score
        rows.append(row)
        print(row,flush=True)
        save('features.json',rows)
def invariance(rows):
    import quant_core as qc
    i=min(rows,key=lambda r:r["lut4_db"])["layer"]
    x=load(down(i)).double()
    def spectrum(a): return torch.linalg.eigvalsh(a@a.T).sqrt()
    raw=spectrum(x)
    rot=spectrum(qc.fwht_64_apply(x))
    diff=((raw-rot).abs()/raw).max().item()
    check(diff<1e-8,"spectrum invariance")
    return dict(layer=i,criterion="minimum LUT4 SQNR",count=len(raw),max_rel_diff=diff)
def analyze(scores):
    rows=read('features.json')
    check(read('preregistration.json')==plan and [r['layer'] for r in rows]==plan['layers'],'design')
    for r in rows:
        r['ih4_db']=scores[down(r['layer'])]
        r['ih4_minus_lut4_db']=r['ih4_db']-r['lut4_db']
    rng=np.random.default_rng(plan['seed'])
    perms=np.stack([rng.permutation(42) for _ in range(2000)])
    def ranks(names):
        a=rankdata([[r[k] for r in rows] for k in names],axis=1,method='average')-21.5
        check(np.isfinite(a).all(),'nonfinite')
        return a
    X,Y=ranks(features),ranks(targets)
    res={}
    for t,y in zip(targets,Y):
        res[t]={}
        for name,x in zip(features,X):
            d=x@y
            extreme=int((np.abs(y[perms]@x)>=abs(d)).sum())
            res[t][name]=dict(rho=d/np.sqrt((x@x)*(y@y)),p=(1+extreme)/2001,extreme=extreme)
    return dict(invariance=invariance(rows),plan=plan,prereg_sha256=sha('preregistration.json'),features_sha256=sha('features.json'),rows=rows,tests=res)
if __name__=='__main__':
    if sys.argv[1]=='raw': raw()
    else: print(json.dumps(analyze(read('down_scores.json')),sort_keys=True))
