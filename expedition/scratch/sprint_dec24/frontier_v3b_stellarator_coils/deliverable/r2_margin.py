"""One common geometric margin test for every family after the timed search.
Only the optional fitting step imports the optimiser.
"""
import os,sys,time,json
from pathlib import Path
from multiprocessing import Pool
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
families=('8','12','16k3','16k5')
def fit(family):
    from r2_search import start
    p,_=start(family)
    x=np.array(json.loads((ROOT/f'trials/{family}_qs_240.json').read_text())['x'])
    p.o.update(wQS=3.,kmax=p.o['kmax']-.04,dcc=.105,dcs=.356,Lmax=7.99,wcc=6.,wcs=6.)
    t=time.process_time()
    original=p.residual
    calls=[0,0]
    def count(x,jac=True):
        calls[int(jac)]+=1
        return original(x,jac)
    p.residual=count
    x,f=p.lm(x,nit=120,verbose=0,tol=0)
    tag=family+'_margin'
    out=dict(tag=tag,seconds=time.process_time()-t,calls=calls,objective=f,info=p.info,x=x.tolist())
    (ROOT/'margins'/f'{tag}.json').write_text(json.dumps(out,default=float))
    print(tag,calls,out['seconds'],p.fmt(p.info),flush=True)

def measure(family):
    from r2_independent_audit import (trial_input,trial_job,Field,axis_data,trace,write,containment,
                                      periodic,engineering,require)
    path=ROOT/'margins'/f'{family}_margin.json'
    data,seed,_=trial_input(path)
    row=trial_job(path)
    C=Field(data)
    a,axis,info=axis_data(C,seed+.055)
    rs=a[0]+(row['R_start']-a[0])*np.arange(1,5)/4
    result=trace(C,a,rs)
    lines=[dict(t[0],R_start=r) for t,r in zip(result,rs)]
    geom=np.stack([t[1] for t in result])
    info.update(tag=row['tag'],lines=lines,nested_polygons=containment(geom,axis),
                well_percent=100*(1-lines[-1]['Vprime']/info['Vprime_axis']),
                **engineering(data,periodic(geom[-1],lines[-1]['iota'])))
    for i,c in enumerate(data['coils']):
        c.update(type=i//4+1,name=f'coil{i+1}',points_m=c['points_m'].tolist())
    data.update(name=info['tag'],nfp=2,axis_R_m=a[0],fieldline_start_R_m=rs.tolist())
    write(ROOT/'margins'/f'{family}_coils.json',data)
    vp=np.r_[info['Vprime_axis'],[v['Vprime'] for v in lines]]
    info.update(fqs_80=row['fqs'],checked=dict(spacing=info['coil_coil_min']>=.1,
         plasma=info['coil_plasma_min']>=.35,length=info['length_max']<=8,
         curvature=info['kappa_max']<=(5 if family=='16k5' else 3),
         well=np.all(np.diff(vp)<0).item(),closure=max(x['cv'] for x in lines)<1e-3,
         aspect=abs(lines[-1]['aspect']-5.91)<.002,transform=abs(lines[-1]['iota']-.42)<.001))
    info['checked']={k:bool(v) for k,v in info['checked'].items()}
    require(abs(row['fqs']/lines[-1]['fqs']-1)<.03,'inconsistent trace')
    print(family,info['checked'],info['nested_polygons'],lines[-1]['fqs'],flush=True)
    return info

if __name__=='__main__':
    if sys.argv[1:] not in ([],['--fit']):
        raise ValueError('r2_margin.py [--fit]')
    (ROOT/'margins').mkdir(exist_ok=True)
    with Pool(4) as pool:
        if '--fit' in sys.argv:
            pool.map(fit,families)
        rows=pool.map(measure,families)
    (ROOT/'r2_margin.json').write_text(json.dumps(rows,indent=1,allow_nan=False,default=float)+'\n')
