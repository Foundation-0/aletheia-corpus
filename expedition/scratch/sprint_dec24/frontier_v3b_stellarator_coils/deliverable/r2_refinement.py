"""Diagnose finite trace bias and check the 12-coil lead on the original 200-turn protocol."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from r2_independent_audit import (Field,read,write,PRIMARY,axis_data,trace,trial_input,engineering,
                                  periodic,containment,require,derivative,norm,points,TAU,surface)
import json,numpy as np
from multiprocessing import Pool

def twelve():
    data,_,_=trial_input(ROOT/'trials/12_qs_240.json')
    for i,c in enumerate(data['coils']):
        c.update(type=i//4+1,name=f'coil{i+1}',points_m=c['points_m'].tolist())
    trial=next(t for t in json.loads((ROOT/'r2_search_results.json').read_text()) if t['tag']=='12_qs_240')
    C=Field(data)
    a,axis,info=axis_data(C,trial['R_start']+.055)
    rs=a[0]+(trial['R_start']-a[0])*np.arange(1,5)/4
    data.update(name='trial_12coil',nfp=2,axis_R_m=a[0],fieldline_start_R_m=rs.tolist())
    write(ROOT/'trial_12coil.json',data)
    result=trace(C,a,rs)
    lines=[t[0] for t in result]
    geom=np.stack([t[1] for t in result])
    info.update(lines=lines,nested_polygons=containment(geom,axis),
                well_percent=100*(1-lines[-1]['Vprime']/info['Vprime_axis']),
                **engineering(data,periodic(geom[-1],lines[-1]['iota'])))
    write(ROOT/'r2_twelve.json',info)
    require(info['nested_polygons'] and max(v['cv'] for v in lines)<1e-3,'12-coil sections')
    require(abs(lines[-1]['fqs']/trial['fqs']-1)<.02,'12-coil edge repeat')
    print('12 coils',lines[-1]['fqs'],info['well_percent'],flush=True)

def mesh_test(job):
    name,cache=job
    C=Field(read(name))
    info=json.loads((cache/(name+'.json')).read_text())
    result=dict(name=name)
    for label,line in [('mid',info['mid']),('edge',info['lines'][-1])]:
        with np.load(cache/(name+'.npz')) as d:
            b,r,z,delta=d['boozer' if label=='mid' else 'edge'].transpose(2,0,1)
        ph=np.pi*np.arange(b.shape[1])/b.shape[1]+delta
        xy=points(r,z,ph)
        B=C.B(xy.reshape(-1,3)).reshape(xy.shape)
        c,s=np.cos(ph),np.sin(ph)
        def tangent(dim):
            factor=1+dim
            radial=factor*derivative(r,dim)
            tor=r*(factor*derivative(delta,dim)+dim)
            return np.stack([radial*c-tor*s,radial*s+tor*c,factor*derivative(z,dim)],-1)
        error=tangent(1)+line['iota']*tangent(0)-C.G*B/b[:,:,None]**2
        result[label]=dict(rms_B=np.sqrt(np.mean((norm(B)-b)**2)),rms_covariant=np.sqrt(np.mean(np.sum(B*tangent(0),axis=-1)**2)),
                           rms_tangent=np.sqrt(np.mean(norm(error)**2)))
    # A denser edge measurement with double quadrature, eight times as many
    # toroidal planes as R1, and independently fitted section frequency.
    F=Field(read(name),192)
    a=np.array([info['axis_R'],info['axis_Z']])
    p,R,Z,D,U=F.integrate([a,[line['R_start'],a[1]]],80,256)
    measured=surface(F,p,R[1],Z[1],D[1],U[1],R[0],Z[0],q=128,m=20)[0]
    result['edge_refit']=measured
    print(name,result,flush=True)
    return result

if __name__=='__main__':
    if len(sys.argv)==1:
        twelve()
    else:
        with Pool(3) as pool:
            out=pool.map(mesh_test,[(n,Path(sys.argv[1])) for n in PRIMARY])
        write(ROOT/'r2_mesh.json',out)
