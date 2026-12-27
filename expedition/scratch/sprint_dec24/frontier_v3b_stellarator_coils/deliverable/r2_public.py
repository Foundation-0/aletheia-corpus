"""Reference cases from the public Navigator. Only data, never SIMSOPT code."""
import json,hashlib,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from r2_independent_audit import Field,axis_data,trace,engineering,periodic,TAU,write
import numpy as np

def extract(path,idx):
    j=json.loads(path.read_text())
    d=j['simsopt_objs']
    def values(c):
        return d[c['dofs']['value']]['x']['data']
    shapes=[]
    for ptr in j['graph'][1][:2]:
        coil=d[ptr['value']]
        c=d[coil['curve']['value']]
        current=d[coil['current']['value']]
        I=current['scale']*d[current['current_to_scale']['value']]['current']
        shapes.append([I,values(c)])
    s=[values(d[ptr['value']]) for ptr in j['graph'][0]]
    return dict(public_ID=idx,source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),shapes=shapes,
                axis_guess=sum(s[0][:11]),edge_guess=sum(s[-1][:121]))

def analyse(entry):
    coils=[]
    for I,v in entry['shapes']:
        coef=np.reshape(v,(3,-1))
        phase=np.outer(TAU*np.arange(192)/192,np.arange(1,(coef.shape[1]+1)//2))
        points=coef[:,0]+np.sin(phase)@coef[:,1::2].T+np.cos(phase)@coef[:,2::2].T
        for S in [[1,1,1],[1,-1,-1],[-1,-1,1],[-1,1,-1]]:
            coils.append(dict(current_A=I*S[2],points_m=points*S))
    data=dict(coils=coils)
    C=Field(data,192)
    sign=np.sign(C.at(*np.array([[entry['axis_guess'],0.,0.]]).T)[1][0])
    for coil in coils:
        coil['current_A']*=sign/C.G
    C=Field(data,192)
    a,_,meta=axis_data(C,entry['axis_guess'])
    print(entry['public_ID'],meta,flush=True)
    out=dict(public_ID=entry['public_ID'],axis=meta,measurements=[])
    R=entry['edge_guess']
    for i in range(6):
        v,g,_=trace(C,a,[R],200 if i==0 else 80)[0]
        print(i,R,v,flush=True)
        if i==0 or abs(v['aspect']-5.91)<.003 or i==5:
            row=engineering(data,periodic(g,v['iota']),False)
            row.update(v,R_start=R,well_percent=100*(1-v['Vprime']/meta['Vprime_axis']))
            out['measurements'].append(row)
            if i:
                break
        R=a[0]+(R-a[0])*v['aspect']/5.91
    return out

if __name__=='__main__':
    import multiprocessing
    path=ROOT/'public_inputs.json'
    if len(sys.argv)==3:
        write(path,[extract(Path(p),idx) for p,idx in zip(sys.argv[1:],(766425,361944))])
    with multiprocessing.Pool(2) as pool:
        write(ROOT/'r2_public.json',pool.map(analyse,json.loads(path.read_text())))
