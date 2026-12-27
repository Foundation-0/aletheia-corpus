"""Time-limited continuations of the R1 solver. Independent measurements live elsewhere."""
from pathlib import Path
import os, json, sys, time, importlib.util
for variable in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[variable]="1"
from multiprocessing import Pool
import numpy as np

base = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('solver',base/'single_stage_solver.py')
solver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(solver)
families = {'8':'new_8coil','16k3':'baseline_16coil_k3','16k5':'baseline_16coil_k5','12':'baseline_16coil_k3'}

def start(family):
    st=json.loads((base/'coils/solver_states.json').read_text())[families[family]]
    if family=='12':
        # Interpolate the centres and harmonics at the midpoints of three sectors.
        x=np.array(st['x'])
        c=x[:160].reshape(4,40)
        v=np.stack([np.interp((np.arange(3)+.5)*4/3-.5,np.arange(4),col) for col in c.T],axis=1)
        v[:,0]=1/12
        st.update(x=np.r_[v.ravel(),x[160:]].tolist(),shapes=st['shapes'][:3])
    return solver.problem(st)

def flat_target():
    a=json.loads((base/'flat_b20_axis.json').read_text())
    t=np.arange(128)*np.pi/64
    h=np.outer(t,2*np.arange(len(a['rc'])))
    r=np.cos(h)@a['rc']
    points=np.stack([r*np.cos(t),r*np.sin(t),np.sin(h)@a['zs']],axis=1)
    tangent=np.fft.ifft(1j*np.fft.fftfreq(len(t),1/len(t))[:,None]*np.fft.fft(points,axis=0),axis=0).real
    speed=np.linalg.norm(tangent,axis=1)
    return points[::2],(tangent/speed[:,None]/speed.mean())[::2]

def anchor(p):
    points,target=flat_target()
    old=p.residual
    def penalty(x,jac=True):
        val=old(x,jac)
        cs,_=p.split(x)
        out=p.field(points,[c.geo(q) for c,(_,q) in zip(p.coils,cs)],[a for a,_ in cs],jac)
        error=(out[0] if jac else out)-target
        p.info['axis_error']=np.linalg.norm(error)/np.sqrt(len(points))
        weight=5/np.sqrt(len(points))
        if not jac:
            return np.r_[val,error.ravel()*weight]
        J=np.zeros((error.size,p.n))
        for i,d in zip(p.ic,out[2]):
            J[:,i:i+d.shape[2]]=d.reshape(error.size,-1)*weight
        return np.r_[val[0],error.ravel()*weight],np.vstack((val[1],J))
    p.residual=penalty

def run(job,resume=False):
    fam,mode=job
    p,x=start(fam)
    if mode=='qs':
        p.o.update(wQS=3.)
    if mode=='flat':
        anchor(p)
    if any(p.links(x)):
        raise ValueError('linked seed')
    original=p.residual
    calls=[0,0]
    def counted(x,jac=True):
        calls[int(jac)]+=1
        return original(x,jac)
    p.residual=counted
    total=0
    for budget in (60,240):
        path=base/'trials'/f'{fam}_{mode}_{budget}.json'
        if resume and path.exists():
            saved=json.loads(path.read_text())
            total=saved['seconds']
            calls[:]=saved['calls']
            x=np.array(saved['x'])
            if total>=budget: continue
        t=time.process_time()
        # LM uses its module's clock for the stopping condition.
        class Cpu:
            time=staticmethod(time.process_time)
        solver.time=Cpu
        x,f=p.lm(x,nit=5000,verbose=0,tol=0,tmax=budget-total)
        total+=time.process_time()-t
        while total<budget:
            t=time.process_time()
            x,f=p.lm(x,nit=5000,verbose=0,tol=0,tmax=budget-total)
            total+=time.process_time()-t
        tag=f'{fam}_{mode}_{budget}'
        out=dict(tag=tag,budget=budget,seconds=total,calls=calls,objective=f,info=p.info,x=x.tolist())
        (base/'trials'/f'{tag}.json').write_text(json.dumps(out,default=float))
        print(tag,total,calls,p.fmt(p.info),p.info.get('axis_error'),flush=True)

if __name__=='__main__':
    (base/'trials').mkdir(exist_ok=True)
    with Pool(9) as pool:
        jobs=[(k,m) for m in ('same','qs') for k in families]+[('8','flat')]
        pool.starmap(run,[(job,'--resume' in sys.argv) for job in jobs])
