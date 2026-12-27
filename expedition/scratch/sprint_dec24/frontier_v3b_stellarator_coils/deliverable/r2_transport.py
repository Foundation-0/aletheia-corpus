"""Particle and 1/nu estimates in the independently measured vacuum fields."""
import os,sys,json,ctypes,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
threads=os.environ.get('R2_THREADS','7')
from r2_independent_audit import (Field,read,write,periodic,require,points,norm,
                                  derivative,TAU,PRIMARY,first_pass)
os.environ['OMP_NUM_THREADS']=threads
import numpy as np
from scipy import signal,ndimage,constants,spatial,integrate,interpolate

MASS=constants.physical_constants['alpha particle mass'][0]
SPEED=np.sqrt(2*3.5e6*constants.e/MASS)
RHO=MASS*SPEED/(2*constants.e*5*5.3)
TIME=0.010*SPEED/5
RK=np.ascontiguousarray(np.vstack((integrate.DOP853.A,integrate.DOP853.B)))

def compile_kernel(tmp):
    lib=Path(tmp)/'orbit.so'
    subprocess.run(['g++','-std=c++17','-shared','-fPIC','-O3','-march=native',
                    '-fopenmp','-fno-math-errno',str(ROOT/'r2_orbits.cpp'),'-o',str(lib)],check=True)
    f=ctypes.CDLL(str(lib)).integrate
    P=np.ctypeslib.ndpointer(dtype=np.float64,flags='C_CONTIGUOUS')
    i,d=ctypes.c_int,ctypes.c_double
    f.argtypes=[P,P,i,i,i,d,d,P,i,P,d,d,P]
    f.restype=None
    return f

def spline(a):
    for j in range(3):
        a=ndimage.spline_filter1d(a,5,axis=j,mode='mirror' if j else 'grid-wrap')
    return np.ascontiguousarray(a)

def signed_distance(rz,curve):
    tangent=derivative(curve)
    _,j=spatial.cKDTree(curve).query(rz)
    # Sections are clockwise, so the right normal points inward.
    return np.sum((rz-curve[j])*tangent[j,::-1]*[1,-1],axis=1)/norm(tangent[j])

class Vacuum:
    def __init__(self,f,C,edge,n=104,inv=56):
        self.func=f
        self.inv=inv
        nr,nz=2*int(.43*inv)+1,2*int(.59*inv)+1
        p=np.arange(n)*np.pi/n
        wall=signal.resample(signal.resample(edge,n,axis=1),1024,axis=0)
        grid=np.empty((n,nr,nz,4))
        level=np.empty((n,nr,nz))
        x,z=np.mgrid[:nr,:nz].reshape(2,-1)
        for i,t in enumerate(p):
            R=1+.19*np.cos(2*t)+(x-nr//2)/inv
            Z=-.16*np.sin(2*t)+(z-nz//2)/inv
            a,b,c=C.B(points(R,Z,t)).T
            v,w=np.cos(t),np.sin(t)
            grid[i]=np.column_stack([a*v+b*w,b*v-a*w,c,np.sqrt(a*a+b*b+c*c)]).reshape(nr,nz,4)
            level[i]=signed_distance(np.stack((R,Z),axis=-1),wall[:,i]).reshape(nr,nz)
        self.f=spline(grid)
        self.l=spline(level)

    def orbit(self,starts,time=0,h=.12):
        out=np.zeros((len(starts),12))
        self.func(self.f,self.l,*self.l.shape,self.inv,RHO,RK,len(starts),np.ascontiguousarray(starts),time,h,out)
        require(np.isfinite(out).all(),'invalid orbit')
        return out

def launches(b,n,seed=981177):
    # IID flux-shell positions, Jacobian proportional to G/B^2. Common random
    # numbers couple the three runs. A uniform pitch cosine gives isotropy.
    gen=np.random.default_rng(seed)
    sampler=ndimage.spline_filter(b[:,:,0],order=3,mode='grid-wrap')
    u=gen.random((3,n*5))
    coords=u[:2]*np.array(b.shape[:2])[:,None]
    field=ndimage.map_coordinates(sampler,coords,mode='grid-wrap',prefilter=False)
    pick=np.flatnonzero(u[2]<(0.8/field)**2)[:n]
    require(len(pick)==n and field.min()>.8,'proposal bound')
    def get(j):
        return ndimage.map_coordinates(b[:,:,j],coords[:,pick],order=5,mode='grid-wrap')
    return np.column_stack((get(1),np.pi*(u[1,pick]+gen.integers(0,2,n))+get(3),get(2),gen.uniform(-1,1,n)))

def validate(mesh,C,start,edge):
    diag=mesh.orbit(start)
    R,p,Z,_=start.T
    xyz=points(R,Z,p)
    exact=C.B(xyz)
    b=norm(exact)
    P=np.column_stack([np.cos(p),np.sin(p),np.zeros(len(R))])
    Q=P[:,[1,0,2]]*[-1,1,1]
    T=np.stack([P,Q,np.tile([0,0,1],(len(R),1))])
    grad=np.array([(norm(C.B(xyz+1e-5*e))-norm(C.B(xyz-1e-5*e)))/2e-5 for e in T]).T
    projected=np.einsum('ijk,jk->ji',T,exact)
    x,y=edge.transpose(2,0,1)
    test=np.stack([x,np.broadcast_to(np.arange(x.shape[1])*np.pi/x.shape[1],x.shape),y,0*y],-1)
    wall=mesh.orbit(test.reshape(-1,4))
    require(diag[:,1].min()>0,'launch outside wall')
    return dict(max_B_error=norm(diag[:,5:8]*diag[:,:1]-projected).max(),
                max_gradient_error=norm(diag[:,2:5]-grad).max(),max_wall_error=abs(wall[:,1]).max())

def summary(res):
    lost=res[:,10]>0
    n=len(res)
    z=1.96
    p=lost.mean()
    h=z*np.sqrt(p*(1-p)/n+z*z/(4*n*n))
    interval=(p+z*z/(2*n)+np.array([-h,h]))/(1+z*z/n)
    require(np.all((res[:,0]>=TIME*(1-1e-12))|lost),'aborted trajectory')
    return dict(n=n,lost=int(lost.sum()),fraction=p,Wilson95=interval.tolist(),
                max_energy_error=res[:,1].max(),max_mu_inferred_relative=res[:,2].max(),
                max_mu_inferred_normalised=(res[:,2]*res[:,5]).max(),
                lost_by_100us=int(np.sum(lost&(res[:,0]<=.01*TIME))),
                lost_by_1ms=int(np.sum(lost&(res[:,0]<=.1*TIME))))

def alpha(name,cache,func,count=216,step=.12,refine=32):
    C=Field(read(name))
    meta=json.loads((cache/f'{name}.json').read_text())
    with np.load(cache/f'{name}.npz') as a:
        edge=periodic(a['sections'][-1],meta['lines'][-1]['iota'])
        start=launches(a['boozer'],count)
    mesh=Vacuum(func,C,edge)
    val=validate(mesh,C,start,edge)
    print(name,val,flush=True)
    res=mesh.orbit(start,TIME,step)
    out=dict(name=name,step=step,duration_s=.010,s=meta['mid']['s'],validation=val,
             **summary(res),starts=start.tolist(),orbits=res.tolist())
    print(name,summary(res),flush=True)
    if refine:
        fine=Vacuum(func,C,edge,n=144,inv=72)
        r=fine.orbit(start[:refine],TIME,step*.65)
        out['refinement']=dict(**summary(r),validation=validate(fine,C,start,edge),
                            disagreements=int(np.sum(r[:,10]!=res[:refine,10])),orbits=r.tolist())
        print('refined',summary(r),out['refinement']['disagreements'],flush=True)
    return out

def nemov(boozer,io,G,turns,pitches,per_period,order,phase=0.,qa=False,direct=False):
    """Nemov well sum in the b'=Bturn/Bref convention, G>0, Bref=Rref=1."""
    b,r,z,delta=boozer.transpose(2,0,1)
    # At fixed zeta, |grad psi|=B |x_theta| in vacuum (I=0).
    grad=b*np.sqrt(derivative(r)**2+derivative(z)**2+(r*derivative(delta))**2)
    if qa:
        b=np.broadcast_to(b.mean(1)[:,None],b.shape)
    # |grad psi| k_G = +/- B_theta. Subtract dB/dzeta along the
    # field divided by iota, whose integral at equal bounce B vanishes.
    drive=derivative(b) if direct else -2*derivative(b,1)/io
    dz=np.pi/per_period
    zeta=np.arange(2*turns*per_period)*dz
    ij=np.array([(phase+io*zeta)*len(b)/TAU,zeta*b.shape[1]/np.pi])
    def along(y):
        return ndimage.map_coordinates(y,ij,mode='grid-wrap',order=5)
    B,H,P=map(along,(b,drive,grad))
    dlB=G*dz/B**2
    prefactor=np.pi/(8*np.sqrt(2))*dlB.sum()/(dlB@P)**2
    field=interpolate.CubicSpline(zeta,B)
    velocity=interpolate.CubicSpline(zeta,H)
    low,high=B.min(),B.max()
    # Midpoints in a cosine map concentrate nodes near deeply trapped
    # particles and the trapped-passing boundary.
    theta=(np.arange(pitches)+.5)*np.pi/pitches
    targets=low+(high-low)*(.5-.5*np.cos(theta))
    weight=(high-low)*np.pi/(2*pitches)*np.sin(theta)
    t,w=np.polynomial.legendre.leggauss(order)
    w*=np.cos(t*np.pi/2)*np.pi/2
    t=np.sin(t*np.pi/2)
    value=0.
    count=0
    for target,db in zip(targets,weight):
        region=B<target
        flips=np.flatnonzero(region[1:]!=region[:-1])
        if region[0]:
            flips=flips[1:]
        ix=flips[:len(flips)//2*2]
        if not ix.size:
            continue
        root=zeta[ix]+dz*(target-B[ix])/(B[ix+1]-B[ix])
        for _ in range(3):
            root=np.clip(root-(field(root)-target)/field(root,1),zeta[ix],zeta[ix+1])
        a,bend=root[::2],root[1::2]
        h=.5*(bend-a)
        x=.5*(a+bend)[:,None]+h[:,None]*t
        Bx=field(x)
        measure=np.sqrt(np.maximum(1-Bx/target,0.))*G/Bx**2
        I=h*(measure@w)
        Hwell=h*((measure*velocity(x)*(4/Bx-1/target))@w)/np.sqrt(target)
        require(I.min()>0,'zero-width bounce interval')
        value+=db*np.sum(Hwell**2/I)
        count+=len(I)
    return dict(eps32=value*prefactor,wells=count,turns=turns,pitches=pitches,order=order,per_period=per_period,
                phase=phase,exact_QA=qa,direct=direct)

def ripple(name,cache):
    info=json.loads((cache/(name+'.json')).read_text())
    out={}
    with np.load(cache/(name+'.npz')) as g:
        for key,io in [('boozer',info['mid']['iota']),('edge',info['lines'][-1]['iota'])]:
            args=(g[key],io,info['G_measured'])
            vals=[nemov(*args,*a) for a in [(64,96,96,80),(128,192,160,128),(256,384,224,192),
                        (256,384,224,192,1.45),(128,192,160,128,0.,False,True),
                        (64,96,128,112,0.,True,True)]]
            out['mid' if key=='boozer' else key]=vals
            print(name,key,[v['eps32'] for v in vals],flush=True)
    return out

def replay(cache,full=False):
    # Every recorded endpoint and invariant bound is checked. The shorter
    # run retraces a fixed prefix of the identical ensemble for the full time.
    archive=json.loads((ROOT/'r2_transport_results.json').read_text())
    require([v['name'] for v in archive]==list(PRIMARY),'particle roster')
    with tempfile.TemporaryDirectory() as tmp:
        f=compile_kernel(tmp)
        for v in archive:
            name=v['name']
            if not (cache/(name+'.npz')).is_file():
                first_pass(name,cache)
            info=json.loads((cache/(name+'.json')).read_text())
            require(abs(info['mid']['s']-.25)<6e-6,'launch flux')
            records=np.array(v['orbits'])
            require(records.shape==(216,12) and np.isfinite(records).all(),'particle data')
            stats=summary(records)
            require(stats['lost']==v['lost'] and stats['max_energy_error']<1e-5 and
                    stats['max_mu_inferred_relative']<1e-4,'particle archive')
            fine=np.array(v['refinement']['orbits'])
            require(fine.shape==(32,12) and np.isfinite(fine).all() and
                    np.array_equal(fine[:,10],records[:32,10]) and v['refinement']['disagreements']==0
                    and summary(fine)['max_energy_error']<1e-5 and summary(fine)['max_mu_inferred_relative']<1e-4,
                    'mesh refinement')
            if full:
                result=alpha(name,cache,f)
                require(abs(result['lost']-v['lost'])<=2 and result['max_energy_error']<1e-5
                        and result['max_mu_inferred_relative']<1e-4,'fresh ensemble')
                require(result['refinement']['disagreements']==0 and result['validation']['max_wall_error']<.003
                        and result['validation']['max_B_error']<5e-6 and result['validation']['max_gradient_error']<5e-5,
                        'fresh mesh validation')
                rip=ripple(name,cache)
                for key in ('mid','edge'):
                    require(abs(rip[key][2]['eps32']/v['ripple'][key][2]['eps32']-1)<.03 and
                            rip[key][-1]['eps32']<1e-16,'full ripple')
                write(cache/(name+'_full.json'),dict(**result,ripple=rip))
                continue
            with np.load(cache/(name+'.npz')) as a:
                b=a['boozer']
                starts=launches(b,216)
                require(np.max(abs(starts-np.array(v['starts'])))<1e-4,'launch reproducibility')
                edge=periodic(a['sections'][-1],info['lines'][-1]['iota'])
                for label,g,io in [('mid',b,info['mid']['iota']),('edge',a['edge'],info['lines'][-1]['iota'])]:
                    eps=nemov(g,io,info['G_measured'],128,192,160,128)['eps32']
                    target=v['ripple'][label][1]['eps32']
                    require(abs(eps/target-1)<.03 and v['ripple'][label][-1]['eps32']<1e-16,'well integral')
                control=nemov(b,info['mid']['iota'],info['G_measured'],32,48,128,112,qa=True,direct=True)
                require(control['eps32']<1e-14,'synthetic QA control')
            C=Field(read(name))
            mesh=Vacuum(f,C,edge)
            val=validate(mesh,C,starts,edge)
            require(val['max_B_error']<5e-6 and val['max_gradient_error']<5e-5 and val['max_wall_error']<.003,
                    'interpolation residual')
            new=mesh.orbit(starts[:8],TIME,v['step'])
            require(np.array_equal(new[:,10],records[:8,10]) and summary(new)['max_energy_error']<1e-5
                    and summary(new)['max_mu_inferred_relative']<1e-4,'orbit replay')
            print(name,stats['lost'],'of 216 lost, eight full-duration replays agree',flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--cache',type=Path)
    parser.add_argument('--full',action='store_true')
    opt=parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        cache=opt.cache or Path(temp)
        cache.mkdir(exist_ok=True)
        replay(cache,opt.full)
