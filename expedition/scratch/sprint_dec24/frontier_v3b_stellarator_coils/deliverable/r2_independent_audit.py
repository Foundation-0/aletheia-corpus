"""Independent vacuum audit. The only physics inputs are the exported point clouds,
signed currents and launch radii. Round 1 results enter only after measurement.
Lengths are normalised by the nominal R0, fields by the nominal G/R0.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
from pathlib import Path
import json, sys
from multiprocessing import Pool
import numpy as np
from scipy import optimize, interpolate, signal, spatial, integrate

ROOT=Path(__file__).resolve().parent
TAU=2*np.pi
PRIMARY=('new_8coil','baseline_16coil_k3','baseline_16coil_k5')
norm=lambda v: np.linalg.norm(v,axis=-1)

def require(test,why):
    if not test:
        raise ValueError(why)

def read(name):
    return json.loads((ROOT/'coils'/f'{name}.json').read_text())

def write(path,data):
    Path(path).write_text(json.dumps(data,indent=1,allow_nan=False,default=float)+'\n')

def points(R,Z,phi):
    return np.stack((R*np.cos(phi),R*np.sin(phi),Z),axis=-1)

def derivative(y,axis=0):
    n=y.shape[axis]
    k=np.fft.fftfreq(n,1/n)
    if n%2==0:
        k[n//2]=0
    return np.fft.ifft(np.fft.fft(y,axis=axis)*(1j*k).reshape([n if j==axis else 1 for j in range(y.ndim)]),axis=axis).real

class Field:
    def __init__(self,description,n=96):
        self.n=n
        self.I=np.array([c['current_A'] for c in description['coils']])
        y=np.array([c['points_m'] for c in description['coils']])
        self.x=signal.resample(y,n,axis=1)
        self.v=derivative(self.x,1)
        self.dl=self.v*(TAU/n)
        self.w=self.dl*(self.I[:,None,None]*1e-7)
        self.source=np.ascontiguousarray(self.x.reshape(-1,3).T)
        self.weight=np.ascontiguousarray(self.w.reshape(-1,3).T)
        self.G=2e-7*abs(self.I).sum()

    def at(self,x,y,z):
        # Structure of arrays avoids materialising a (...,ncoil,nq,3) cross product.
        dx=x[:,None]-self.source[0]
        dy=y[:,None]-self.source[1]
        dz=z[:,None]-self.source[2]
        r=dx*dx+dy*dy+dz*dz
        s=1/(r*np.sqrt(r))
        u,v,w=self.weight
        a,b,c=s*dx,s*dy,s*dz
        return c@v-b@w,a@w-c@u,b@u-a@v

    def B(self,P):
        return np.concatenate([np.column_stack(self.at(*part.T)) for part in np.array_split(P,1+len(P)//96)])

    def flux(self,curve):
        # Stokes on a closed cross section, A = mu0/(4pi) integral I dl/r.
        A=(1/spatial.distance.cdist(curve,self.source.T))@self.weight.T
        return abs(np.sum(A*derivative(curve)))*TAU/len(curve)

    def integrate(self,rz,turns,steps=128,rtol=1e-10):
        R,Z=np.asarray(rz).T
        initial=np.concatenate([R,Z,0*R,0*R])
        def rhs(p,state):
            r,z,_,_=state.reshape(4,-1)
            co,si=np.cos(p),np.sin(p)
            a,b,c=self.at(r*co,r*si,z)
            dl_over_B=r/(co*b-si*a)
            return np.concatenate((co*a+si*b,c,(a*a+b*b+c*c)/self.G,np.ones_like(c)))*np.tile(dl_over_B,4)
        def stop(p,state):
            r,z=state.reshape(4,-1)[:2]
            return min(r.min()-.28,2.-r.max(),1-abs(z).max())
        stop.terminal=True
        grid=np.linspace(0,turns*TAU,int(turns*steps)+1) if steps else None
        iv=integrate.solve_ivp(rhs,(0,turns*TAU),initial,method='DOP853',t_eval=grid,
                               rtol=rtol,atol=rtol*.01,events=stop)
        require(iv.status==0,'trace left the domain or integration failed')
        r,z,d,u=iv.y.reshape(4,len(rz),-1)
        return iv.t,r,z,d,u

    def axis(self,seed):
        def section(x):
            _,r,z,_,_=self.integrate([x],.5,0,2e-12)
            return np.array([r[0,-1],z[0,-1]])-x
        sol=optimize.root(section,[seed,0.],tol=1e-10)
        require(norm(section(sol.x))<1e-9,'periodic orbit not found')
        return sol.x

def mean_slope(y,p):
    # A high-order Hann taper damps periodic endpoint terms.
    w=np.sin(np.pi*(np.arange(len(p)-1)+.5)/(len(p)-1))**10
    return (np.diff(y)@w)/(np.diff(p)@w)

def unwrap(r,z):
    return -np.unwrap(np.angle(r+1j*z))

def basis(a,m):
    h=np.multiply.outer(a,np.arange(1,m+1))
    return np.column_stack([np.ones(len(a)),np.cos(h),np.sin(h)])

def refine(y,io,period,m=12):
    t=period*np.arange(len(y))
    def residual(i):
        A=basis(t*i,m)
        r=y-A@np.linalg.lstsq(A,y,rcond=1e-9)[0]
        return np.sum(r*r)
    return optimize.minimize_scalar(residual,bounds=(io-.0006,io+.0006),
                                    method='bounded',options={'xatol':1e-12}).x

def section_fit(values,angle,ntheta=96,m=16):
    # All planes at once. Suppress one turn in five for a predictive closure test.
    n,q,d=values.shape
    design=basis(angle,m)
    train=np.random.default_rng(96037).permutation(n)>=n//5
    y=values.reshape(n,-1)
    cv=np.linalg.lstsq(design[train],y[train],rcond=1e-10)[0]
    error=(design[~train]@cv-y[~train]).reshape(-1,q,d)
    misfit=np.max(np.sqrt(np.mean(norm(error)**2,axis=0)))
    coef=np.linalg.lstsq(design,y,rcond=1e-10)[0]
    grid=(basis(np.arange(ntheta)*TAU/ntheta,m)@coef).reshape(ntheta,q,d)
    return grid,misfit,np.linalg.cond(design)

def spectrum(b):
    residual=b-b.mean(axis=1,keepdims=True)
    H=np.fft.fft2(b)/b.size
    H[:,0]=0
    power=np.sum(abs(H)**2)
    b0=b.mean()
    require(abs(power-np.mean(residual**2))<1e-14,'Parseval mismatch')
    a,j=np.unravel_index(abs(H).argmax(),H.shape)
    return dict(fqs=np.sqrt(power/np.mean(b*b)),complex_over_B00=np.sqrt(power)/b0,
                real_over_B00=np.sqrt(2*power)/b0,B00=b0,B10=2*abs(np.fft.fft(b.mean(1))[1])/len(b),
                max_break=abs(residual).max()/b0,peak_real_mode=[int(np.fft.fftfreq(len(b),1/len(b))[a]),
                -int(np.fft.fftfreq(b.shape[1],1/b.shape[1])[j]),2*abs(H[a,j])/b0])

def surface(C,p,R,Z,D,U,axis_r,axis_z,q=64,m=16):
    # q geometric planes per half-turn. At fixed phi the section phase is
    # iota*phi modulo a plane-dependent shear. At fixed zeta it is iota*zeta.
    angle=unwrap(R-axis_r,Z-axis_z)
    io=mean_slope(angle,p)
    h=len(p)//2
    diff=abs(mean_slope(angle[:h+1],p[:h+1])-mean_slope(angle[h:],p[h:]))
    turns=(len(p)-1)//q
    # The taper can fail at a low rational. Refine by variable projection on
    # four planes in that case. The phase drift is common to all four.
    if diff>1e-4 or turns<190:
        y=np.column_stack([v[:-1].reshape(turns,q)[:,::q//4] for v in (R,Z)])
        io=refine(y,io,np.pi)
    alpha=io*np.pi*np.arange(turns)
    geom,cv,cond=section_fit(np.stack([R[:-1],Z[:-1]],-1).reshape(turns,q,2),alpha,m=m)
    r,z=geom.transpose(2,0,1)
    dz=derivative(z)
    area=TAU*abs((r*dz).mean())
    volume=TAU**2*abs((r*r*dz).mean())/2
    major=volume/(TAU*area)
    flux=C.flux(points(r[:,0],z[:,0],0.))
    # Invert the scalar potential along this line. Drop an incomplete last period.
    end=(turns-1)*q
    zz=p[:end]
    require(D[-1]>zz[-1] and np.min(np.diff(D))>0,'potential inversion')
    rr,hh,delta=interpolate.make_interp_spline(D,np.column_stack([R,Z,p-D]),k=5)(zz).T
    b=norm(C.B(points(rr,hh,zz+delta)))
    # u = theta_B - iota * (zeta mod pi) is constant within each period.
    grid,err,_=section_fit(np.stack([b,rr,hh,delta],-1).reshape(-1,q,4),alpha[:-1],m=m)
    k=np.fft.fftfreq(len(grid),1/len(grid))
    shift=np.exp(-1j*np.outer(k,io*p[:q]))
    boozer=np.fft.ifft(np.fft.fft(grid,axis=0)*shift[:,:,None],axis=0).real
    result=dict(iota=io,half_change=diff,Vprime=TAU*mean_slope(U,p),aspect=major/np.sqrt(area/np.pi),
                volume=volume,flux=flux,cv=cv,condition=cond,boozer_cv=err,**spectrum(boozer[:,:,0]))
    return result,geom,boozer

def axis_data(C,seed):
    a=C.axis(seed)
    p,R,Z,D,U=C.integrate([a,a+[1e-5,0],a-[1e-5,0],a+[0,1e-5],a-[0,1e-5]],1,128,2e-12)
    end=np.array([R[:,-1],Z[:,-1]])
    M=(end[:,[1,3]]-end[:,[2,4]])/2e-5
    io=np.sign(-M[1,0])*np.arccos(np.trace(M)/2)/TAU
    require(abs(np.linalg.det(M)-1)<1e-6 and np.isfinite(io),'non-elliptic axis')
    axis=np.array([R[0,:64],Z[0,:64]]).T
    return a,axis,dict(axis_R=a[0],axis_Z=a[1],G_measured=C.G*D[0,-1]/TAU,G_Tm=C.G,
                      Vprime_axis=U[0,-1],iota_axis=io,map_det=np.linalg.det(M),
                      B_axis_mean_arclength=TAU*C.G/(np.mean(norm(derivative(points(R[0,:-1],Z[0,:-1],p[:-1]))))*TAU))

def trace(C,a,rs,turns=200):
    starts=np.tile(a,(len(rs)+1,1))
    starts[1:,0]=rs
    p,r,z,d,u=C.integrate(starts,turns)
    return [surface(C,p,r[j],z[j],d[j],u[j],r[0],z[0]) for j in range(1,len(starts))]

def mid_surface(C,a,lines):
    r=np.array([v['R_start'] for v in lines])
    f=np.array([v['flux'] for v in lines])
    target=f[-1]/4
    r0=float(interpolate.CubicSpline(np.sqrt(f),r)(np.sqrt(target)))
    for _ in range(3):
        out=trace(C,a,[r0],100)[0]
        e=out[0]['flux']/target-1
        if abs(e)<2e-5:
            out[0].update(R_start=r0,s=out[0]['flux']/f[-1])
            return out
        r0-=.47*e*(r0-a[0])
    raise ValueError('mid-flux solve failed')

def scan(C,a,edge):
    r=(edge-a[0])*np.linspace(.08,1.08,15)
    starts=np.tile(a,(16,1))
    starts[1:,0]+=r
    p,R,Z,_,U=C.integrate(starts,50,32,rtol=1e-9)
    angle=unwrap(R[1:]-R[0],Z[1:]-Z[0])
    return dict(scan_r=r.tolist(),scan_iota=mean_slope(angle,p).tolist(),scan_Vprime=(TAU*mean_slope(U[1:],p)).tolist())

def first_pass(name,folder):
    data=read(name)
    C=Field(data)
    rs=data['fieldline_start_R_m']
    a,axis,summary=axis_data(C,rs[0])
    results=trace(C,a,rs)
    lines=[dict(v,R_start=r) for (v,_,_),r in zip(results,rs)]
    surfaces=np.stack([g for _,g,_ in results])
    output=dict(axis=axis,sections=surfaces)
    if name in PRIMARY:
        mid,g,b=mid_surface(C,a,lines)
        summary['mid']=mid
        output.update(mid=g,boozer=b,edge=results[-1][2])
    summary.update(lines=lines,name=name,well_percent=100*(1-lines[-1]['Vprime']/summary['Vprime_axis']))
    np.savez(Path(folder)/(name+'.npz'),**output)
    write(Path(folder)/(name+'.json'),summary)
    print(name,summary['iota_axis'],lines[-1],flush=True)
    summary.update(scan(C,a,rs[-1]))
    write(Path(folder)/(name+'.json'),summary)
    return summary

def names():
    return sorted(p.stem for p in (ROOT/'coils').glob('*.json') if p.stem!='solver_states')

def periodic(geom,io):
    # Remove the poloidal advance within one geometric half-turn before resampling.
    k=np.fft.fftfreq(len(geom),1/len(geom))
    phase=np.outer(k,np.arange(geom.shape[1])*np.pi*io/geom.shape[1])
    return np.fft.ifft(np.fft.fft(geom,axis=0)*np.exp(-1j*phase)[:,:,None],axis=0).real

def extrema(v):
    n=len(v)
    curve=interpolate.CubicSpline(np.arange(n+1),np.r_[v,v[0]],bc_type='periodic')
    roots=curve.derivative().roots(extrapolate=False)
    return max(v.max(),curve(roots).max(initial=-np.inf))

def reps(C):
    signs=np.array([[1,1,1],[1,-1,-1],[-1,-1,1],[-1,1,-1]])
    for j in range(0,len(C.I),4):
        require(abs(C.x[j:j+4]-signs[:,None]*C.x[j]).max()<1e-9 and
                abs(C.I[j:j+4]-signs[:,2]*C.I[j]).max()<1e-5,'replica symmetry')
        yield j

def forces(data,n):
    C=Field(data,n)
    peaks={}
    def save(key,v):
        peaks[key]=max(peaks.get(key,0.),extrema(norm(v))/1e6)
    a=derivative(C.v,1)
    for j in reps(C):
        I=C.I[j]
        t=C.v[j]/norm(C.v[j])[:,None]
        curv=(a[j]-np.sum(t*a[j],axis=1)[:,None]*t)/norm(C.v[j])[:,None]**2
        kap=norm(curv)
        # Vector identity (sum w/r^3) x target - sum (w x source)/r^3.
        # Integrate mutual and softened self separately.
        b=np.zeros_like(t)
        for k in range(len(C.I)):
            s=spatial.distance.cdist(C.x[j],C.x[k],'sqeuclidean')
            if j==k:
                s+=.05**2/np.sqrt(np.e)
            matrix=1/(s*np.sqrt(s))
            contribution=np.cross(matrix@C.w[k],C.x[j])-matrix@np.cross(C.w[k],C.x[k])
            if j==k:
                selfB=contribution
            else:
                b+=contribution
        mutual=I*np.cross(t,b)
        softened=I*np.cross(t,b+selfB)
        peaks['soft_sampled']=max(peaks.get('soft_sampled',0.),norm(softened).max()/1e6)
        save('soft',softened)
        for key,L,B in [('unit',1,1),('reactor',5.,5.3)]:
            current=abs(I)*L*B
            fac=L*B*B
            save(key+'_mutual',fac*mutual)
            for J in (35,80,100):
                rad=np.sqrt(current/(np.pi*J*1e6))
                hoop=-1e-7*current**2/L*curv*(np.log(8*L/(kap*rad))-.75)[:,None]
                save(key+'_pack_'+str(J),fac*mutual+hoop)
                if J==100:
                    save(key+'_self',hoop)
    return peaks

def clearance(data,edge,fine=True):
    from scipy.ndimage import map_coordinates,spline_filter
    C=Field(data,768)
    phi=np.arange(128)*np.pi/128
    geom=signal.resample(signal.resample(edge,128,axis=1),192,axis=0)
    # One field period represents the whole device. Include every coil copy.
    plasma=points(geom[:,:,0],geom[:,:,1],phi).reshape(-1,3)
    tree=spatial.cKDTree(plasma)
    coefs=[spline_filter(v,5,mode='grid-wrap') for v in geom.transpose(2,0,1)]
    def surface_at(x,y):
        rz=[map_coordinates(v,[[x],[y]],order=5,prefilter=False,mode='grid-wrap')[0] for v in coefs]
        return points(*rz,np.pi*y/128)
    curves=[interpolate.CubicSpline(np.arange(C.n+1),np.vstack((v,v[0])),bc_type='periodic') for v in C.x]
    gap,wall=[],[]
    for j in reps(C):
        for k,X in enumerate(C.x):
            if k==j:
                continue
            d,ii=spatial.cKDTree(X).query(C.x[j])
            v=d.argmin()
            gap.append([d[v],j,k,v,ii[v]])
    for j,x in enumerate(C.x):
        d,ii=tree.query(x)
        v=d.argmin()
        wall.append([d[v],j,v,*divmod(ii[v],128)])
    def polish(fun,x):
        return optimize.least_squares(fun,x,ftol=1e-13,gtol=1e-13,xtol=1e-12).fun
    if fine:
        for item in gap:
            d,j,k,v,w=item
            if d<.14:
                item[0]=norm(polish(lambda u:curves[j](u[0])-curves[k](u[1]),[v,w]))
        for item in wall:
            d,j,v,x,y=item
            if d<min(w[0] for w in wall)+.01:
                item[0]=norm(polish(lambda u:curves[j](u[0])-surface_at(u[1],u[2]),[v,x,y]))
    out=dict(coil_plasma_min=min(wall)[0],coil_coil_min=min(gap)[0])
    for key,L,B in [('unit',1.,1.),('reactor',5.,5.3)]:
        out[key]={}
        for J in (35,80,100):
            r=np.sqrt(abs(C.I)*L*B/(J*1e6*np.pi))
            out[key][str(J)]=dict(radius_max=r.max(),I_max_MA=abs(C.I).max()*L*B/1e6,
                free_coil=min(d*L-r[j]-r[k] for d,j,k,*_ in gap),
                free_plasma=min(d*L-r[j] for d,j,*_ in wall))
    return out

def engineering(data,edge,full=True):
    C=Field(data,768)
    v=norm(C.v)
    curvature=norm(np.cross(C.v,derivative(C.v,1)))/v**3
    lengths=v.mean(1)*TAU
    bending=TAU*(curvature*v).mean(1)
    rms=np.linalg.svd(C.x-C.x.mean(1,keepdims=True),compute_uv=False)[:,-1]/np.sqrt(C.n)
    out=dict(length_total=lengths.sum(),length_max=lengths.max(),kappa_max=max(map(extrema,curvature)),
             n_coils=len(v),types=len(list(reps(C))),planar_rms=rms.tolist(),bend_min=bending.min(),
             MA_m=(abs(C.I)@lengths)/1e6,**clearance(data,edge))
    f=forces(data,384)
    if full:
        coarse=forces(data,192)
        out['force_max_MN_per_m']=coarse['soft_sampled']
        g=forces(data,768)
        out['force_convergence']={k:g[k]/f[k]-1 for k in g}
        out['forces']=g
        sample=points(edge[:,:,0],edge[:,:,1],np.arange(edge.shape[1])*np.pi/edge.shape[1]).reshape(-1,3)
        b=[Field(data,n).B(sample) for n in (48,96,192)]
        out['quadrature_rel_err']=np.max(norm(b[1]-b[2])/norm(b[2]))
        out['quadrature48']=np.max(norm(b[0]-b[2])/norm(b[2]))
        out['kappa_192']=curvature[:,::4].max()
        # Gauss integral with line elements in metres.
        links=[]
        for j in reps(C):
            for k in range(len(v)):
                if k==j:
                    continue
                x,y=C.x[j,::2],C.x[k,::2]
                mat=spatial.distance.cdist(x,y)**-3
                b=np.cross(mat@C.dl[k,::2],x)-mat@np.cross(C.dl[k,::2],y)
                links.append(np.sum(C.dl[j,::2]*b)/np.pi)
        out['max_abs_link']=np.max(np.abs(links))
    else:
        out['forces']=f
    return out

def engineering_job(name,folder):
    cache=Path(folder)
    info=json.loads((cache/(name+'.json')).read_text())
    with np.load(cache/(name+'.npz')) as d:
        edge=periodic(d['sections'][-1],info['lines'][-1]['iota'])
    out=engineering(read(name),edge)
    write(cache/(name+'_engineering.json'),out)
    print(name,out['forces'],flush=True)
    return out

def trial_input(path):
    # Read only Fourier dofs from the search archive. All shape orders are six.
    trial=json.loads(path.read_text())
    name=path.stem
    n=int(name.split('_')[0].split('k')[0])//4
    v=np.array(trial['x'])
    c=v[:n*40].reshape(n,40)
    coils=[]
    for row in c:
        for signs in ([1,1,1],[1,-1,-1],[-1,-1,1],[-1,1,-1]):
            X=basis(TAU*np.arange(96)/96,6)@row[1:].reshape(3,13).T
            coils.append(dict(current_A=row[0]*5e6*signs[2],points_m=X*signs))
    # R(0,0) of the solver boundary is only a seed for the traced aspect solve.
    return dict(coils=coils),v[n*40+1:n*40+114].sum(),trial

def trial_job(path):
    data,seed,trial=trial_input(path)
    C=Field(data)
    a,axis,ax=axis_data(C,seed+.055)
    R=seed
    for j in range(4):
        line,g,_=trace(C,a,[R],80)[0]
        if abs(line['aspect']-5.91)<.001:
            break
        if j!=3:
            R=a[0]+(R-a[0])*line['aspect']/5.91
    measure=engineering(data,periodic(g,line['iota']),False)
    tgt=json.loads((ROOT/'flat_b20_axis.json').read_text())
    ph=np.pi*np.arange(len(axis))/len(axis)
    arg=np.outer(ph,2*np.arange(len(tgt['rc'])))
    flat=np.stack([np.cos(arg)@tgt['rc'],np.sin(arg)@tgt['zs']],axis=1)
    out=dict(tag=path.stem,seconds=trial['seconds'],calls=trial['calls'],seed=seed,R_start=R,
             iota_axis=ax['iota_axis'],axis_offset_max=norm(flat-axis).max(),
             well_percent=100*(1-line['Vprime']/ax['Vprime_axis']),**line,**measure)
    print(path.stem,*[round(x,7) for x in (line['aspect'],line['cv'],line['fqs'],out['well_percent'],
              measure['length_total'],measure['forces']['reactor_pack_100'],measure['coil_plasma_min'])],flush=True)
    return out

def trials():
    paths=sorted((ROOT/'trials').glob('*.json'))
    require(len(paths)==18,'trial matrix incomplete')
    with Pool(5) as pool:
        rows=pool.map(trial_job,paths,chunksize=1)
    write(ROOT/'r2_search_results.json',rows)

def perturb(job):
    name,sigma,seed=job
    d=read(name)
    rng=np.random.default_rng([seed,7])
    # The ensemble definition, including the unused sine constant, fixes
    # the sequence of normal deviates. Perturb the exported curves in real space.
    draw=rng.standard_normal((2,len(d['coils']),4,3))
    w=1/np.arange(1,5)
    for j,c in enumerate(d['coils']):
        a=TAU*np.arange(len(c['points_m']))/len(c['points_m'])
        phase=np.outer(a,np.arange(4))
        displacement=(np.cos(phase)*w)@draw[0,j]+(np.sin(phase)*w)@draw[1,j]
        c['points_m']=np.array(c['points_m'])+sigma*displacement/np.sqrt(3*w.dot(w))
    C=Field(d,64)
    # Displacements break both symmetries. The map period is a full turn.
    a=np.array([d['axis_R_m'],0.])
    for _ in range(7):
        initial=a+np.array([[0.,0.],[1e-5,0.],[0.,1e-5]])
        _,r,z,_,_=C.integrate(initial,1,0,1e-8)
        residue=np.stack((r[:,-1],z[:,-1]),axis=1)-initial
        if norm(residue[0])<1e-8:
            break
        a-=np.linalg.solve((residue[1:]-residue[0]).T*1e5,residue[0])
    require(norm(residue[0])<1e-7,'perturbed axis failed')
    initial=np.tile(a,(3,1))
    initial[1:,0]+=np.asarray(d['fieldline_start_R_m'][1::2])-d['axis_R_m']
    try:
        p,r,z,beta,_=C.integrate(initial,80,48,1e-7)
    except ValueError as exc:
        return dict(seed=seed,failure=str(exc))
    cv=[]
    for j in (1,2):
        angle=unwrap(r[j]-r[0],z[j]-z[0])
        io=mean_slope(angle,p)
        rz=np.column_stack((r[j,:-1:48],z[j,:-1:48]))
        io=refine(rz,io,TAU,8)
        _,err,_=section_fit(rz[:,None],p[:-1:48]*io,m=8)
        cv.append(err)
    b=norm(C.B(points(r[2,:-1],z[2,:-1],p[:-1])))
    M=basis(io*beta[2,:-1],8)
    weights=np.sqrt(np.diff(beta[2]))
    fit=M@np.linalg.lstsq(M*weights[:,None],b*weights,rcond=None)[0]
    err=norm(weights*(b-fit))/norm(weights*b)
    return dict(seed=seed,fqs=err,cv=max(cv),iota=io)

def perturbations():
    names_mc=PRIMARY+('baseline_two_stage_16coil',)
    jobs=[(n,s) for n in names_mc for s in (.002,.005,.01)]
    rows=[]
    with Pool(5) as pool:
        for n,s in jobs:
            samples=pool.map(perturb,[(n,s,k) for k in range(12)],chunksize=1)
            ok=[v for v in samples if 'failure' not in v]
            good=sum(int(v['fqs']<.01 and v['cv']<.005) for v in ok)
            row=dict(name=n,sigma=s,passed=good,confined=len(ok),samples=12,
                     fqs_median=np.median([v['fqs'] for v in ok]),draws=samples)
            print(n,s,good,row['fqs_median'],flush=True)
            rows.append(row)
            write(ROOT/'r2_displacements.json',rows)

def containment(sections,axis):
    # Test all sampled polygons, including concave ones. Each inner polygon
    # must have one vertex inside the next, with no edge intersections.
    def crossed(a,b,self_pair=False):
        D=np.roll(a,-1,axis=0)-a
        E=np.roll(b,-1,axis=0)-b
        cross=lambda x,y:x[...,0]*y[...,1]-x[...,1]*y[...,0]
        delta=b[None]-a[:,None]
        h=cross(D[:,None],E[None])
        u=cross(delta,E[None])
        v=cross(delta,D[:,None])
        good=(u*(h-u)>0)&(v*(h-v)>0)
        if self_pair:
            i=np.arange(len(a))
            good[i,i]=False
            good[i,(i+1)%len(a)]=False
            good[i,(i-1)%len(a)]=False
        return bool(good.any())
    for j,c in enumerate(sections):
        if crossed(c,c,True) or (j and crossed(sections[j-1],c)):
            return False
        off=c-(sections[j-1,0] if j else axis)
        a=off[:,:,0]+1j*off[:,:,1]
        winding=np.sum(np.angle(np.roll(a,-1,axis=0)/a),axis=0)/TAU
        if abs(winding+1).max()>1e-7:
            return False
    return True

def complete(name,folder):
    info=first_pass(name,folder)
    with np.load(Path(folder)/(name+'.npz')) as d:
        info['nested_polygons']=containment(d['sections'],d['axis'])
    info.update(engineering_job(name,folder))
    f=np.r_[0.,[v['flux'] for v in info['lines']]]
    vp=np.r_[info['Vprime_axis'],[v['Vprime'] for v in info['lines']]]
    info['dVprime_dFlux']=(np.diff(vp)/np.diff(f)).tolist()
    require(info['quadrature_rel_err']<3e-8 and info['bend_min']>=TAU-1e-8 and
            info['max_abs_link']<.01 and abs(info['G_measured']/info['G_Tm']-1)<1e-7,'field checks')
    require(np.all(np.diff(f)>0) and np.all(np.diff(vp)<0),'flux order or well')
    require(max(abs(x) for k,x in info['force_convergence'].items() if k!='soft_sampled')<.002,'force check')
    return info

def audit(folder):
    with Pool(7) as pool:
        rows=pool.starmap(complete,[(n,folder) for n in names()])
    write(ROOT/'r2_audit.json',rows)
    return rows

if __name__=='__main__':
    import tempfile
    if '--trials' in sys.argv:
        trials()
    elif '--displacements' in sys.argv:
        perturbations()
    elif len(sys.argv)>1:
        dest=Path(sys.argv[1])
        dest.mkdir(exist_ok=True)
        audit(dest)
    else:
        with tempfile.TemporaryDirectory() as temp:
            audit(temp)
