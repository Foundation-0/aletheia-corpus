"""Fit midpoint generators. Every inference arm uses one dense 16 by 16 map."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from paired import N, np, require, contrast, holm, tests, emit

I=np.eye(16)
phase=np.arange(16)%4<2
arms=['GENERIC-Exact','Pure-M','Pure-L','Unconstrained-LM','Null-Shuffle','Dense-256','FreeTile-16']
def skew(i,j):
    return np.outer(I[i],I[j])-np.outer(I[j],I[i])
def diag(i):
    return np.outer(I[i],I[i])
def family(name):
    out=[]
    for i in range(0,16,4):
        J,K=skew(i,i+1),skew(i+2,i+3)
        a,b,c,d=[diag(i+j) for j in range(4)]
        if name=='Pure-M':
            out.extend([-a,-b,-c,-d])
        elif name=='Pure-L':
            out.extend([J,K,skew(i,i+2),skew(i+1,i+3)])
        elif name=='Unconstrained-LM':
            out.extend([J,a+b,-c-d,K])
        else:
            out.extend([J,-c,-d,-np.outer(I[i+2]+I[i+3],I[i+2]+I[i+3])])
    basis=np.stack(out)
    require(np.linalg.matrix_rank(basis.reshape(16,-1))==16,'parameter count')
    return basis

def cayley(a):
    return np.linalg.solve(I-a/2,I+a/2)

def fit(x,y,rng,task):
    mid=(x+y)/2
    delta=y-x
    matrices={}
    for name in arms[:4]:
        basis=family(name)
        features=(mid@basis).reshape(16,-1).T
        coeff=np.linalg.lstsq(features,delta.ravel(),rcond=None)[0]
        g=np.einsum('i,ijk->jk',coeff,basis)
        if name in ['GENERIC-Exact','Pure-M']:
            eig,v=np.linalg.eigh((g+g.T)/2)
            g=(g-g.T)/2+(v@np.diag(eig.clip(max=0))@v.T)
            require(np.max(np.linalg.eigvalsh(g+g.T))<1e-12,'PSD')
        if name=='GENERIC-Exact':
            require(np.max(abs((g-g.T)[:,~phase]))<1e-12 and
                    np.max(abs((g+g.T)[:,phase]))<1e-12,'degeneracy')
        matrices[name]=cayley(g)
    order=rng.permutation(16)
    matrices['Null-Shuffle']=matrices['GENERIC-Exact'][order][:,order]
    matrices['Dense-256','FreeTile-16']=cayley(np.linalg.lstsq(mid,delta,rcond=None)[0])
    # Exploratory matched strong control: give the fit exact relative
    # frequencies and damping. Every entry of a shared 4x4 is independent.
    rates=np.array([[w,w,d,d] for w,d in zip(2*np.tan(angles_for(task)/2),.65+.2*np.arange(4))])
    rates/=rates[0]
    b=np.linalg.lstsq((mid.reshape(-1,4,4)*rates).reshape(-1,4),delta.reshape(-1,4),rcond=None)[0]
    matrices['FreeTile-16']=cayley(np.diag(rates.ravel())@np.kron(np.eye(4),b))
    return np.stack(list(matrices.values()))

def angles_for(task):
    return np.array([.14,.29,.45,.62]) if task=='A' else 2*np.pi/np.array([8,12,16,24])

def system(task):
    angles=angles_for(task)
    a=np.zeros_like(I)
    for j,w in enumerate(angles):
        i=4*j
        a+=2*np.tan(w/2)*skew(i,i+1)-(.65+.2*j)*(diag(i+2)+diag(i+3))
    return cayley(a)

def initial(rng,n,task):
    x=rng.normal(size=(n,16))
    phi=rng.random((n,4))*2*np.pi
    x[:,::4],x[:,1::4]=np.cos(phi),np.sin(phi)
    if task=='B':
        x[:n//2,phase]=0
    return x

def fit_data(rng,T,task):
    y=initial(rng,12,task)
    xlist=[]
    for _ in range(16):
        xlist.append(y)
        y=y@T
    x=np.vstack(xlist)
    return x,x@T+.075*rng.normal(size=x.shape)

def energy(x):
    return (x[...,phase]**2).sum(-1)/2
def entropy(x):
    return -(x[...,~phase]**2).sum(-1)/2

def evaluate(rng,T,F,task,length):
    n=64
    x=initial(rng,n,task)
    y=np.broadcast_to(x,(len(F),n,16)).copy()
    errors=[]
    differences=[]
    for i in range(length):
        if length>16:
            disturbance=rng.normal(size=x.shape)*(~phase)*(.08 if i!=length//2 else 2.)
            x=x+disturbance
            y=y+disturbance
        x=x@T
        prev=y
        y=y@F
        errors.append(((y-x)**2).mean((1,2)))
        differences.append(((y-prev)**2).sum(-1))
    metrics={'mse':np.mean(errors,axis=0)}
    if length>16:
        metrics['shock']=np.mean(errors[length//2:length//2+8],axis=0)
    if task=='B':
        label=np.arange(n)>=n//2
        pred=np.mean(differences[-4:],axis=0)>.25
        metrics['accuracy']=(pred==label).mean(1)
    return metrics

def diagnostics(rng,F):
    z=initial(rng,32,'A')
    e=energy(z)
    x=np.broadcast_to(z,(len(F),*z.shape))
    drift=np.zeros(len(F))
    drop=np.zeros(len(F))
    for _ in range(128):
        y=x@F
        drift=np.maximum(drift,abs(energy(y)-e).max(1)/2)
        drop=np.maximum(drop,(entropy(x)-entropy(y)).max(1))
        x=y
    require(max(drift[0],drop[0])<1e-10,'structure')
    impulse=z*(~phase)
    reject=((impulse@np.linalg.matrix_power(F,8))**2).sum((1,2))/(impulse**2).sum()
    require(abs(reject[2]-1)<1e-10,'pure skew norm')
    return dict(drift=drift,Sdrop=drop,remaining8=reject,
                spectral_radius=np.max(abs(np.linalg.eigvals(F)),axis=1))

record={}
def save(key,metrics):
    for metric,value in metrics.items():
        record.setdefault(key+'/'+metric,[]).append(value.tolist())
for task in 'AB':
    T=system(task)
    if task=='B':
        require(abs(np.linalg.matrix_power(T,48)[phase]-I[phase]).max()<1e-12,'period')
    for seed in range(N):
        train,test,shuffle=[np.random.default_rng(s) for s in np.random.SeedSequence(52100+seed).spawn(3)]
        x,y=fit_data(train,T,task)
        F=fit(x,y,shuffle,task)
        save(task+'/free',diagnostics(test,F))
        for length in [16,64,128]:
            save(task+'/'+str(length),evaluate(test,T,F,task,length))
        # noiseless training ablation: when expressible, unconstrained exact fits can tie
        oracle=fit(x,x@T,shuffle,task)
        save(task+'/oracle',evaluate(test,T,oracle,task,128))
for task in 'AB':
    for length in [64,128]:
        for metric in ['mse','shock']:
            key=f'{task}/{length}/{metric}'
            values=np.array(record[key])
            for j in range(1,5):
                contrast(key+'/'+arms[j],values[:,0],values[:,j])
holm()
require(len(tests)==32,'family size')
primary=tests.copy()
tests.clear()
for task in 'AB':
    for length in [64,128]:
        for metric in ['mse','shock']:
            key=f'{task}/{length}/{metric}'
            values=np.array(record[key])
            contrast(key+'/FreeTile-16',values[:,0],values[:,6])
holm()
emit(arms=arms,results=record,tests=primary,exploratory=tests,passed=all(t['passed'] for t in primary.values()))
