"""Autonomous reduced rollouts. Row-vector convention."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from paired import N, np, require, contrast, holm, tests, emit
from fractions import Fraction as F

def kl(p,q):
    return (p*np.log(p/q)).sum(-1)

def finite():
    rng = np.random.default_rng(42109)
    x = rng.dirichlet(np.ones(16),256)
    def pi(x,d):
        return x.reshape(len(x),-1,d).sum(-1)
    def lift(x,d):
        return np.repeat(x/d,d,axis=1)
    p,q = lift(pi(x,2),2),lift(pi(x,4),4)
    err = abs(kl(x,q)-kl(x,p)-kl(p,q)).max()
    out = {}
    for name in ['permutation','stochastic']:
        T = np.eye(16)[rng.permutation(16)] if name=='permutation' else rng.dirichlet(np.ones(16),16)
        macro = pi(lift(np.eye(4),4)@T,4)
        delta = pi(x@T,4)-pi(x,4)@macro
        ratio = abs(delta).sum(1)/np.sqrt(2*kl(x,q))
        require(ratio.max()<=1 and np.max(abs(delta-pi((x-q)@T,4)))<1e-12,'defect')
        out[name]=[ratio.min(),ratio.mean(),ratio.max()]
    # Rational nested-block check: KL as formal coefficients of prime logs.
    def formal(a,b):
        result = {}
        for v,w in zip(a,b):
            f = v/w
            for n,s in [(f.numerator,1),(f.denominator,-1)]:
                i=2
                while n>1:
                    if n%i:
                        i+=1
                    else:
                        result[i]=result.get(i,0)+s*v
                        n//=i
        return result
    v = [F(i,36) for i in range(1,9)]
    a,b = [[sum(v[j//d*d:j//d*d+d])/d for j in range(8)] for d in [2,4]]
    l,m,n = formal(v,b),formal(v,a),formal(a,b)
    require(all(l.get(i,0)==m.get(i,0)+n.get(i,0) for i in l.keys()|m.keys()|n.keys()),'formal logs')
    sharp=[]
    for e in [.5,.1,.01,.001]:
        law = np.array([[(1+e)/4,(1-e)/4]*2])
        defect = abs(pi(law[:,[0,2,1,3]],2)-.5).sum()
        sharp.append([e,defect/np.sqrt(2*kl(law,np.full_like(law,.25))[0])])
    require(err<1e-12 and .999999<sharp[-1][1]<=1,'sharp limit')
    return dict(pythagoras_max=err,formal_prime_logs=True,ratios=out,sharp=sharp)

def check_memory():
    rng=np.random.default_rng(12)
    U=rng.normal(size=(8,8))/4
    P=np.kron(np.eye(4),np.ones((2,2))/2)
    Q=np.eye(8)-P
    power=np.linalg.matrix_power
    errors=[]
    for t in range(17):
        pred=sum(P@U@power(Q@U,s)@P@power(U,t-s) for s in range(t+1))
        tail=P@U@power(Q@U,t)@Q
        errors.append(abs(P@power(U,t+1)-pred-tail).max())
    require(max(errors)<1e-12,'initial residual')
    return max(errors)

H=np.ones((1,1))
for _ in range(6):
    H=np.kron(H,[[1.,1.],[1.,-1.]])/np.sqrt(2)
H=np.rint(H*8)/8
require(np.array_equal(H@H.T,np.eye(64)),'orthogonal H64')
lut=np.array([-1,-.73,-.54,-.40,-.29,-.19,-.10,0,.08,.16,.25,.35,.47,.61,.78,1])
def pack(y,name):
    if name=='fp':
        return y.copy()
    rotated=name.startswith('H')
    z=y@H if rotated else y
    scale=np.maximum(abs(z).max(-1,keepdims=True),1e-12).astype(np.float32)
    z=z/scale
    wide=name.endswith('12')
    levels=4095 if wide else 15
    ids=(np.searchsorted((lut[:-1]+lut[1:])/2,z) if name.endswith('lut')
         else np.rint((z+1)*levels/2).clip(0,levels)).astype(np.uint16)
    a,b=ids[...,::2],ids[...,1::2]
    payload=np.concatenate([a,b,(a>>8)+((b>>8)<<4)],axis=-1) if wide else a+(b<<4)
    return payload.astype(np.uint8),scale

def unpack(data,name):
    if name=='fp':
        return data
    payload,scale=data
    wide=name.endswith('12')
    if wide:
        lo,hi,top=np.split(payload.astype(np.uint16),3,axis=-1)
        a,b=lo+((top&15)<<8),hi+((top>>4)<<8)
    else:
        a,b=payload&15,payload>>4
    ids=np.stack([a,b],axis=-1).reshape(*a.shape[:-1],64)
    z=(lut[ids] if name.endswith('lut') else 2.*ids/(4095 if wide else 15)-1)*scale
    return z@H.T if name.startswith('H') else z

def logsoft(x):
    y=x-x.max(-1,keepdims=True)
    return y-np.log(np.exp(y).sum(-1,keepdims=True))

probe={}
def run(view,nonlinear,r):
    # Shared across seeds, train and test are independent sets of trajectories.
    angle=np.linspace(.08,.36,32)
    if view=='avg':
        angle=angle[::-1]
    R=np.zeros((64,64))
    for i,t in enumerate(angle):
        R[2*i:2*i+2,2*i:2*i+2]=[[np.cos(t),np.sin(t)],[-np.sin(t),np.cos(t)]]
    c=np.repeat(np.linspace(.01,.16,32),2)
    def A(y):
        return (.86*y+nonlinear*.025*np.tanh(y))@R
    def C(y):
        return .4*(y+nonlinear*.08*np.tanh(y))@R
    def B(z):
        return (-c/.4*z)@R
    def D(z):
        return r*(z@R)
    def start(seed,count):
        rng=np.random.default_rng(seed)
        y=rng.normal(size=(count,64))
        y[:,::13]*=3
        z=.12*rng.normal(size=y.shape)
        if view=='avg':
            left,right=(y+z)/np.sqrt(2),(y-z)/np.sqrt(2)
            return (left+right)/np.sqrt(2),(left-right)/np.sqrt(2)
        return y,z
    def truth(y,z):
        ys=[y]
        for _ in range(16):
            y,z=A(y)+B(z),C(y)+D(z)
            ys.append(y)
        return np.stack(ys)
    target=truth(*[np.vstack(t) for t in zip(*(start(43000+i,8) for i in range(N)))])
    fit=truth(*start(42100,96))
    perm=np.random.default_rng(422).permutation(64)
    logp=logsoft(target[1:])
    p=np.exp(logp)
    prefix=f'{view}/{nonlinear}/{r}/'
    if view=='rank' and r==.2:
        # Post-registration check: replace the known lag by a calibrated map.
        # Remove the entire hidden system as a rounding-only negative control.
        def bare(y):
            seq=[y]
            for _ in range(16):
                seq.append(A(seq[-1]))
            return np.stack(seq)
        for label,train,ref in [('hidden',fit,target),('round',bare(fit[0]),bare(target[0]))]:
            name='Hlut'
            q=unpack(pack(train,name),name)
            response=(train[2:]-A(q[1:-1])).reshape(-1,64)
            def ridge(y):
                u=y.reshape(-1,64)
                gram=u.T@u
                return np.linalg.solve(gram+.01*np.trace(gram)/64*np.eye(64),u.T@response)
            lag,current=ridge(q[:-2]),ridge(q[1:-1])
            history=[pack(np.repeat(ref[0][None],4,axis=0),name)]*2
            mse,div=np.zeros((2,4,N))
            for t in range(16):
                now=unpack(history[0],name)
                pred=A(now)
                if t:
                    prev=unpack(history[1],name)
                    pred[1]+=prev[1]@lag
                    pred[2]+=now[2]@current
                    pred[3]+=prev[3][:,perm]@lag
                history=[pack(pred,name),history[0]]
                out=unpack(history[0],name)
                mse+=((out-ref[t+1])**2).reshape(4,N,-1).mean(-1)/16
                lp=logsoft(ref[t+1])
                div+=(np.exp(lp)*(lp-logsoft(out))).sum(-1).reshape(4,N,8).mean(-1)/16
            probe[f'{label}/{nonlinear}']=dict(mse=mse.tolist(),kl=div.tolist())

    for name in ['fp','raw4','H4','rawlut','Hlut','raw12','H12']:
        single=name.endswith('12')
        cal=A(unpack(pack(fit[:-1],name),name))
        gain=(cal*fit[1:]).sum()/(cal**2).sum()
        arms=['Markov-0','Naive-Gain','MZ-1','MZ-2','MZ-Null'][:2 if single else 5]
        y=np.repeat(target[0][None],len(arms),axis=0)
        buf=[pack(y,name) for _ in range(1 if single else 3)]
        size=sum(v.nbytes if name=="fp" else sum(t.nbytes for t in v) for v in buf)//(len(arms)*N*8)
        require(size==(1536 if name=="fp" else 100 if single else 108),"state bytes")
        sse=np.zeros((len(arms),N,8))
        div=np.zeros_like(sse)
        for i in range(16):
            pred=A(unpack(buf[0],name))
            pred[1]*=gain
            if not single and i>=1:
                lag=unpack(buf[1],name)[2:].copy()
                lag[2]=lag[2][:,perm]
                pred[2:]+=B(C(lag))
                if i>=2:
                    pred[3]+=B(D(C(unpack(buf[2],name)[3])))
            buf=[pack(pred,name)]+buf[:-1]
            y=unpack(buf[0],name)
            sse+=((y-target[i+1])**2).mean(-1).reshape(sse.shape)
            div+=(p[i]*(logp[i]-logsoft(y))).sum(-1).reshape(div.shape)
        key=prefix+name
        record[key]=dict(gain=gain,state_bytes=size)
        for metric,loss in [('mse',sse),('kl',div)]:
            x=loss.mean(-1)/16
            record[key][metric]=dict(zip(arms,x.tolist()))
            if not single:
                for j in [0,1,4]:
                    contrast(key+'/'+metric+'/'+arms[j],x[2],x[j])

record={}
for view in ['rank','avg']:
    for nonlinear in [0,1]:
        for r in [0.,.2,.4,.6,.8,.95]:
            run(view,nonlinear,r)
holm()
passed={}
for name in ['fp','raw4','H4','rawlut','Hlut']:
    passed[name]={str(r):all(v['passed'] for k,v in tests.items() if k.split('/')[2:4]==[str(r),name])
                  for r in [0.,.2,.4,.6,.8,.95]}
require(len(tests)==720,'family size')
primary=tests.copy()
tests.clear()
for tag,result in probe.items():
    for metric,loss in result.items():
        x=np.array(loss)
        for j in [0,2,3]:
            contrast(f'{tag}/{metric}/{j}',x[1],x[j])
holm()
emit(finite=finite(),memory_error=check_memory(),losses=record,tests=primary,passed=passed,
     probe=probe,exploratory=tests)
