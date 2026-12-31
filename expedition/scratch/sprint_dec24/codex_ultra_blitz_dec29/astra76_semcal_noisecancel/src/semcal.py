"""Nine semantic coordinates and deterministic multinomial logit. No corpus or fixture access."""
from fractions import Fraction
import numpy as np
from archive76 import need
import det_graph as d

NAMES = ("write","retract","nonbinding","assert","nonbind","revoke",
         "delta_assert","delta_nonbind","delta_revoke")
D = len(NAMES)
BASE = D-3
GRID = ("0.01","0.1","1","10","100","1000")


def budget(dim=D):
    need(type(dim) is int and dim > 0, "dimension")
    count = 3 * (dim + 1)
    need(count <= 48, "parameter cap")
    return dict(scalars=count, bytes=4*count)


def features(raw,framed):
    # First three rows are A/B/C in cyclic letter order. Other rows are Yes/No.
    need(len(raw)==(9 if framed else 6) and all(len(x)==3 for x in raw[:3])
         and all(len(x)==2 for x in raw[3:]),"semantic rows")
    z = d.cyclic([tuple(map(Fraction,row)) for row in raw[:3]])
    y = np.asarray(raw[3:],dtype=np.float32)
    q = y[:,0] - y[:,1]
    delta = q[:3] - q[3:] if framed else np.zeros(3,dtype=np.float32)
    out = np.concatenate((np.array(z,dtype=np.float32),q[:3],delta))
    need(out.shape==(D,) and np.isfinite(out).all(),"feature domain")
    return out


def validate(w,dim):
    need(dim in (BASE,D) and w.shape==(3,dim+1) and w.dtype==np.float32
         and w.nbytes==budget(dim)["bytes"] and np.isfinite(w).all(),"head")
    w.setflags(write=False)
    return w


def predict(x,w):
    dim = w.shape[1]-1
    validate(w,dim)
    need(x.ndim==2 and x.dtype==np.float32 and x.shape[1]>=dim,"features")
    return x[:,:dim] @ w[:,:-1].T + w[:,-1]


def likelihood(scores,labels):
    shifted = scores-scores.max(axis=1,keepdims=True)
    exp = np.exp(shifted)
    sums = exp.sum(axis=1,keepdims=True)
    nll = (np.log(sums[:,0])-shifted[np.arange(len(labels)),labels]).sum()
    return float(nll),exp/sums


def solve(x,labels,lam):
    """Damped Newton with an orthonormal basis fixing the common-logit gauge."""
    a = np.column_stack((x,np.ones(len(x)))).astype(np.float64)
    target = np.eye(3)[labels]
    basis = np.array([[1,-1,0],[1,1,-2]],dtype=np.float64)/np.sqrt([[2],[6]])
    size = a.shape[1]
    b = np.zeros((2,size))
    penalty = np.full(size,lam,dtype=np.float64)
    penalty[-1] = 0
    def objective(coef):
        loss,p = likelihood(a @ (basis.T @ coef).T,labels)
        return loss + 0.5*np.sum(penalty*coef**2),p

    for step in range(80):
        loss,p = objective(b)
        w = basis.T @ b
        g = (p-target).T @ a + w*penalty
        err = float(np.max(np.abs(g)))
        if err < 1e-7:
            return validate(w.astype(np.float32),size-1),dict(steps=step,gradient_inf=err,objective=float(loss))
        mu = p @ basis.T
        blocks = []
        for i in range(2):
            row = []
            for j in range(2):
                cov = p @ (basis[i]*basis[j]) - mu[:,i]*mu[:,j]
                block = (a.T*cov) @ a
                if i==j:
                    block += np.diag(penalty)
                row.append(block)
            blocks.append(row)
        grad = (basis @ g).ravel()
        direction = np.linalg.solve(np.block(blocks),grad)
        decrease = float(grad @ direction)
        need(decrease>0,"Newton descent")
        for k in range(50):
            scale = 2.0**-k
            candidate = b - scale*direction.reshape(b.shape)
            if objective(candidate)[0] <= loss - 1e-4*scale*decrease + 1e-12*max(1,loss):
                b = candidate
                break
        else:
            raise ValueError("line search")
    raise ValueError("convergence")


def select(records):
    return min(range(len(records)),key=lambda j:(records[j]["val_nll"],-float(records[j]["l2"])))


def fit(x,labels,v,targets,dim):
    for a,b in ((x,labels),(v,targets)):
        need(a.shape==(len(b),D) and a.dtype==np.float32 and np.isfinite(a).all()
             and set(b)=={0,1,2} and dim in (BASE,D),"samples")
    records,heads = [],[]
    for lam in GRID:
        w,record = solve(x[:,:dim],labels,float(lam))
        scores = predict(v,w)
        nll = likelihood(scores.astype(np.float64),targets)[0]/len(v)
        record.update(l2=lam,val_nll=nll,val_correct=int((scores.argmax(1)==targets).sum()))
        records.append(record)
        heads.append(w)
    j = select(records)
    return heads[j],dict(grid=records,chosen=GRID[j],columns=list(NAMES[:dim]),**budget(dim))
