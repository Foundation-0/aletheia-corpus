"""Independent arithmetic checks for the semantic features and the convex fit."""
import numpy as np
from archive76 import need
from fractions import Fraction as Q


def channels(w):
    raw = [[7,1,4],[2,8,2],[3,3,9],[2,1],[8,2],[-1,5],[4,1],[3,5],[1,3]]
    expected = np.array([0,0,0,1,6,-6,-2,8,-4],np.float32)
    # Independent class sums: 7+8+9, 1+2+3, 4+2+3; subtract row means 4+4+5.
    expected[:3] = [float(Q(z,3)) for z in (11,-7,-4)]
    x = w.features(raw,True)
    need(np.array_equal(x[:3],expected[:3]),"orbit logits")
    need(np.array_equal(x[3:6],expected[3:6]),"binary contrast")
    need(np.array_equal(x[6:],expected[6:]),"context contrast")
    bare = w.features(raw[:6],False)
    need(np.array_equal(bare[:6],x[:6]) and not bare[6:].any(),"empty context")
    for j in range(3):
        shifted = np.array([v for v in raw[3:]])
        shifted[[j,j+3],0] += 19
        out = w.features(raw[:3]+shifted.tolist(),True)
        need(np.array_equal(out[6:],x[6:]),"additive nuisance")
    for test in (raw[:6],raw[:8],raw+[raw[-1]],raw[:3]+[[2]]+raw[4:]):
        try:
            w.features(test,True)
        except ValueError as e:
            need(str(e)=="semantic rows","arity check")
            continue
        raise ValueError("arity check")
    return 11


def convex(w):
    # Verify stationarity in the full 3 x (K+1) parameterization after FP32 export.
    rng = np.random.default_rng(76)
    x = rng.normal(size=(45,9)).astype(np.float32)
    labels = [0]*20+[1]*15+[2]*10
    for k in (6,9):
        head,record = w.solve(x[:,:k],labels,2.0)
        need(head.shape==(3,k+1) and not head.flags.writeable and head.dtype==np.float32,"immutable head")
        a = np.column_stack((x[:,:k],np.ones(len(x))))
        z = a @ head.T
        need(np.allclose(w.predict(x,head),z,atol=1e-6),"prediction")
        p = np.exp(z)/np.exp(z).sum(axis=1,keepdims=True)
        grad = (p-np.eye(3)[labels]).T @ a
        grad[:,:-1] += 2*head[:,:-1]
        nll = -np.log(p[np.arange(len(x)),labels]).sum()+np.sum(head[:,:-1].astype(np.float64)**2)
        need(np.max(abs(grad))<2e-6 and abs(nll-record["objective"])<1e-9,"stationarity")
        need(record["gradient_inf"]<1e-7,"precast gradient")
    records = [dict(l2=l,val_nll=t) for l,t in zip(("0.1","1","10","100"),(3,2,2,4),strict=True)]
    need(w.select(records)==2,"validation rule")
    return 11
