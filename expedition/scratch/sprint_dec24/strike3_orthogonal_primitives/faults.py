from common import *
import scope, learned, bayes, equilibrium as eq

def tests():
    proof=[]
    def detect(fault,good,bad,limit):
        assert math.isfinite(good) and good<=limit<bad
        proof.append(dict(fault=fault,clean=good,mutant=bad,limit=limit))
    setup(17)
    r=bayes.deck(17,True)
    ref=301358130342982
    detect("drop median cut",abs(bayes.enumerate_policy(r)[0]-ref),
           abs(bayes.enumerate_policy(np.delete(r,14,0))[0]-ref),0)
    data=(t.arange(31,device=D),t.zeros(31,10,device=D,dtype=t.long),
        t.zeros(31,40,10,device=D,dtype=t.long),t.zeros(31,10,device=D,dtype=t.long))
    rows=t.tensor(r,device=D,dtype=t.double)
    first=lambda pol:int((bayes.run(rows,data,pol)[1][:,0]!=24).sum())
    detect('world objective swapped in',first('answer'),first('world'),0)
    raw,maps=scope.recover(17)
    x,y=scope.traces(raw,17,64,True,32)
    table=t.tensor(scope.pack(np.vstack((maps,maps.argsort(1)))),device=D)
    ref=t.arange(5,device=D).expand(32,-1)
    def mismatch(tab):
        actions=scope.pair(x,tab).int()
        g=ref
        out=[]
        shift=3*t.arange(5,device=D)
        for a in actions.T:
            g=((a[:,None]>>shift)&7).gather(1,g)
            out.append((g*(1<<shift)).sum(1))
        return int((t.stack(out,1)!=y).sum())
    detect('repeat instead of inverse',mismatch(table),mismatch(table[:8].repeat(2)),0)
    frame=learned.Frames(8,16).to(D)
    R=frame.rotations()
    g=learned.scan(R[:2].unsqueeze(0))[0,-1]
    err=lambda x:float(x.detach().abs().max())
    detect('reverse product',err(g-R[1]@R[0]),err(g-R[0]@R[1]),1e-5)
    orth=lambda x:err(x.mT@x-frame.eye)
    detect('rescale Cayley',orth(g),orth(1.01*g),1e-5)
    detect('wrong closing type',int(not learned.valid([0,1,5,4])),int(not learned.valid([0,1,4,5])),0)
    c=eq.checks()
    detect('negative IFT',c['grad_error'],c['wrong_sign_error'],1e-5)
    detect('forward skew step',c['safe64'],c['naive64'],1.)
    case=eq.family(24,32)
    target=case[1].scatter(1,case[2],case[1])
    bad=target.clone()
    bad[:,1]*=-1
    detect('one wrong SAT literal',32-eq.solved(target,case),32-eq.solved(bad,case),0)
    return proof
if __name__=='__main__': print(tests())
