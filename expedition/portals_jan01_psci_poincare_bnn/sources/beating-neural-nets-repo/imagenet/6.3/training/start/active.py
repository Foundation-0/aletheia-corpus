"""Accumulate changing sets of difficult negatives as covariance constraints.

All rounds solve a fresh small Woodbury system against the same full covariance.
Only its final direction is used to classify. No iterative optimization of weights.
"""
from stat_profile import *
from ingest import dataset

class Scatter:
    def __init__(self,cache,mu,y,cnt,U,S,w0,beta=.65):
        self.cache,self.mu,self.y,self.cnt=cache,mu,y,cnt
        self.U,self.S,self.w0,self.beta=U,S,w0,beta
        self.pos=[];self.neg=[];self.phi=[]
    def insert(self,z,knots=(2,8),degree=3,addpos=True,center=1.,use_rms=True):
        y=self.y
        own=z.gather(1,y[:,None]).flatten()
        val,idx=rivals(z,y,knots[-1])
        # Orthogonal positive directions. In later rounds retain only the
        # fresh variation of own response within class.
        pos=[]
        if not self.phi:
            u=normal(own,y)
            pos.append(u)
            for j in range(2,degree+1):pos.append(normal(u**j,y,prior=pos))
        elif addpos:
            pos.append(normal(own,y,prior=self.phi))
        self.phi.extend(pos)
        hs=[hard_measure(idx,val,k,offset=off) for k,off in zip(knots,(0,)+knots)]
        p=t.stack(pos,1) if pos else z.new_empty(len(z),0)
        h=total(grouped,self.cache,self.mu,p,hs)
        for k,(j,a) in enumerate(hs):
            if center:
                sl=slice((k+len(pos))*1000,(k+len(pos)+1)*1000)
                m=mean_part(j,a,y,self.cnt)
                h[:,sl].addmm_(self.S,m,alpha=-center)
        Q=list(h.split(1000,1))
        V=[correction(self.U,r,self.w0,self.S,self.cnt,self.beta) for r in Q]
        self.pos.extend(zip(Q[:len(pos)],V[:len(pos)]))
        self.neg.append(list(zip(Q[len(pos):],V[len(pos):])))
        log('expanded',len(self.pos),len(self.neg),knots)
        return idx
    def solve(self,weights,gamma=150.,keep=None):
        groups=self.pos if keep is None else self.pos[:keep]
        terms=list(groups)
        reg=[gamma]*len(terms)
        for s,stratum in zip(weights,self.neg):
            for scale,pair_ in zip(s,stratum):
                if scale>0:
                    terms.append(pair_)
                    reg.append(scale)
        Q,V=zip(*terms)
        return constrained(self.w0,Q,V,reg)[0]
    def response(self,w):
        return allscore(self.cache,self.mu,[w])[:,0]

def adaptive(cache,mu,y,cnt,U,S,w0,q):
    H=Scatter(cache,mu,y,cnt,U,S,w0)
    ref=np.load('pair_twotier1x10.npz')['after']
    scores=H.response(w0)
    prev=None
    for j in range(4):
        idx=H.insert(scores)
        del scores
        if prev is not None:
            log("still in first two",float(((idx[:,:2,None]==prev[:,None,:2]).any(2)).float().mean()))
        prev=idx
        r=j+1
        designs={}
        designs['add']=H.solve([(10.,4.)]*r)
        if j:
            designs['avg']=H.solve([(10./r,4./r)]*r)
            designs['part']=H.solve([(10./r**.5,4./r**.5)]*r)
            designs['recent']=H.solve([(0,0)]*j+[(10.,4.)])
            designs['nosplit']=H.solve([(10./r**.5,4./r**.5)]*r,keep=3)
            designs['onlypos']=H.solve([])
        else:
            designs['tight']=H.solve([(15.,6.)])
            designs['light']=H.solve([(6.,2.4)])
        log("designs",r)
        key='part' if j else 'add'
        for u in range(0,len(designs),3):
            group=list(designs.items())[u:u+3]
            z=allscore(cache,mu,[v for k,v in group])
            for g,(name,w) in enumerate(group):
                x=z[:,g].contiguous()
                if name==key:scores=x
                sd=radius(x,y)
                devz=mult(q,w.half())
                a=predict(x,sd,y,devz)
                tag="act"+str(r)+name
                pair(tag,ref,a)
                if name==key:
                    pair(tag+'raw',ref,devz)
                    pair(tag+'std',ref,devz/sd)
                    pair(tag+'nocal',ref,devz/sd**1.75)
                    pair(tag+'gain',ref,predict(x,sd,y,devz,1.0))
                    W,(_,mag)=pack(w,U)
                    s=H.response(W)
                    pair(tag+'2bit',ref,predict(s,sd,y,mult(q,W)))
                    t.save((sd.cpu(),mult(q,W).cpu()),tag+"matrix.pt")
                    s.cpu().numpy().tofile(tag+"fit.f32")
                    del s,W
                del x
            del z
        del designs,group
        log('finished',r,t.cuda.max_memory_allocated()/1.e9)
if __name__=='__main__':
    ca,mu,y,cnt,q=dataset()
    log('ready')
    U,S,w0=system(ca,mu,cnt,load="axis")
    adaptive(ca,mu,y,cnt,U,S,w0,q)
