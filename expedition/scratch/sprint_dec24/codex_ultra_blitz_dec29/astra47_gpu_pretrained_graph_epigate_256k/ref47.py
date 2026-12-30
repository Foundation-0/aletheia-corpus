from cuts47 import *
from analysis47 import pointer
from ledger47 import *
from collections import Counter
def vectors(f,n):
    return list(struct.iter_unpack('<%df'%n,Path(f).read_bytes()))
def network(weights,shapes):
    pos=0;layers=[]
    for d,h,bias,transpose in shapes:
        arr=weights[pos:pos+d*h];pos+=d*h
        mat=[arr[j::h] if transpose else arr[j*d:j*d+d] for j in range(h)]
        b=weights[pos:pos+h] if bias else [0]*h;pos+=bias*h
        layers.append((mat,b))
    check(pos==len(weights),'weights shape')
    return layers
def affine(x,p):return [math.sumprod(x,w)+u for w,u in zip(*p)]
def relu(x):return [max(u,0) for u in x]
def tagger(x,net):
    proj=[[0.]*64]*2
    for i in range(24):
        u=x[i*960:(i+1)*960];r=max(1e-12,math.hypot(*u))
        proj.append(affine([a*(31/r) for a in u],net[0]))
    proj.extend([[0.]*64]*2)
    return [v for i in range(24) for v in affine(relu(affine([z for col in zip(*proj[i:i+5]) for z in col],net[1])),net[2])]
def replay():
    cuts=[];results=[]
    for seed in SEEDS:
        root=f'raw/parity{seed}'
        pick=obj('LOCK.json')['choices']['smol'+str(seed)]
        params=vectors(root+'.weights',1);w=tuple(x for x, in params)
        layers=network(w[1920:],[(960,32,1,1),(32,3,1,1)] if pick['variant']%2 else [(960,3,1,1)])
        ptr=network(tuple(x for x, in vectors(root+'.tagger',1)),[(960,64,0,0),(320,64,1,0),(64,6,1,0)])
        px=vectors(root+'.px',960*24);data=obj(root+'.json')
        xs=vectors(root+'.features',960);logits=vectors(root+'.logits',3);tags=vectors(root+'.tags',144)
        check(len(xs)==len(logits)==len(tags)==640 and len(px)==16,'samples')
        diff=Counter();ops=Counter();maxerr=maxtag=0.
        for i,(ss,alt,n,t,sig1,sig2) in enumerate(sides(seed)):
            e1,e2=[row['events'][i] for row in data];a1,a2=[row['actions'][i] for row in data]
            da=sum(x!=y for x,y in zip(a1[:n],a2[:n],strict=True));de=sum(x!=y for x,y in zip(e1[:n],e2[:n],strict=True))
            cuts.append(dict(seed=seed,trial=i,cut=t,events=n,original=sig1,altered=sig2,operand_diffs=de,action_diffs=da,
                suffix_changes=sum(x!=y for x,y in zip(e1[n:],e2[n:],strict=True))))
            diff['prefix']+=da+de
            for j,(e,a) in enumerate([(e1,a1),(e2,a2)]):
                table=Ledger()
                for k,(ev,op) in enumerate(zip(e,a,strict=True)):
                    row=8*i+k
                    x,rs,y,s,gate=event(ev)
                    if not j:
                        v=[(u-mu)/sd for u,mu,sd in zip(xs[row],w[:960],w[960:1920],strict=True)]
                        p=affine(v,layers[0])
                        if len(layers)>1:p=affine(relu(p),layers[1])
                        maxerr=max(maxerr,max(abs(l-r) for l,r in zip(p,logits[row])))
                        dec=0 if p[0]-max(p[1:])>=pick['a'] else 2 if p[2]-p[1]>=pick['d'] else 1
                        diff['gate']+=int(gate!=dec);gate=dec
                        u=tags[row]
                        if row<len(px):
                            recomputed=tagger(px[row],ptr)
                            maxtag=max(maxtag,max(abs(l-r) for l,r in zip(u,recomputed)))
                            diff['hidden_pointer']+=int(pointer(ss[k],recomputed)!=pointer(ss[k],u))
                        z=pointer(ss[k],u) or ('',[],'')
                        diff['pointer']+=int(z!=(x,rs,y))
                        x,rs,y=z
                    slot,out=table.step(x,rs,y,s,gate)
                    diff['ledger']+=int([slot,pack(out)]!=op)
                    ops['reads' if slot==-2 else 'writes' if slot>=0 else 'deletes' if slot<=-6 else 'noop']+=1
                diff['final']+=int(table.packed().hex()!=data[j]['post'][i])
        results.append(dict(seed=seed,cuts=80,features=len(xs),hidden_pointers=len(px),gate_maxerr=maxerr,pointer_maxerr=maxtag,
            total_diffs=sum(diff.values()),**dict(diff),**dict(ops)))
    return dict(PARITY=results,CUTS=cuts)
