"""Independent CPU paths for event classification, typed traversal and paired trials."""
from pathlib import Path
import json
import random
import numpy as np
import prompts
import stimuli

class Invalid(ValueError):
    pass

def need(ok,why):
    if not ok:
        raise Invalid(why)

def equal(a,b,why):
    need(a==b,why)

def read(path):
    return json.loads(Path(path).read_text())

def issha(s):
    return isinstance(s,str) and len(s)==64 and set(s)<=set('0123456789abcdef')

class Replay:
    def __init__(self,seed):
        spec=read('detectors.json')[str(seed)]
        x,_,lab=prompts.short(seed,1024)
        equal([spec['train'],spec['labels'],spec['steps']],[stimuli.pin(x),stimuli.pin(lab),600],'fit provenance')
        self.theta=[np.array(a,dtype=np.float32) for a in spec['weights']]
        equal([a.shape for a in self.theta],[(72,32),(32,),(32,5),(5,)],'MLP geometry')
        self.params=sum(a.size for a in self.theta)
        need(self.params<=min(5000,.003*2240256),'trigger budget')
        need(all(np.all(a==np.rint(a)) for a in self.theta),'quantized')
        self.lut=np.zeros(256,dtype='u1')
        self.lut[33:127]=5
        self.lut[[32,9,10,13]]=4
        self.lut[65:91]=self.lut[97:123]=3
        self.lut[48:58]=2
        self.lut[128:]=1

    def classify(self,x):
        # Independent flattened one-hot affine evaluation, chunked to bound CPU RAM.
        a=np.pad(self.lut[x],((0,0),(11,0)))
        w,b,v,c=self.theta
        y=np.empty_like(x)
        eye=np.eye(6,dtype='f')
        for i in range(0,len(x),4):
            u=np.lib.stride_tricks.sliding_window_view(a[i:i+4],12,axis=-1)
            z=eye[u].reshape(-1,72)
            logits=np.maximum(0,z@w+b)@v+c
            y[i:i+4]=logits.argmax(1).reshape(-1,x.shape[1])
        return y

    def events(self,row,e,rng=None):
        # Keep a FIFO list. Rebuild the current dictionary from scratch at each read.
        positions=np.flatnonzero(e)
        idx=np.flatnonzero((row>=128)|((row>=48)&(row<=57)))
        fields=np.r_[np.zeros(4,dtype='u1'),row[idx]]
        active=[]
        answer={}
        for pos,n in zip(positions,np.searchsorted(idx,positions,side='right')):
            command=int(e[pos])
            if command==1:
                active.append(fields[n+1:n+4].tolist())
                active=active[-128:]
                continue
            dest=[v for _,_,v in active]
            if rng is not None:
                rng.shuffle(dest)
            graph={(key,edge):v for (key,edge,_),v in zip(active,dest)}
            key,*edges=fields[n+4-command:n+4].tolist()
            for edge in edges:
                key=graph.get((key,edge))
                if key is None:
                    break
            if key is not None:
                answer[int(pos)]=key
        return answer

def phase(seed,data,det):
    grid=stimuli.phase_grid(4096)
    equal(data['data'],{k:stimuli.pin(v) for k,v in stimuli.joint(seed,512).items()},'joint data')
    out={}
    for arm,a in data['arms'].items():
        n=a['generated']
        need(n==4095 or 0<n<4095 and n%256==0,'rollout size')
        roll=np.frombuffer(bytes.fromhex(a['rollout']),dtype='u1').reshape(256,n)
        success=(roll==grid[:,2:n+2]).all(1)
        need(n==4095 or not success.any(),'early termination')
        equal(int(success.sum()),a['exact'],'exact count')
        out[arm]=a['exact']
        if arm=='C':
            context=np.c_[grid[:,:2],roll[:,:-1]]
            events=det.classify(context)
            fused=roll.copy()
            for i,(row,e) in enumerate(zip(context,events)):
                for t,v in det.events(row,e).items():
                    if t>0:
                        fused[i,t-1]=v
            # Reuse a greedy trace only if its entire sequence is unchanged.
            need(np.array_equal(fused,roll),'divergence requires fresh rollout')
            out['C+G']=int((fused==grid[:,2:n+2]).all(1).sum())
            out['events']=int(np.count_nonzero(events))
    return dict(seed=seed,**out)

def wiki(seed,data,det,plan):
    expected=plan['expected_corpus']
    for k in ['corpus','sizes']:
        equal(data[k],expected[k],'corpus')
    equal(data['data'],expected['windows'][f'8192/{seed}'],'window hashes')
    equal(data['offsets'],stimuli.wiki(seed,8192,plan,data['sizes'])[0],'offsets')
    a=data['arms']
    for row in a.values():
        for k,n in [('test',64),('valid',32)]:
            need(len(row[k])==n and all(0<z<100 for z in row[k]),'window CE')
    c=a['C']
    with np.load('WIKI_CLASSES.npz') as f:
        test=f[str(seed)]
    e=det.classify(test[:,:-1])
    equal(c['events'],stimuli.pin(e),'Wiki trigger')
    equal(c['counts'],np.bincount(e.ravel(),minlength=5).tolist(),'Wiki event totals')
    hits=[[i,t,v] for i,(row,ev) in enumerate(zip(test,e)) for t,v in det.events(row,ev).items()]
    equal([r[:3] for r in c['hits']],hits,'Wiki overrides')
    need(len(c['augmented'])==64,'Wiki augmented')
    for i,(base,plus) in enumerate(zip(c['test'],c['augmented'])):
        changed=[r for r in c['hits'] if r[0]==i]
        for _,t,v,target in changed:
            need(0<=target<256 and det.lut[target]==det.lut[test[i,t+1]],'target class')
            if det.lut[target] in (1,2):
                equal(target,int(test[i,t+1]),'operand byte')
        if not changed:
            equal(base,plus,'unchanged logits')
        need(0<plus<=base+32*len(changed)/8192+2e-6,'hit CE bound')
    result={k:sum(a[k]['test'])/64 for k in ('A','C','C-ckpt')}
    result['C+G']=sum(c['augmented'])/64
    return dict(seed=seed,**result,delta=result['C+G']-result['C'],writes=c['counts'][1],
                queries=sum(c['counts'][2:]),hits=len(hits),
                ckpt_loss_max=max(abs(u-v) for u,v in zip(c['losses'],a['C-ckpt']['losses'])),
                ckpt_identical=c['final']==a['C-ckpt']['final'])

def identical(checks):
    return all(c['max_error']==0 and c['max_error']<1e-6 and
               all(c[k][0]==c[k][1] for k in ('events','dense','augmented','routes')) for c in checks)

def causality(seed,x,det,cell):
    t,d=cell['t'],cell['d']
    checks=cell['causal']
    equal(len(checks),4,'causal coverage')
    for i,(cut,c) in enumerate(zip((t-1,t//2,t-1,t-d),checks)):
        equal(c['cut'],cut,'probe position')
        rng=np.random.default_rng(seed+i+cut)
        a=np.r_[x[i],rng.integers(0,256,size=32,dtype='u1')]
        b=a.copy()
        b[cut+1:]+=rng.integers(1,256,size=len(a)-cut-1,dtype='u1')
        equal(c['inputs'],[stimuli.pin(a),stimuli.pin(b)],'suffix mutation')
        equal(c['changed'],len(b)-cut-1,'all future bytes')
        e=det.classify(np.stack((a,b)))
        equal(c['events'],[stimuli.pin(u[:cut+1]) for u in e],'prefix classification')
        equal(c['routes'],[det.events(r,u).get(cut,-1) for r,u in zip((a,b),e)],'prefix read')
        for k in ('events','dense','augmented'):
            need(len(c[k])==2 and all(map(issha,c[k])),'logit evidence')
    return identical(checks)

ARMS=('A','C','H','C+G','C+G_scrambled','G-off')
def retrieval(seed,data,det,plan):
    x,y,_=prompts.short(seed,plan['graph_steps']*64)
    equal(data['train'],[stimuli.pin(x),stimuli.pin(y)],'short corpus')
    equal(data['detector_params'],det.params,'trigger size')
    equal(data['checks'],[-1,11,12,50,-1,14,128,-1,127],'memory diagnostics')
    grid=[(t,d,h) for t,d in plan['distances'] for h in [1,2,3]]
    equal([(a['t'],a['d'],a['h']) for a in data['cells']],grid,'probe grid')
    out=[]
    for (t,d,h),cell in zip(grid,data['cells']):
        n=plan['probes']
        a,b,lab=prompts.long(seed,t,h,d,n)
        equal([cell['input'],cell['labels'],cell['target']],[stimuli.pin(a),stimuli.pin(lab),b.tolist()],'long stimuli')
        need(np.all((a[::2]!=a[1::2]).sum(1)==1) and np.all(b[::2]!=b[1::2]),'paired intervention')
        need(np.all(lab[:,t-d]==1) and np.all(a[:,t-d-1]>=192) and not np.any((a>=128)&(a<192)),'distance and holdout')
        e=det.classify(a)
        equal(cell['trigger'],stimuli.pin(e),'long trigger')
        mat=np.bincount((lab*5+e).ravel(),minlength=25).reshape(5,5)
        equal(cell['confusion'],mat.tolist(),'confusion')
        for key in ARMS:
            need(len(cell[key])==n and all(type(z)==int and 0<=z<256 for z in cell[key]),'prediction range')
        equal(cell['G-off'],cell['C'],'matched ablation')
        for i,(row,ev) in enumerate(zip(a,e)):
            equal(det.events(row,lab[i])[t-1],int(b[i]),'independent graph target')
            for arm,field,rng in [('C+G','routes',None),('C+G_scrambled','shuffled',random.Random(seed*10**8+t*1000+h*200+i))]:
                ans=det.events(row,ev,rng).get(t-1,-1)
                equal(cell[field][i],ans,'independent route')
                equal(cell[arm][i],cell['C'][i] if ans<0 else ans,'C fallback')
        exact={key:int((np.asarray(cell[key])==b).sum()) for key in ARMS}
        tp=int(np.trace(mat[1:,1:]))
        out.append(dict(seed=seed,T=t,distance=d,hops=h,n=n,**exact,
            both=int((np.array(cell['C+G'])==b).reshape(-1,2).all(1).sum()),
            null_hits=sum(v>=0 for v in cell['shuffled']),events=int(mat[:,1:].sum()),
            positives=int(mat[1:,:].sum()),true_events=tp,precision=tp/int(mat[:,1:].sum()),
            recall=tp/int(mat[1:,:].sum()),causal=causality(seed,a,det,cell)))
    return out
