from core47 import *
from cuts47 import sides
@torch.no_grad()
def run(stage,board,label):
    enc=Encoder('smol',label)
    for seed in SEEDS:
        params=chosen('smol',seed)
        pick,z,ptr=params
        root=f'raw/parity{seed}'
        np.concatenate([u.cpu().numpy().flatten() for u in z]).tofile(root+'.weights')
        np.concatenate([u.cpu().numpy().flatten() for u in ptr.parameters()]).tofile(root+'.tagger')
        rows=list(sides(seed));both=[]
        for i in range(2):
            ss=[s for row in rows for s in row[i]]
            ev=[];features=[];probes=[];tags=[];sample=None
            for e,x,p,g,h in chunks(enc,params,ss,width=48,bs=64,save=True):
                ev.append(e.cpu().numpy())
                if i==0:
                    features.append(x.cpu().numpy());probes.append(g.cpu().numpy());tags.append(p.cpu().numpy())
                    if sample is None:sample=h[:16].float().cpu().numpy()
            if i==0:
                for data,suf in [(features,'features'),(probes,'logits'),(tags,'tags')]:np.concatenate(data).tofile(root+'.'+suf)
                sample.tofile(root+'.px')
            events=cuda(np.concatenate(ev)).view(len(rows),8,5)
            state=empty(len(rows));tape=scan(state,events)
            both.append(dict(events=events.cpu().tolist(),actions=tape.cpu().tolist(),post=[a.tobytes().hex() for a in state.cpu().numpy()]))
        dump(root+'.json',both)
        print(seed,len(rows),sum(r[2] for r in rows),'prefix events')
    enc.finish()
