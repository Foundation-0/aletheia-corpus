import json,statistics as st
r=json.load(open("deliverable/results.json"))
def rows(key,**filters):
    return [a for a in r[key] if all(a[k]==v for k,v in filters.items())]
def stats(data,fields):
    out=[]
    for k in fields.split():
        v=[a[k] for a in data if a[k]!=None]
        if k=='samples_ns': v=[st.median(a)/1000 for a in v]
        out.append(round(st.mean(v),6) if len(v) else None)
    return out
print(r["environment"],r["green"])
for t in r['holm']:print(t)
for name in ['chain','ring','grid','attention']:
    for l in [16,32,64,128]:
        a=rows('b1',graph=name,diameter=l)
        print(name,l,*[(t['method'],t['arrival'],t['arrival_001'],round(t['signal'],6),round(t['grad_norm'],5),stats(rows('b1',graph=name,diameter=l,method=t['method']),'accuracy')[0]) for t in a[:5]])
for m in ['heat','over','critical','under','free']:
    a=rows('b1',method=m)
    print(m,stats(a,'accuracy raw snr grad_norm impulse_norm late_residual late_negative'),sum(x['arrival']==None for x in a)//8,sum(x['arrival_001']==None for x in a)//8)
for ax in ['scale','temperature']:
    for s in [.1,.3,1,3,10]:
        for k in [7,0]:
            a=rows('b2',axis=ax,scale=s,k=k)
            print(ax,s,k,stats(a,'accuracy gap edges empty one_way mean_peak flops'),sum(t["gap"]>1e-9 for t in a))
for k in [3,6,7,12,24]:
    a=rows('b2',axis="scale",scale=1,k=k)
    print(k,stats(a,'accuracy gap edges one_way flops'),sum(t["gap"]>1e-9 for t in a))
for n in [128,256,512,1024,2048]:
    for m in ['local2','local8','hybrid','full']:
        print(n,m,stats(rows('b3',n=n,method=m),'joint stress detail flops samples_ns'))
for j in [0,.25,.75]:
    print(j,stats(rows('b4',jitter=j),'wave barrier gain wave_rate barrier_rate first first_barrier two_slot unlimited_pair serial'))
for task in ['packet','steady','tone']:
    print(task,[stats(rows('kernel',task=task,method=m),'accuracy margin') for m in ['green','decay','phase']])
