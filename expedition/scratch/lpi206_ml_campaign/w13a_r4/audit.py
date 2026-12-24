import ast,hashlib,json,math,statistics as st
from pathlib import Path
from collections import Counter
def require(x,*msg):
    if not x:raise ValueError(msg)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
f=next(Path('scripts').glob('probe_w13a*.py'))
results=Path('w13a_results.json')
j=json.loads(results.read_bytes())
p=Path('w12a_results.json')
ref=json.loads(p.read_bytes())
require(j['script_sha256']==sha(f) and sha(p)==j['prior_sha256'])
require(sum(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(f.read_text())))==0)
P=j['panels']
s='SUB_DISJOINT_MULTI'
Y=j['targets']
require([len(P[k]) for k in ['ADD','SUB_ALL',s,'SUB_MULTI','DISJOINT_2_8']]==[36,35,32,28,25])
for i,(a,b) in enumerate(j['pairs']):
    require(Y[i]==(a+b if i<36 else a-b))
    require((i in P[s])==(i>=36 and b!=Y[i]))
for name,a in j['audits'].items():
    require(a['hashes']==ref['models'][name]['audit']['hashes'])
    for key,x in a['audit'].items():
        for panel,ix in P.items():require(sum(x['top'][i]==a['word'][Y[i]] for i in ix)==x['correct'][panel])
        require(all(t[-1]==a['final'][key] for t in a['ids'][key]))
    if name not in j['models']:continue
    m=j['models'][name]
    for code in ['digit','word']:
        target=a['answer' if code=='digit' else 'word']
        base=m['native'][code]
        ok=[z==target[k] for z,k in zip(base['top'],Y)]
        for panel,ix in P.items():require(sum(ok[i] for i in ix)==base['correct'][panel])
        for tag,row in m['E2'][code]['steps'].items():
            for plan,z in row.items():
                ix,src,tgt,wrong=j['swaps'][plan.split('_')[1]]
                require(all(src[n]==Y[i] and tgt[n]!=tgt[wrong[n]] and ix[wrong[n]]==i for n,i in enumerate(ix)))
                require(z['wrong_target']['top']==[z['donor']['top'][v] for v in wrong])
                for mode in ['donor','matched_orth','wrong_target']:
                    d=z[mode]
                    require(d['eligible']==sum(ok[i] for i in ix))
                    for c,table in [('digit',a['answer']),('word',a['word'])]:
                        hits=[v==table[k] for v,k in zip(d['top'],tgt)]
                        require(sum(hits)==d[c]['hits'])
                        require(sum(t and ok[i] for t,i in zip(hits,ix))==d[c]['from_correct'])
                        require(abs(st.mean(d[c]['margins'])-d[c]['margin'])<1e-12)
        for tag,z in m['E3'][code].items():
            require(len(z['controls'])==8)
            require(z['rank']==sum(v>z['singular_values'][0]*1e-9 for v in z['singular_values']))
            for pred,record in zip(z['top'],[z['ablated']]+z['controls']):
                for panel,ix in P.items():
                    hit=[pred[i]==target[Y[i]] for i in ix]
                    require(sum(hit)==record[panel]['correct'])
                    require(sum(ok[i] and not t for t,i in zip(hit,ix))==record[panel]['lost'])
            for panel,r in z.get('rescue',{}).items():
                ix=P[panel]
                lost=[ok[i] and z['top'][0][i]!=target[Y[i]] for i in ix]
                res=[v==target[Y[i]] for i,v in zip(ix,r['top'])]
                require(sum(lost)==r['lost'] and sum(res)==r['restored'])
                require(sum(t and b for t,b in zip(lost,res))==r['rescued'])
    steps=m['E1']['steps']
    order=[c+str(i) for i in range(m['L']) for c in 'yh']+['Exit']
    require(set(order)==set(steps))
    for panel,ix in P.items():
        prev=0
        for tag in order:
            v=steps[tag]['unique'][panel]
            require(abs((v-prev)-m['E1']['summary'][panel]['jumps'][tag])<1e-14)
            prev=v
        if panel=='ADD':continue
        for direction in ['AS','SA']:
            truth=[Y[i] for i in (ix if direction=='AS' else P['ADD']) if 2<=Y[i]<=8]
            records=[steps[tag]['transfer'][panel+'_'+direction] for tag in order]
            peak=[0]*500
            for r in records:
                hits=sum(t==y for t,y in zip(truth,r['pred']))
                require(len(truth)==r['n']==len(r['pred']) and hits==r['hits'])
                null=[sum(t==per[y-2] for t,y in zip(truth,r['pred'])) for per in j['permutations']]
                peak=list(map(max,peak,null))
                ct=Counter(null)
                require([ct[k] for k in range(len(truth)+1)]==r['null_counts'])
                require((1+sum(v>=hits for v in null))/501==r['p'])
            for r in records:require((1+sum(v>=r['hits'] for v in peak))/501==r['p_depth'])
    require(len(set(m['E4']['seeds']))==8)
    for key,scope in m['E4']['scopes'].items():
        roles,start,stop=scope['scope']
        require([r['layer'] for r in scope['checks']]==list(range(start,stop+1)))
        for panel,ix in P.items():
            row=scope['panels'][panel]
            for k in ['correct','delta_logp','y23','h23']:
                t=row[k]
                vals=[t['cancel']]+t['controls']
                if k=='correct':require(vals==[sum(v[i]==a['answer'][Y[i]] for i in ix) for v in scope['top']])
                if k=='delta_logp':require(all(abs(val-st.mean(v[i] for i in ix))<1e-12 for val,v in zip(vals,scope[k])))
                if k in ('y23','h23') and start>23:require(len(set(vals))==1)
                require(t['rank_low']==sorted(vals).index(vals[0])+1)
                require(t['rank_high']==sum(v<=vals[0] for v in vals))
                require(len(vals)==9 and min(vals[1:])==t['min'] and max(vals[1:])==t['max'] and abs(st.mean(vals[1:])-t['mean'])<1e-12)
    print(name,'passed',len(steps),'cuts',len(m['E4']['scopes']),'schedules')
print('AUDIT PASS',sha(results))
