"""Replay exact phase trajectories, event streams, matched edits and null assignments."""
import base64
import math
import random
import re
import zlib
from statistics import mean

from evidence import (check,provenance,sha,MODES,ARMS,DEPLOY,BATCHES,LENGTHS,SEEDS)
import prose
import repair

VARIANTS=['A','C','both','bare','equilibrium','shuffle','first']


def phase(r,aug):
    n=r['generated']
    b=zlib.decompress(base64.b64decode(r['rollout'],validate=True))
    check(0<n<=4095 and (n==4095 or n%256==0) and len(b)==n*256,'phase shape')
    exact=0
    for i in range(256):
        a=i//8
        step=1+2*(i%8)
        period=bytes((a+step*j)%32 for j in range(2,34))
        exact+=int(b[i*n:i*n+n]==(period*128)[:n])
    check(exact==r['exact'] and (not exact or n==4095) and
          r['aug']==(exact if aug else None),'exact trajectory')
    return exact


def traverse(tab,x,chain):
    for r in chain:
        x=tab.get((x,r),'')
        if not x:
            break
    return x


def replay(text,events,first=False,shuffle=None):
    # Independent list implementation of FIFO for comparison with the device reference.
    tab={}
    keys=[]
    reads={}
    prev=-1
    for pos,x,chain,y in events:
        check(prev<pos<len(text) and text[pos] in b'.?!\n','event clock')
        prev=pos
        check(1<=len(chain)<=3 and all(type(i)==int and 0<=i<3 for i in chain),'relation')
        start=max(0,pos-95)
        left=max([text.rfind(c,start,pos)+1 for c in b'.?!\n']+[start])
        words=re.findall(rb'[A-Za-z]+',text[left:pos])
        check(x.encode() in words and 0<len(x)<=7,'subject pointer')
        if y:
            check(len(chain)==1 and y.encode() in words and len(y)<=7,'object pointer')
            k=(x,chain[0])
            if k in tab and first:
                continue
            if k not in tab:
                if len(keys)==32:
                    del tab[keys.pop(0)]
                keys.append(k)
            tab[k]=y
        else:
            d=tab
            if shuffle is not None:
                vals=[d[k] for k in keys]
                random.Random(shuffle+pos).shuffle(vals)
                d=dict(zip(keys,vals))
            span=traverse(d,x,chain)
            if span:
                reads[pos]=span
    return reads,len(tab)


def evaluation(e,j,windows):
    seed=e['seed']
    check(e['pin']==sha(b''.join(windows)),'wiki split')
    a=e['arms']
    ph=dict(seed=seed)
    for k in 'ACR':
        provenance(a[k]['source'],j,k,['both'] if k=='C' else [])
        ph[k]=phase(a[k]['phase'],k=='C')
    ph[DEPLOY]=a['C']['phase']['aug']
    ph['total']=256
    w,c=a['A']['wiki'],a['C']['wiki']
    check(len(w)==len(c)==64,'test count')
    writes=queries=hits=n=0
    for text,cell,other in zip(windows,c,w):
        check(all(0<v<100 for v in [cell['nll'],cell['aug'],other['nll']]),'NLL')
        events=cell['events']
        rd,_=replay(text[:-1],events)
        nw=sum(bool(y) for _,_,_,y in events)
        writes+=nw
        queries+=len(events)-nw
        hits+=len(rd)
        over=len({t+p for t,y in rd.items() for p in range(len(y)) if t+p<8192})
        n+=over
        check(cell['reads']==[[k,v] for k,v in rd.items()] and cell['overrides']==over,'wiki patches')
        check(over or cell['nll']==cell['aug'],'no change without override')
    wiki=dict(seed=seed,T=8192,windows=64,A=mean(r['nll'] for r in w),
              C=mean(r['nll'] for r in c),writes=writes,queries=queries,hits=hits,false_overrides=n)
    wiki[DEPLOY]=mean(r['aug'] for r in c)
    wiki['delta']=wiki[DEPLOY]-wiki['C']
    return wiki,ph


def cut(c,raw,gold,i):
    x=raw+b' A sunny day followed.'
    pos=[len(raw)-1,gold[0][0],len(raw)//2,len(raw)-1][i%4]
    y=x[:pos+1]+bytes(32+(v-32+31)%95 for v in x[pos+1:])
    check((pos,len(x),sha(x),sha(y),len(x)-pos-1)==
          (c['cut'],c['size'],c['original'],c['changed'],c['diff']),'suffix change')
    for k in ['dense','graph']:
        u,v=c[k]['hashes']
        check(len(bytes.fromhex(u))==len(bytes.fromhex(v))==32 and
              0<=c[k]['max_abs']<math.inf,'logit evidence')
    return all(c[k]['hashes'][0]==c[k]['hashes'][1] and c[k]['max_abs']==0 for k in ['dense','graph'])


def query(row,raw,gold,rng):
    for k,v in gold.items():
        check(v==row[k],'generated '+k)
    check(rng==row['rng'],'permutation seed')
    last=len(raw)-1
    check(replay(raw,gold['gold'])[0][last]==gold['target'],'gold chain')
    check(list(row['out'])==VARIANTS and list(row['copy'])==VARIANTS[1:]
          and list(row['events'])==MODES,'arms')
    same={}
    occupied=0
    for k in VARIANTS:
        pred=bytes.fromhex(row['out'][k])
        check(len(pred)==7,'greedy stream')
        if k=='A':
            continue
        events=[] if k=='C' else row['events'].get(k,row['events']['both'])
        reads,n=replay(raw,events,first=k=='first',shuffle=rng if k=='shuffle' else None)
        if k=='both':
            occupied=n
        y=reads.get(last,'')
        check(y==row['copy'][k] and pred.startswith(y.encode()),'copy or null')
        check(same.setdefault(y,pred)==pred,'feedback consistency')
    return occupied


def triggers(rows,mode):
    out={}
    for write,kind in [(True,'write'),(False,'query')]:
        total=pred=tp=full=0
        for row in rows:
            truth={j:[x,r,y] for j,x,r,y in row['gold'] if bool(y)==write}
            total+=len(truth)
            for j,x,r,y in row['events'][mode]:
                if bool(y)==write:
                    pred+=1
                    tp+=int(j in truth)
                    full+=int(truth.get(j)==[x,r,y])
        for key,val in dict(gold=total,pred=pred,tp=tp,parsed=full,precision=tp/pred if pred else 0,
                           recall=tp/total,parse_precision=full/pred if pred else 0,
                           parse_recall=full/total).items():
            out[kind+'_'+key]=val
    return out


def score(rows,k):
    def matches(row,field):
        y=row[field]
        return bool(y) and bytes.fromhex(row['out'][k]).startswith(y.encode())
    hits=[matches(r,'target') for r in rows]
    old=sum(matches(r,'stale') for r in rows)
    n=len(rows)
    paired=sum(a and b for a,b in zip(hits[::2],hits[1::2]))
    return dict(correct=sum(hits),total=n,accuracy=sum(hits)/n,base=sum(hits[::2]),
                counterfactual=sum(hits[1::2]),both_correct=paired,pairs=n//2,
                stale=old,stale_rate=old/n if rows[0]['stale'] else '',
                hits=sum(bool(r['copy'].get(k)) for r in rows),
                exact_span=sum(r['copy'].get(k)==r['target'] for r in rows))


def language(n,j,pool):
    seed=n['seed']
    for k in 'AC':
        provenance(n['sources'][k],j,k,MODES if k=='C' else [])
    retrieval=[]
    ablations=[]
    cuts=[]
    service=[]
    check(len(n['cells'])==8,'suite coverage')
    for idx,cell in enumerate(n['cells']):
        t,d=LENGTHS[idx//4]
        suite=prose.SUITES[idx%4]
        rows=cell['rows']
        check((cell['t'],cell['d'],cell['suite'])==(t,d,suite) and len(rows)==256,'suite')
        common=dict(seed=seed,T=t,distance=d,suite=suite)
        examples=repair.corrected(seed,t,d,suite,pool)
        occupied=[]
        for i,((raw,gold),row) in enumerate(zip(examples,rows)):
            if i%2:
                a,b=examples[i-1]
                start=gold['offset']
                end=start+len(gold['target'])
                check(a[:start]==raw[:start] and a[end:]==raw[end:] and
                      b['target']!=gold['target'] and b['stale']==gold['stale'],'counterfactual')
            rng=seed*10**6+t*100+(idx%4)*1000+i
            occupied.append(query(row,raw,gold,rng))
        if t==8192:
            service.append([(x,rows[i]) for i,(x,_) in enumerate(examples[:32])])
        check(len(cell['cuts'])==8,'causal count')
        for i,c in enumerate(cell['cuts']):
            x,gold=examples[i]
            ok=cut(c,x,gold['gold'],i)
            cuts.append(dict(**common,index=i,cut=c['cut'],changed=c['diff'],hit=c['hit'],
                             max_abs=max(c['dense']['max_abs'],c['graph']['max_abs']),exact=ok,
                             dense_sha=c['dense']['hashes'][0],graph_sha=c['graph']['hashes'][0]))
        for k in VARIANTS:
            arm=DEPLOY if k=='both' else k
            row=dict(**common,arm=arm,**score(rows,k),mean_occupied=mean(occupied))
            if k in ['A','C','both','shuffle','first']:
                retrieval.append(row)
            if k in MODES+['first']:
                ablations.append(dict(**row,**triggers(rows,'both' if k=='first' else k)))
    return retrieval,ablations,cuts,[r for batch in zip(*service) for r in batch]


def stream(cell,raw):
    b=cell['batch']
    arm=cell['arm']
    g=arm==DEPLOY
    data=bytes.fromhex(cell['stream'])
    width=64 if g else 32
    check(len(data)==width*b and cell['warm']==sha(data)==cell['eager'],'eager and replay')
    check(cell['prefix']==sha(b''.join(x for x,_ in raw[:b])),'serving prefix')
    check(cell['cache']==b*(4*2*4*8223*64*2 if arm=='A' else 256*4*43),'cache size')
    check(cell['peak']>=cell['cache']+cell['aux'] and (cell['aux']>0)==g,'state')
    correct=copies=divergent=0
    for i,(_,row) in enumerate(raw[:b]):
        output=data[width*i:width*(i+1)]
        correct+=int(output[:32].startswith(row['target'].encode()))
        if g:
            patch=output[32:]
            check(all(not c or c==output[j] for j,c in enumerate(patch)),'online injection')
            copies+=sum(bool(v) for v in patch)
            expected=row['copy']['both'].encode()
            divergent+=int(patch[:7]!=expected.ljust(7,b'\0'))
    return dict(correct=correct,copied_bytes=copies,initial_copy_mismatch=divergent)


def serving(d,j,met,raw):
    seed=d['seed']
    for k in ARMS:
        provenance(d['sources'][k],j,k[0],['both'] if k==DEPLOY else [])
    check(len(d['cells'])==18,'decode grid')
    rows=[]
    for i,c in enumerate(d['cells']):
        arm=ARMS[(i+SEEDS.index(seed)+i//3)%3]
        b=BATCHES[i//3]
        check((c['arm'],c['batch'])==(arm,b),'serving order')
        if 'oom' in c:
            rows.append(dict(seed=seed,arm=arm,batch=b,oom=c['oom']))
            continue
        stats=stream(c,raw)
        m=met[f'{arm}/{b}']
        rows.append(dict(seed=seed,arm=arm,batch=b,oom='',tok_s=m['tokens']/m['seconds'],
                         peak_mib=c['peak']/2**20,ms_batch=1000*m['seconds']*b/m['tokens'],
                         cache_bytes=c['cache'],graph_bytes=c['aux'],**stats,**m))
    return rows
