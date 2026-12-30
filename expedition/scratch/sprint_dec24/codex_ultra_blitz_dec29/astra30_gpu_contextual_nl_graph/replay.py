"""Independent standard-library detector, graph, ablation, phase and stream replay."""
import base64
from collections import Counter
from decimal import Decimal as D
import random
import zlib
import prose
from evidence import check,sha,provenance,SEEDS,BATCHES,MODES,ARMS,DEPLOY,LENGTHS,MIB

VARIANTS=['A','C',*MODES,'shuffle','first']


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


def events(text,trace):
    """Trace format is sparse non-none decisions, with end byte and non-other role pointers."""
    out=[]
    prev=-1
    for j,action,pointers in trace:
        check(prev<j<len(text) and text[j] in b'.?!\n' and action in (1,2),'action clock')
        prev=j
        roles=[[],[],[]]
        last=max(0,j-95)
        for a,n,tag in pointers:
            w=text[a:a+n]
            check(last<=a<a+n<=j and w.isalpha() and not text[a+n:a+n+1].isalpha()
                  and (a==0 or not text[a-1:a].isalpha()) and 1<=tag<=5,'word pointer')
            if last==max(0,j-95):
                check(not any(c in text[a:j] for c in b'.?!\n'),'cross-boundary')
            if tag<=2:
                roles[tag-1].append(w.decode('ascii'))
            else:
                roles[2].append(tag-3)
            last=a+n
        src,dst,rel=roles
        if len(src)!=1 or any(len(w)>7 for w in src+dst):
            continue
        if action==1 and len(dst)==len(rel)==1:
            out.append([j,src[0],rel,dst[0]])
        elif action==2 and not dst and 1<=len(rel)<=3:
            out.append([j,src[0],rel[::-1],''])
    return out


def replay(ev,first=False,shuffle=None):
    # List-indexed insertion order and a separate value vector, independent of memory.Table.
    keys=[]
    values=[]
    reads={}
    for pos,x,chain,y in ev:
        if y:
            key=(x,chain[0])
            if key in keys:
                if not first:
                    values[keys.index(key)]=y
            else:
                if len(keys)==32:
                    keys.pop(0)
                    values.pop(0)
                keys.append(key)
                values.append(y)
        else:
            vals=values.copy()
            if shuffle is not None:
                random.Random(shuffle+pos).shuffle(vals)
            for r in chain:
                if (x,r) not in keys:
                    break
                x=vals[keys.index((x,r))]
            else:
                reads[pos]=x
    return reads


def validate_detector(text,trace,claimed):
    check(events(text,trace)==claimed,'detector to graph')


def evaluation(e,j,p,windows):
    seed=e['seed']
    check(e['pin']==sha(b''.join(windows)),'wiki split')
    a=e['arms']
    ph=dict(seed=seed,T=4096,total=256)
    for k in 'AC':
        provenance(a[k]['source'],p,j,k,['combined'] if k=='C' else [])
        ph[k]=phase(a[k]['phase'],k=='C')
    ph[DEPLOY]=ph['C']
    w,c=a['A']['wiki'],a['C']['wiki']
    check(len(w)==len(c)==64,'test count')
    writes=queries=hits=n=0
    for text,cell,other in zip(windows,c,w):
        check(all(0<v<100 for v in [cell['nll'],cell['aug'],other['nll']]),'NLL')
        ev=cell['events']
        validate_detector(text[:-1],cell['detector'],ev)
        rd=replay(ev)
        nw=sum(bool(y) for _,_,_,y in ev)
        writes+=nw
        queries+=len(ev)-nw
        hits+=len(rd)
        over=len({t+p for t,y in rd.items() for p in range(len(y)) if t+p<8192})
        n+=over
        check(cell['reads']==[[k,v] for k,v in rd.items()] and cell['overrides']==over,'wiki patches')
        check(over or cell['nll']==cell['aug'],'no change without override')
    wiki=dict(seed=seed,T=8192,windows=64,A=sum(r['nll'] for r in w)/64,
              C=sum(r['nll'] for r in c)/64,writes=writes,queries=queries,hits=hits,false_overrides=n)
    wiki[DEPLOY]=sum(r['aug'] for r in c)/64
    wiki['delta']=wiki[DEPLOY]-wiki['C']
    return wiki,ph


def cut(c,raw,gold,i):
    x=raw+b' A sunny day followed.'
    pos=[len(raw)-1,gold[0][0],len(raw)//2,len(raw)-1][i%4]
    y=x[:pos+1]+bytes(32+(v-32+31)%95 for v in x[pos+1:])
    check((pos,len(x),sha(x),sha(y),len(x)-pos-1)==
          (c['cut'],c['size'],c['original'],c['changed'],c['diff']),'suffix change')
    excerpt={}
    exact=True
    for k in ['dense','graph']:
        u,v=c[k]['hashes']
        diff=c[k]['max_abs']
        check(len(bytes.fromhex(u))==len(bytes.fromhex(v))==32 and diff>=0,'logit evidence')
        exact=exact and u==v and diff==0
        excerpt.update({k+'_sha':u,k+'_alt_sha':v,k+'_max_abs':diff})
    return dict(index=i,cut=pos,changed=c['diff'],hit=int(c['hit']),exact=int(exact),**excerpt)


def paired_edit(a,b,meta):
    i=meta['offset']
    old=meta['target'].encode()
    j=i+len(old)
    check(a[:i]==b[:i] and a[j:]==b[j:] and a[i:j]==old and old!=b[i:j] and
          b[i:j].isalpha() and not a[i-1:i].isalpha() and not a[j:j+1].isalpha(),'whole-word edit')


def validate_copy(row,arm,t,rng):
    ev=[] if arm=='C' else row['events'].get(arm,row['events']['combined'])
    reads=replay(ev,first=arm=='first',shuffle=rng if arm=='shuffle' else None)
    y=reads.get(t-1,'')
    pred=bytes.fromhex(row['out'][arm])
    check(y==row['copy'][arm] and pred.startswith(y.encode()),'graph replay '+arm)
    return y


def query(row,raw,gold,rng):
    for k,v in gold.items():
        check(v==row[k],'generated '+k)
    check(rng==row['rng'],'permutation seed')
    check(replay(gold['gold']).get(len(raw)-1)==gold['target'],'gold chain')
    check(list(row['out'])==VARIANTS and list(row['copy'])==VARIANTS[1:]
          and list(row['events'])==list(row['detector'])==MODES,'arms')
    for k in MODES:
        validate_detector(raw,row['detector'][k],row['events'][k])
    same={}
    for k in VARIANTS:
        pred=bytes.fromhex(row['out'][k])
        check(len(pred)==7,'greedy stream')
        if k=='A':
            continue
        y=validate_copy(row,k,len(raw),rng)
        check(same.setdefault(y,pred)==pred,'feedback consistency')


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
        for key,val in dict(gold=total,pred=pred,tp=tp,parsed=full).items():
            out[kind+'_'+key]=val
    return out


def hit(row,k,field='target'):
    y=row[field]
    return bool(y) and bytes.fromhex(row['out'][k]).startswith(y.encode())


def score(rows,k):
    hits=[hit(r,k) for r in rows]
    paired=sum(a and b for a,b in zip(hits[::2],hits[1::2]))
    return dict(correct=sum(hits),total=len(rows),base=sum(hits[::2]),
                counterfactual=sum(hits[1::2]),both_correct=paired,pairs=len(rows)//2,
                stale=sum(hit(r,k,'stale') for r in rows),
                copied=sum(bool(r['copy'].get(k)) for r in rows),
                exact_span=sum(r['copy'].get(k)==r['target'] for r in rows))


# Classify missing commits from the sparse detector tapes.





def arity(row,counts):
    decisions={j:(act,ptr) for j,act,ptr in row['detector']['combined']}
    emitted={e[0]:e for e in row['events']['combined']}
    for gold in row['gold'][:-1]:
        pos=gold[0]
        if pos in emitted:
            counts['exact' if emitted[pos]==gold else 'wrong_commit']+=1
            continue
        act,ptr=decisions.get(pos,(0,[]))
        if act!=1:
            counts['none' if act==0 else 'query']+=1
            continue
        n=Counter(min(role,3) for _,_,role in ptr)
        counts[f'subject={n[1]} object={n[2]} relation={n[3]}']+=1

def diagnosis(raw,r,templates):
    ev=r['events']['combined']
    pred={row[0]:row for row in ev}
    commits={}
    for edge in r['gold'][:-1]:
        pos,a,rel,b=edge
        candidates=[(v,fmt) for v,group in [('active',prose.WRITES),('reversed',prose.REVERSED)]
                    for fmt in group[1] if raw[:pos+1].endswith(fmt.format(x=a,y=b,r=prose.REL[rel[0]]).encode())]
        check(len(candidates)==1,'template match')
        voice,fmt=candidates[0]
        commits[a,rel[0]]=edge,voice
        c=templates[voice,fmt]
        c['total']+=1
        c['correct']+=int(pred.get(pos)==edge)
        c['reversed_roles']+=int(pred.get(pos)==[pos,b,rel,a])
        c['absent']+=int(pos not in pred)
        if pos not in pred:
            # The record is sparse. Absence of a non-none decision means a learned veto.
            action=next((act for j,act,_ in r['detector']['combined'] if j==pos),0)
            c['none']+=int(action==0)
            c['invalid_write']+=int(action==1)
            c['wrong_action']+=int(action==2)
    _,x,chain,_=r['gold'][-1]
    path=[]
    for relation in chain:
        edge,voice=commits[x,relation]
        path.append((edge,voice))
        x=edge[-1]
    if hit(r,'combined'):
        reason='correct'
    elif r['gold'][-1] not in ev:
        reason='query'
    elif r['stale'] and r['copy']['combined']==r['stale']:
        reason='stale'
    else:
        reason=next(('edge_'+str(i) for i,(edge,_) in enumerate(path,1) if edge not in ev),'other')
    return reason,'+'.join(v for _,v in path)


def language(n,j,p,pool,tables,pin,templates):
    seed=n['seed']
    for k in 'AC':
        provenance(n['sources'][k],p,j,k,MODES if k=='C' else [])
    service=[]
    check(len(n['cells'])==10,'suite coverage')
    for idx,cell in enumerate(n['cells']):
        t,d=LENGTHS[idx//5]
        suite=prose.SUITES[idx%5]
        rows=cell['rows']
        check((cell['t'],cell['d'],cell['suite'])==(t,d,suite) and len(rows)==256,'suite')
        common=dict(seed=seed,T=t,distance=d,suite=suite)
        examples=list(prose.generate(seed,t,d,suite,pool))
        check(len(examples)==256,'cases')
        counts=Counter()
        outcomes=Counter()
        for i,((raw,gold),row) in enumerate(zip(examples,rows)):
            pin.update(raw)
            if i%2:
                a,b=examples[i-1]
                paired_edit(a,raw,b)
            rng=seed*10**6+t*100+(idx%5)*1000+i
            query(row,raw,gold,rng)
            arity(row,outcomes)
            reason,voices=diagnosis(raw,row,templates)
            counts[reason]+=1
            if suite=='passive':
                check('reversed' in voices and len(gold['gold'][-1][2])==1+gold['pair']%2,'passive mix')
            record=dict(**common,pair=row['pair'],variant=row['variant'],prompt_sha=row['pin'],
                        offset=row['offset'],target=row['target'],stale=row['stale'],order=voices,
                        classification=reason,shuffle_seed=rng)
            record.update({'greedy_'+k:v for k,v in row['out'].items()})
            record.update({'span_'+k:v for k,v in row['copy'].items()})
            tables['PREDICTIONS'].append(record)
        check(sum(outcomes.values())==4096,'arity coverage')
        for k,n_out in sorted(outcomes.items()):
            tables['ARITY'].append(dict(seed=seed,T=t,suite=suite,outcome=k,count=n_out))
        if t==8192:
            service.append([(x,rows[i]) for i,(x,_) in enumerate(examples[:32])])
        check(len(cell['cuts'])==8,'causal count')
        for i,c in enumerate(cell['cuts']):
            x,gold=examples[i]
            tables['CAUSAL'].append(dict(**common,**cut(c,x,gold['gold'],i)))
        tables['FAILURES'].append(dict(**common,**{k:counts[k] for k in
            ('correct','query','stale','edge_1','edge_2','edge_3','other')}))
        for k in VARIANTS:
            arm=DEPLOY if k=='combined' else k
            row=dict(**common,arm=arm,**score(rows,k))
            tables['NL_RETRIEVAL'].append(row)
            if k in MODES+['first']:
                tables['ABLATIONS'].append(dict(**row,**triggers(rows,'combined' if k=='first' else k)))
    return [r for batch in zip(*service) for r in batch]


def stream(cell,raw):
    b=cell['batch']
    arm=cell['arm']
    g=arm==DEPLOY
    data=bytes.fromhex(cell['stream'])
    width=64 if g else 32
    check(len(data)==width*b and cell['warm']==sha(data)==cell['eager'],'eager and replay')
    check(cell['prefix']==sha(b''.join(x for x,_ in raw[:b])),'serving prefix')
    check(cell['cache']==b*(4*2*4*8223*64*2 if arm=='A' else 256*4*43),'cache size')
    check(cell['peak']>=cell['cache']+cell['aux'] and cell['aux']==
          (b*(96*8+95*24*4+7*256*4+2*32*8+16) if g else 0),'state')
    correct=copies=divergent=0
    for i,(_,row) in enumerate(raw[:b]):
        output=data[width*i:width*(i+1)]
        correct+=int(output[:32].startswith(row['target'].encode()))
        if g:
            patch=output[32:]
            check(all(not c or c==output[j] for j,c in enumerate(patch)),'online injection')
            copies+=sum(bool(v) for v in patch)
            expected=row['copy']['combined'].encode()
            divergent+=int(patch[:7]!=expected.ljust(7,b'\0'))
    return dict(correct=correct,copied_bytes=copies,initial_copy_mismatch=divergent)


def serving(d,j,p,met,raw,tables):
    seed=d['seed']
    for k in ARMS:
        provenance(d['sources'][k],p,j,k[0],['combined'] if k==DEPLOY else [])
    check(len(d['cells'])==15,'decode grid')
    check(d['checks']['steps']==160 and d['checks']['mismatches']==0,'online parity')
    tables['ONLINE'].append(dict(seed=seed,**d['checks']))
    for i,c in enumerate(d['cells']):
        arm=ARMS[(i+SEEDS.index(seed)+i//3)%3]
        b=BATCHES[i//3]
        check((c['arm'],c['batch'])==(arm,b),'serving order')
        row=dict(seed=seed,arm=arm,batch=b,T=8192,oom=c.get('oom',''))
        if 'oom' not in c:
            detail=stream(c,raw)
            m=met[f'{arm}/{b}']
            row.update(peak_bytes=c['peak'],peak_mib=D(c['peak'])/MIB,
                       ms_batch=1000*m['seconds']*b/m['tokens'],
                       cache_bytes=c['cache'],graph_bytes=c['aux'],**detail,**m)
        tables['DECODE'].append(row)
