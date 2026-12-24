"""Pilot 3. Single writer, durable intent before any billable operation."""
import argparse, fcntl, hashlib, json, os, re, sys, time, urllib.request, urllib.error
from decimal import Decimal as D
from pathlib import Path
from collections import Counter

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'api_open_math_cascade'))
import open_math_cascade as base
sys.path.insert(0,str(ROOT))
os.chdir(ROOT)
os.umask(0o077)
statefile=Path('STATE.json')
ledger=Path('SPEND_LEDGER.jsonl')
models={k:v['id'] for k,v in json.loads(Path('../api_open_math_cascade_p2/MODELS.json').read_text())['tiers'].items()}
endpoint='/v1/messages/batches'

def write(name,s):
    tmp=Path(str(name)+'.tmp')
    with tmp.open('w') as f:
        f.write(base.guard(s))
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(name)
    fd=os.open('.',os.O_RDONLY)
    os.fsync(fd)
    os.close(fd)

def dump(obj):
    return json.dumps(obj,sort_keys=True,ensure_ascii=True)

def save(name,obj):
    write(name,dump(obj)+'\n')

def project():
    save(statefile,st)

def event(stage,kind,**data):
    st.setdefault(stage,{}).update(data)
    row=dict(event=kind,stage=stage,ts=base.now(),data=data)
    history.append(row)
    write(ledger,''.join(dump(x)+'\n' for x in history))
    project()
    print(stage,kind,dump(data)[:400],flush=True)

def budget(extra=D(0)):
    total=sum((D(x.get('usd',x.get('reserve','0'))) for x in st.values()),extra)
    if not D(0)<=total<=cap<=10:
        raise SystemExit('Budget breaker')
    return total

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*a):
        return None

def call(path,body=None):
    budget()
    data=base.guard(dump(body)).encode() if body is not None else None
    req=urllib.request.Request(base.API+path,data=data,headers={'x-api-key':base.key(),
        'anthropic-version':base.VERSION,'content-type':'application/json'})
    try:
        with urllib.request.build_opener(NoRedirect).open(req,timeout=180) as r:
            raw=r.read(32000001)
            if len(raw)>32000000: raise ValueError()
            return base.guard(raw.decode())
    except urllib.error.HTTPError as e:
        raise SystemExit('HTTP '+str(e.code)) from None
    except Exception as e:
        raise SystemExit('Request failed: '+type(e).__name__) from None

def price(m,u):
    p=base.PRICE[m]
    return (D(str(p['in']))*(u['input_tokens']+D('1.25')*u.get('cache_creation_input_tokens',0))+
        D(str(p['out']))*u['output_tokens']+D(str(p['cr']))*u.get('cache_read_input_tokens',0))/2000000

def reserve(reqs):
    return sum(price(r['params']['model'],dict(input_tokens=0,cache_creation_input_tokens=
        len(dump(r['params']).encode())+2048,output_tokens=r['params']['max_tokens'])) for r in reqs)

def batch(stage,reqs):
    path=Path(stage+'_requests.json')
    if stage not in st:
        cost=reserve(reqs)
        budget(cost)
        if path.exists(): raise SystemExit('Unjournaled manifest, inspect before proceeding')
        save(path,reqs)
        event(stage,'intent',reserve=str(cost),count=len(reqs),sha256=hashlib.sha256(path.read_bytes()).hexdigest())
        result=json.loads(call(endpoint,{'requests':reqs}))
        event(stage,'submitted',batch_id=result['id'])
    a=st[stage]
    if 'batch_id' not in a: raise SystemExit('Ambiguous submission. Reconcile by result identifiers. Never retry POST.')
    if hashlib.sha256(path.read_bytes()).hexdigest()!=a['sha256']: raise SystemExit('Manifest changed')
    url=endpoint+'/'+a['batch_id']
    manifest={r['custom_id']:r['params']['model'] for r in json.loads(path.read_text())}
    out=Path(stage+'_results.jsonl')
    if 'usd' in a:
        if hashlib.sha256(out.read_bytes()).hexdigest()!=a['results_sha256']: raise SystemExit('Results changed')
        return
    while a.get('status')!='ended':
        b=json.loads(call(url))
        if b['id']!=a['batch_id']: raise SystemExit('Unexpected batch')
        event(stage,'poll',status=b['processing_status'],counts=b['request_counts'])
        if a['status']!='ended': time.sleep(35)
    raw=call(url+'/results')
    rows=[json.loads(x) for x in raw.splitlines() if x.strip()]
    if sorted(r['custom_id'] for r in rows)!=sorted(manifest): raise SystemExit('Result set mismatch')
    write(out,raw)
    usage={}
    for row in rows:
        r=row['result']
        if r['type']!='succeeded': continue
        msg=r['message']
        m=manifest[row['custom_id']]
        if msg['model']!=m: raise SystemExit('Unexpected model')
        u=usage.setdefault(m,Counter())
        u.update({k:msg['usage'].get(k) or 0 for k in ('input_tokens','output_tokens',
                  'cache_read_input_tokens','cache_creation_input_tokens')})
        u['requests']+=1
    costs={m:str(price(m,u)) for m,u in usage.items()}
    amount=sum(map(D,costs.values()),D(0))
    event(stage,'settled',usd=str(amount),costs=costs,usage=usage,results_sha256=hashlib.sha256(out.read_bytes()).hexdigest())
    budget()
    if amount>D(a['reserve']): raise SystemExit('Reservation inconsistency')

def main():
    global cap,st,history
    parser=argparse.ArgumentParser()
    parser.add_argument('cmd',choices=['preflight','stage1','fill','stage2','stage3','status','reconcile'])
    parser.add_argument('--max-usd',required=True,type=D)
    parser.add_argument('--stage',choices=['stage1','fill','stage3'])
    parser.add_argument('--batch-id')
    args=parser.parse_args()
    cap=args.max_usd
    lock=open('.lock','a')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    if statefile.exists() and not ledger.exists(): raise SystemExit('Missing ledger')
    history=base.read_jsonl(ledger)
    st={}
    for row in history: st.setdefault(row['stage'],{}).update(row['data'])
    if statefile.exists():
        for k,v in json.loads(statefile.read_text()).items():
            if k not in st or any(v.get(f) and v[f]!=st[k].get(f) for f in ('batch_id','sha256','usd')):
                raise SystemExit('Journal mismatch')
    project()
    print('Committed USD',budget(),flush=True)
    if args.cmd=='reconcile':
        # Only attach a completed batch matching the entire lost manifest.
        stage=args.stage
        a=st[stage]
        bid=args.batch_id or ''
        if 'batch_id' in a or not re.fullmatch('msgbatch_[A-Za-z0-9]+',bid):
            raise SystemExit('Invalid recovery')
        if any(x.get('batch_id')==bid for x in st.values()): raise SystemExit('Already attached')
        url=endpoint+'/'+bid
        info=json.loads(call(url))
        event(stage,'reconcile_poll',candidate=bid,candidate_status=info['processing_status'])
        if info['id']!=bid or info['processing_status']!='ended': raise SystemExit('Wait for terminal status')
        rows=[json.loads(x) for x in call(url+'/results').splitlines() if x.strip()]
        manifest=json.loads(Path(stage+'_requests.json').read_text())
        if sorted(r['custom_id'] for r in rows)!=sorted(r['custom_id'] for r in manifest):
            raise SystemExit('Different batch')
        event(stage,'attached',batch_id=bid)
        batch(stage,None)
    elif args.cmd=='preflight':
        event('preflight','check',usd='0')
        ids={x['id'] for x in json.loads(call('/v1/models?limit=1000'))['data']}
        event('preflight','models',available=sorted(ids.intersection(models.values())))
    elif args.cmd=='stage1':
        from prompts import first
        if sorted(models.values())!=st['preflight']['available']: raise SystemExit('Models unavailable')
        batch('stage1',first(models))
    elif args.cmd=='fill':
        from prompts import fill
        if 'usd' not in st['stage1'] or 'stage3' in st: raise SystemExit('Wrong phase')
        batch('fill',fill(models))
    elif args.cmd=='stage2':
        import oracle_p3 as oracle
        batch('stage1',None) if 'stage1' in st and 'usd' in st['stage1'] else sys.exit('Stage 1 incomplete')
        if 'fill' in st:
            if 'usd' not in st['fill']: raise SystemExit('Incomplete fill')
            batch('fill',None)
        result=oracle.run()
        save('STAGE2_ORACLE_VERDICTS.json',result)
        event('stage2','complete',usd='0',counts=result['counts'],selected=result['selected'])
    elif args.cmd=='stage3':
        from prompts import third
        import oracle_p3 as oracle
        if 'fill' in st and 'usd' not in st['fill']: raise SystemExit('Incomplete fill')
        v=json.loads(Path('STAGE2_ORACLE_VERDICTS.json').read_text())
        if v!=oracle.run(): raise SystemExit('Changed verdicts')
        if not 0<len(v['selected'])<=12 or st['stage2']['selected']!=v['selected']: raise SystemExit('Selection')
        batch('stage3',third(models,v))
    else: print(dump(st))

if __name__=='__main__':
    main()
