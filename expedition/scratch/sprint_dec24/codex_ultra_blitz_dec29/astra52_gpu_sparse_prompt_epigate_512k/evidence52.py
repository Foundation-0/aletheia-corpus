"""Standard-library BPE, weight fingerprints, run and telemetry audits."""
from analysis52 import *
from workload48 import stream
@lru_cache(None)
def weights(m):
    h=hashlib.sha256();n=0
    with (snapshot(m)/'model.safetensors').open('rb') as f:
        header=json.loads(f.read(int.from_bytes(f.read(8),'little')))
        start=f.tell()
        for name,v in sorted(header.items()):
            if name=='__metadata__':continue
            check(name.startswith('model.') and v['dtype']=='BF16','frozen dtype')
            a,b=v['data_offsets']
            count=math.prod(v['shape'])
            check(b-a==count*2,'offset')
            n+=count;h.update(name[6:].encode()+b'\0');f.seek(start+a)
            for j in range(a,b,2**20):h.update(f.read(min(2**20,b-j)))
    return h.hexdigest(),n
class BPE:
    """ASCII-only standard library replay of the two cached tokenizers on our fixtures."""
    def __init__(self,m):
        self.m=m
        t=obj(snapshot(m)/'tokenizer.json')['model']
        self.pairs={tuple(s.split()):i for i,s in enumerate(t['merges'])};self.v=t['vocab']
        self.regex=re.compile(r"'s|'t|'re|'ve|'m|'ll|'d| ?[a-zA-Z]+| ?[^\sa-zA-Z\d]+|\s+(?!\S)|\s+" if m=='smol' else r"(?i:'s|'t|'re|'ve|'m|'ll|'d)|[^\r\na-zA-Z0-9]?[a-zA-Z]+|\d| ?[^\sa-zA-Z0-9]+[\r\n]*|\s*[\r\n]+|\s+(?!\S)|\s+")
    @lru_cache(None)
    def encode_piece(self,s):
        a=list(s.replace(' ','Ġ').replace('\n','Ċ'))
        while len(a)>1:
            rank,i=min((self.pairs.get(p,10**9),i) for i,p in enumerate(zip(a,a[1:])))
            if rank==10**9:break
            a[i:i+2]=[a[i]+a[i+1]]
        return tuple(self.v[w] for w in a)
    @lru_cache(None)
    def ids(self,s):
        check(s.isascii(),'ASCII fixtures')
        if self.m=='smol':
            pieces=[piece for seg in re.split(r'(\d)',s) for piece in ([seg] if seg.isdigit() else self.regex.findall(seg))]
        else:pieces=self.regex.findall(s)
        check(''.join(pieces)==s,'pretokenizer')
        return tuple(i for w in pieces for i in self.encode_piece(w))
    def encode(self,ss):
        from types import SimpleNamespace
        return [SimpleNamespace(ids=self.ids(s)) for s in ss]
def devtexts(seed,part):
    rng=random.Random(seed+(47 if part=='train' else 48))
    texts=[r[-1] for r in samples(seed,part)]
    for i in range(720 if part=='train' else 120):
        name=rng.choice(vocabs()[seed,part])
        chain=rng.choices(REL,k=i%4+1)
        texts.append(rng.choice(Q if part=='train' else QV).format(x=name,r=' of the '.join(chain)))
    return texts+rng.sample(filler(part),1000 if part=='train' else 240)
def token_audit(models):
    details=[]
    for m in models:
        tok=BPE(m)
        for seed in SEEDS:
            f=root(m,seed)
            val=obj(f+'.val.json')
            lengths=obj(f+'.lengths.json') if m=='instruct' else {}
            for part in ['train','validation','id','ood','stream']:
                if part=='stream' and m!='instruct':continue
                if part=='stream':texts=textbank(m,seed);lens=[lengths[s] for s in texts]
                elif part in ('train','validation'):
                    texts=devtexts(seed,part)
                    lens=val['train_lens' if part=='train' else 'lens']
                else:
                    texts=[r[-1] for r in samples(seed,part)]
                    lens=obj(f+'.'+part+'.json')['lens']
                test=[len(tok.ids(s)) for s in texts]
                check(lens==test and max(lens)<=256,'BPE '+m+part)
                details.append(dict(model=m,seed=seed,split=part,n=len(texts),longest=max(lens),tokens=sum(lens),sha=sha(json.dumps(texts).encode())))
        tok.ids.cache_clear();tok.encode_piece.cache_clear()
    return details
def integrate(trace,intervals):
    times=[s[0] for s in trace]
    area=duration=peak=count=0
    for a,b in intervals:
        check(0<a[0]<b[0] and times[0]<=a[0] and times[-1]>=b[0],'interval')
        data=[a]+trace[bisect.bisect_right(times,a[0]):bisect.bisect_left(times,b[0])]+[b]
        duration+=b[0]-a[0]
        area+=sum((f[1]+g[1])*(g[0]-f[0]) for f,g in zip(data,data[1:]))
        count+=len(data);peak=max(peak,max(r[2] for r in data))
    return duration*1e-9,area/2e12,peak/1048576,count
def validate_worker(label,run,freeze,pre,post,mem,expected):
    check(run['device']=='NVIDIA GeForce RTX 3080 Laptop GPU' and run['guard']=='1' and run['offline']=='1','guard/device')
    check(run['state']=='ok' and run['cleanup_bytes']==0 and run['peak_bytes']>0,'teardown')
    if label=='density_load' and Path('raw/density_load.capture.json').exists():
        cap=obj('raw/density_load.capture.json')
        check(post[1] is None and cap['wrapper_status']==143 and run['start']<cap['observed_ns']<run['end'] and
              Path('raw/density_load.continued.log').read_text().splitlines()[-1]=='density_load ok cleanup_bytes 0','continued capture')
    else:check(post[1]==0,'process exit')
    check(0<=post[2]<=5 and 0<=pre[0]<=5 and pre[1]>7400 and mem>=9*1048576,'headroom')
    check(freeze['worker']==label and freeze['model']==expected and freeze['trainable']==0,'identity')
    check((freeze['before'],freeze['parameters'])==weights(expected) and freeze['after']==freeze['before'],'frozen tensors')
    check(run['start']<freeze['start']<freeze['end']<run['end']<post[0],'worker chronology')
    check([f['seed'] for f in freeze['fits']]==(list(SEEDS) if label.startswith('fit_') else []),'fit seeds')
    last=freeze['start']
    for f in freeze['fits']:
        check(last<f['start']<f['end']<freeze['end'] and f['before']==freeze['before']==f['after'],'seed fit')
        last=f['end']
def bundle(label):
    base='raw/'+label
    expected=label.split('_')[1].split('0')[0] if label.startswith(('fit_','test_')) else obj('LOCK.json')['winner']
    if Path(base+'.capture.json').exists():
        when,used=map(int,Path(base+'.observed_mib').read_text().split())
        post=[when,None,used]
    else:post=list(map(int,Path(base+'.post_mib').read_text().split()))
    return [label,obj(base+'.run.json'),obj(base+'.freeze.json'),list(map(int,Path(base+'.pre_mib').read_text().split(','))),post,int(Path(base+'.mem_kib').read_text()),expected]
def workers():
    runs=[];frozen=[];last=0
    a=obj('PREREGISTRATION.json')['registered_ns'];b=obj('LOCK.json')['locked_ns'];c=obj('TEST_OPEN.json')['opened_ns']
    records=sorted((obj(f)['start'],f.name.split('.')[0]) for f in Path('raw').glob('*.run.json'))
    check({l for start,l in records}=={f.name.split('.')[0] for f in Path('raw').glob('*.mem_kib')},'attempt accounting')
    for start,label in records:
        interruption=Path('raw/'+label+'.interruption.json')
        if interruption.exists():
            check(label=='live_winner' and any(x=='live_retry' for _,x in records),'retry accounting')
            notice=obj(interruption);r=obj('raw/'+label+'.run.json')
            check(not r.get('state') and notice['wrapper_status']==143 and r['cleanup_bytes']>0 and
                  r['device']=='NVIDIA GeForce RTX 3080 Laptop GPU' and r['offline']==r['guard']=='1','interrupted attempt')
            pre=list(map(int,Path('raw/'+label+'.pre_mib').read_text().split(',')))
            mem=int(Path('raw/'+label+'.mem_kib').read_text())
            post=[notice['observed_ns'],notice['wrapper_status'],notice['idle_MiB']]
            check(r['end']<post[0] and 0<=post[2]<=5 and 0<=pre[0]<=5 and pre[1]>7400 and mem>=9*1048576,'interrupted headroom')
            for filename,h in notice['partial'].items():
                check(digest(filename)==h,'interrupted evidence')
                old=list(load(filename));new=load(filename.replace('partial_',''))
                check(old==list(itertools.islice(new,len(old))),'replayed output '+filename)
                new.close()
            f=None
        else:
            args=bundle(label);_,r,f,pre,post,mem,m=args
            validate_worker(*args)
        check(start>last and (a<start<r['end']<b if label.startswith('fit_') else start>c),'serial lock')
        last=post[0]
        for part in ((f['fits'] or [f]) if f else []):
            frozen.append(dict(worker=label,model=m,seed=part.get('seed','all'),start=part['start'],end=part['end'],
                before=part['before'],after=part['after'],parameters=f['parameters'],trainable=f['trainable']))
        stage=label.split('_')[0]
        names=['guard.sh','worker52.py','prompt52.py','design48.py','engine52.py',stage+'52.py','ledger48.py']
        if stage in ('test','live','serve','supplement','padding'):names+=['core52.py','lock52.py','metrics48.py','ledger48.cu']
        if stage in ('test','live','supplement','padding'):names+=['fixtures48.py','streams48.py']
        if stage=='density':names+=['serve52.py','core52.py','lock52.py','metrics48.py','fixtures48.py','streams48.py','ledger48.cu']
        if stage=='live':names+=['causes48.py','pressure48.py']
        for name in names:check(r['sources'][name]==digest(name),'worker source '+name)
        p=obj('raw/'+label+'.power.json');trace=p['trace']
        check(max(x[2] for x in trace)==r['board_peak'] and all(0<q<300000 and 0<w<=8192*1048576 for t,q,w in trace) and
              all(u[0]<v[0] for u,v in zip(trace,trace[1:])),'NVML trace')
        runs.append(dict(worker=label,status=r.get('state','interrupted'),wrapper_exit=143 if post[1] is None else post[1],device=r['device'],torch=r['torch'],start=start,end=r['end'],guard=r['guard'],offline=r['offline'],available_KiB=mem,
            peak=r['peak_bytes'],board_MiB=r['board_peak']/1048576,teardown=r['cleanup_bytes'],pre_MiB=pre[0],post_MiB=post[2],post_observation_ns=post[0]))
    return dict(WORKERS=runs,FREEZE=frozen)

def validate_meter(p,data,n):
    sec,j,peak,count=integrate(p['trace'],data['intervals'])
    check(len(data['intervals'])==1 and data['tokens']==n and data['seconds']==sec and data['joules']==j and data['samples']==count and
          data['nvml_avg_power_w']==j/sec and data['energy_tok_per_j']==n/j and data['energy_j_per_tok']==j/n and data['energy_wh_run']==j/3600,'integral')
    return sec,j,peak,count
def performance():
    from register52 import PREV
    rows=obj('raw/bounded.json')
    energy=obj('raw/serve_winner.power.json')
    check(len(rows)==10 and {r['key'] for r in rows}==set(energy['meters']),'telemetry coverage')
    bench=[];over=[]
    seed=SEEDS[0]
    tok=BPE('instruct')
    lens,ev,look=read_bank('instruct',seed)
    by=partitions(lens)
    grid={t:post[1280:] for t,i,b,pin,n,pre,post,h,a in load(root('instruct',seed)+'.trials.gz') if i==3 and b=='clean'}
    for n in LENGTHS:
        _,seq,_=next(episodes(trial(seed,n,3),lens,by))
        size,pin=encoded_identity(seq,lens)
        token_ids=[x for s in seq for x in tok.ids(s)]
        token_hash=sha(struct.pack('<%dq'%n,*token_ids))
        count=sum(bool(ev[s][2]) for s in seq)
        check(n==size==len(token_ids),'hardware length')
        values={}
        for mode in ['LOCAL','CASCADE-512K']:
            r,=[r for r in rows if r['mode']==mode and r['n']==n]
            check(r['pin']==pin and r['clauses']==len(seq) and r['token_sha']==token_hash and r['key']==mode+'_'+str(n),'paired work')
            check(r['proposed']==(count if mode!='LOCAL' else 0),'proposal count')
            check(r['result']==(sha(bytes.fromhex(grid[n])) if mode!='LOCAL' else ''),'serving terminal')
            data=energy['meters'][r['key']]
            sec,j,peak,samples=validate_meter(energy,data,n)
            padding=calls=0
            for start in range(0,len(seq),8192):
                group=seq[start:start+8192]
                for l,h,b in [(0,32,96),(32,80,40),(80,256,12)]:
                    padding+=b*h*math.ceil(sum(l<lens[s]<=h for s in group)/b)
                calls+=math.ceil(sum(bool(ev[s][2]) for s in group)/32)*(1+int(obj('LOCK.json')['direction'] is not None))
            check(padding==r['padded'] and r['prompt_batches']==(calls if mode!='LOCAL' else 0),'batches')
            check(0<r['allocated']<=r['reserved']<=8192*1048576 and 0<=r['prompt_ns']<sec*1e9,'bounds')
            row=dict(mode=mode,tokens=n,clauses=len(seq),padded=r['padded'],proposed=r['proposed'],batches=r['prompt_batches'],prompt_seconds=r['prompt_ns']/1e9,
                samples=samples,seconds=sec,tok_s=n/sec,watts=j/sec,tok_J=n/j,J_prompt=j,allocated_MiB=r['allocated']/1048576,
                reserved_MiB=r['reserved']/1048576,board_MiB=peak,pin=pin)
            bench.append(row);values[mode]=row
        g=values['CASCADE-512K'];l=values['LOCAL']
        over.append(dict(tokens=n,wall_pct=100*(g['seconds']/l['seconds']-1),memory_pct=100*(g['allocated_MiB']/l['allocated_MiB']-1),
            energy_pct=100*(g['J_prompt']/l['J_prompt']-1),resolution_pct=100*g['prompt_seconds']/g['seconds'],density_pct=100*count/len(seq)))
    boundary=readcsv(PREV/'OOM.csv')
    lo=0;hi=2048
    for r in boundary:
        if r['phase']=='recheck':continue
        check(int(r['tokens'])==(hi if r['phase']=='grid' else (lo+hi)//2),'search')
        if r['status']=='ok':
            lo=int(r['tokens'])
            if r['phase']=='grid':hi*=2
        else:hi=int(r['tokens'])
    check(hi==lo+1==50987 and [(int(r['tokens']),r['status']) for r in boundary[-2:]]==[(lo,'ok'),(hi,'OOM')],'bracket')
    return dict(SERVING=bench,OVERHEAD=over,OOM_ARCHIVE=boundary)
def density():
    plan=obj('DENSITY_PLAN.json')
    check(plan['lock']==digest('LOCK.json') and plan['source']==digest('density52.py') and plan['recorded_ns']>obj('TEST_OPEN.json')['opened_ns'] and
          plan['recorded_ns']<obj('raw/serve_winner.run.json')['start'] and plan['trials']==list(range(4)) and plan['order']==['CASCADE-512K','LOCAL'],'density plan')
    seed=SEEDS[0];lens,ev,bank=read_bank('instruct',seed);by=partitions(lens)
    ss=sum((next(episodes(trial(seed,131072,i),lens,by))[1] for i in plan['trials']),[])
    n,pin=encoded_identity(ss,lens);tok=BPE('instruct')
    token_sha=sha(struct.pack('<%dq'%n,*(x for s in ss for x in tok.ids(s))))
    tab=Ledger()
    for s in ss:tab.step(*bank[s])
    count=sum(bool(ev[s][2]) for s in ss)
    energy=obj('raw/density_load.power.json')
    result=[]
    for mode,z in zip(plan['order'],obj('raw/density.json'),strict=True):
        check(z['mode']==mode and z['n']==n==524288 and z['pin']==pin and z['token_sha']==token_sha and z['clauses']==len(ss),'secondary pair')
        check(z['result']==(sha(tab.packed()) if mode!='LOCAL' else '') and z['proposed']==(count if mode!='LOCAL' else 0),'secondary state')
        sec,j,peak,samples=validate_meter(energy,energy['meters'][mode],n)
        result.append(dict(mode=mode,tokens=n,clauses=len(ss),padded=z['padded'],proposed=z['proposed'],batches=z['prompt_batches'],prompt_seconds=z['prompt_ns']/1e9,
            samples=samples,seconds=sec,tok_s=n/sec,watts=j/sec,tok_J=n/j,J_prompt=j,allocated_MiB=z['allocated']/1048576,
            reserved_MiB=z['reserved']/1048576,board_MiB=peak,pin=pin))
    check(result[0]['padded']==result[1]['padded'],'same secondary batch')
    return result
