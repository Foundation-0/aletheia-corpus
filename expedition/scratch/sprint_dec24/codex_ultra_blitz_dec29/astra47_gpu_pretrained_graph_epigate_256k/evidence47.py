from metrics47 import *
from streams47 import *
import bisect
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
def token_audit():
    details=[]
    for m in DEPTH:
        tok=BPE(m)
        for seed in SEEDS:
            root='raw/'+m+str(seed)
            for part in ['train','validation','id','ood']:
                lens=obj(root+'.lens.json')[part] if part in ('train','validation') else obj(root+'.'+part+'.json')['lens']
                rows=list(samples(seed,part));test=[len(tok.ids(r[-1])) for r in rows]
                check(lens==test and max(lens)<=256,'BPE '+m+part)
                details.append(dict(model=m,seed=seed,split=part,n=len(rows),longest=max(lens),tokens=sum(lens),sha=sha(json.dumps(rows).encode())))
            if m=='smol':
                lens=obj(f'raw/streams{seed}.json')
                check({s:len(tok.ids(s)) for s in corpus(seed)}==lens,'stream BPE')
                check(max(len(tok.ids(s)) for s in obj(f'raw/old{seed}.json'))<=256,'shared width')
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
    check(post[1]==0 and 0<=post[2]<=5 and 0<=pre[0]<=5 and pre[1]>7400 and mem>=9*1048576,'headroom')
    check(expected=='qwen' if 'qwen' in label else expected=='smol','model tag')
    check(freeze['worker']==label and freeze['model']==expected and freeze['trainable']==0,'identity')
    check((freeze['before'],freeze['parameters'])==weights(expected) and freeze['after']==freeze['before'],'frozen tensors')
    check(run['start']<freeze['start']<freeze['end']<run['end']<post[0],'worker chronology')
def bundle(label):
    root='raw/'+label
    return [label,obj(root+'.run.json'),obj(root+'.freeze.json'),list(map(int,Path(root+'.pre_mib').read_text().split(','))),list(map(int,Path(root+'.post_mib').read_text().split())),int(Path(root+'.mem_kib').read_text()),'qwen' if 'qwen' in label else 'smol']
def workers():
    runs=[];frozen=[];last=0
    a=obj('PREREGISTRATION.json')['registered_ns'];b=obj('LOCK.json')['locked_ns'];c=obj('TEST_OPEN.json')['opened_ns']
    records=sorted((obj(f)['start'],f.name.split('.')[0]) for f in Path('raw').glob('*.run.json'))
    for start,label in records:
        args=bundle(label);_,r,f,pre,post,mem,m=args
        validate_worker(*args)
        check(start>last and (a<start<r['end']<b if label.startswith('fit_') else start>c),'serial lock')
        last=post[0];frozen.append(f)
        for name in ['guard.sh','worker47.py','design47.py','engine47.py',label.split('_')[0]+'47.py']:
            check(r['sources'][name]==digest(name),'worker source '+name)
        p=obj('raw/'+label+'.power.json');trace=p['trace']
        check(max(x[2] for x in trace)==r['board_peak'] and all(0<q<300000 and 0<w<=8192*1048576 for t,q,w in trace) and
              all(u[0]<v[0] for u,v in zip(trace,trace[1:])),'NVML trace')
        runs.append(dict(worker=label,device=r['device'],torch=r['torch'],start=start,end=r['end'],guard=r['guard'],offline=r['offline'],available_KiB=mem,
            peak=r['peak_bytes'],board_MiB=r['board_peak']/1048576,teardown=r['cleanup_bytes'],pre_MiB=pre[0],post_MiB=post[2],exit_ns=post[0]))
    return dict(WORKERS=runs,FREEZE=frozen)
def performance():
    bench=[];boundary=[];over=[]
    from workload47 import stream
    ss,es=stream(BPE('smol'))
    seq=[i for e in es for i in e.ids]
    for full,worker in [(True,'full_grid'),(False,'serve_grid')]:
        p=obj('raw/'+worker+'.power.json')
        rows=obj('raw/'+('full' if full else 'bounded')+'.json')
        check({row['key'] for row in rows if row.get('status','ok')=='ok'}==set(p['meters']),'meter keys')
        for row in rows:
            n=row['n'];status=row.get('status','ok')
            if full:
                boundary.append(dict(attempt=row['attempt'],phase=row['phase'],tokens=n,status=status,allocated_MiB=row['allocated']/1048576,
                    reserved_MiB=row['reserved']/1048576,elapsed=row['elapsed_ns']*1e-9,error=row.get('error','')))
                if status=='OOM':check('out of memory' in row['error'].lower(),'OOM proof');continue
            else:
                check(row['pin']==sha(struct.pack('<%dq'%n,*(seq*(1+n//len(seq)))[:n])),'throughput input')
            data=p['meters'][row['key']];r=len(data['intervals'])
            t,j,peak,num=integrate(p['trace'],data['intervals'])
            check(data['seconds']==t and data['joules']==j and data['samples']==num and data['tokens']==r*n and data['nvml_avg_power_w']==j/t,'meter replay')
            if full and row['phase']!='grid':continue
            bench.append(dict(mode='FULL' if full else row['mode'],tokens=n,clause_count=row.get('clauses',''),padded=row.get('padded',n),
                runs=r,samples=num,seconds=t/r,tok_s=n*r/t,us_tok=t*1e6/(n*r),watts=j/t,tok_J=n*r/j,J_prompt=j/r,
                allocated_MiB=row['allocated']/1048576,reserved_MiB=row['reserved']/1048576,board_MiB=peak,kv_MiB=n*40960/1048576 if full else 0))
    ix={(r['mode'],r['tokens']):r for r in bench}
    for n in (4096,16384,32768,65536,131072,262144):
        g=ix['GATE',n];l=ix['LOCAL',n];r=ix['ROLL',n]
        check(g['padded']==l['padded'] and g['clause_count']==l['clause_count'],'paired work')
        over.append(dict(tokens=n,wall_pct=100*(g['seconds']/l['seconds']-1),memory_pct=100*(g['allocated_MiB']/l['allocated_MiB']-1),
            energy_pct=100*(g['J_prompt']/l['J_prompt']-1),vs_roll_pct=100*(g['seconds']/r['seconds']-1)))
    lo=0;hi=2048
    for r in boundary:
        if r['phase']=='recheck':continue
        check(r['tokens']==(hi if r['phase']=='grid' else (lo+hi)//2),'search')
        if r['status']=='ok':
            lo=r['tokens']
            if r['phase']=='grid':hi*=2
        else:hi=r['tokens']
    check(hi==lo+1 and [r['tokens'] for r in boundary[-2:]]==[lo,hi],'bracket')
    return dict(SERVING=bench,OOM=boundary,OVERHEAD=over)

def check_exports():
    """Compare the standalone parity weights to the locked tensor storages without unpickling."""
    import zipfile
    choices=obj('LOCK.json')['choices']
    for seed in SEEDS:
        name='smol'+str(seed)
        root=f'raw/parity{seed}'
        c=choices[name];k=c['layer'];j=c['variant']
        with zipfile.ZipFile(f'raw/{name}.pt') as z:
            def block(i):
                data=z.read(name+'/data/'+str(i))
                if i>=20:return data
                check(len(data)%32==0,'weight extent')
                n=len(data)//32
                return data[k*n:(k+1)*n]
            start,end=[(0,4),(4,10),(10,14),(14,20)][j]
            check(b''.join(block(i) for i in range(start,end))==Path(root+'.weights').read_bytes(),'selected head export')
            check(b''.join(block(i) for i in range(20,25))==Path(root+'.tagger').read_bytes(),'pointer export')
