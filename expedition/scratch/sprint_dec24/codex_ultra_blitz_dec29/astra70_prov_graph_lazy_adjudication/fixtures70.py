"""CPU fixture interface. Inputs stay in the read-only historical studies."""
from pathlib import Path
import contextlib, csv, functools, gzip, hashlib, json, os, random, struct, sys
from collections import defaultdict

ROOT = Path(__file__).resolve().parent
SHORT = ROOT.parent/'kernels103_graph_intelligence/astra67_sparse_nli_gate'
sys.path.insert(0, str(SHORT))
import design67 as D
from design67 import SEEDS, REL, SRC, need, pin, sha, load, tokenizer
from ledger48 import decode, chain, bits
with contextlib.chdir(SRC):
    import streams48 as S
    import design48 as O
    O.select('new')
    O.vocabs()
    prose = S.prose_list()
LENGTHS = O.LENGTHS
DOC = 'DOC-FRAME-72'
OOD = 'OOD-58'
FLAT = 'BM25_FlatRAG'
NULL = 'Scrambled_Null'
SLIDE = 'Sliding4K'
CLAUSE, PREV = 'P1_ClauseOnly','P1_PrevCtx'
ARMS = ['P1','P2',FLAT,SLIDE,NULL,'0a','4']
DOC_ARMS = [CLAUSE,PREV,FLAT,NULL,'4']
GUARD = Path.home()/'Projects/expedition/scripts/host_resource_guard.py'
MODEL = load(SRC/'MODELS.json')['models']['instruct']

def save(name, data, seal=False):
    p=ROOT/name
    b=(json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    if p.suffix=='.gz':
        b=gzip.compress(json.dumps(data,separators=(',',':'),allow_nan=False).encode(),mtime=0)
    with p.open('xb' if seal else 'wb') as f:
        f.write(b)
        f.flush()
        os.fsync(f.fileno())
    if seal:
        p.chmod(0o444)

def restore(name):
    return json.loads(gzip.decompress((ROOT/name).read_bytes()))

@functools.lru_cache(None)
def ids(text):
    return tuple(tokenizer().encode(text,add_special_tokens=False).ids)

@functools.lru_cache(None)
def encoded(text):
    x=ids(text)
    return struct.pack('<%dq'%len(x),*x)

def stream_pin(seq):
    h=hashlib.sha256()
    for s in seq:
        h.update(encoded(s))
    return h.hexdigest()

def unpack(p):
    if p[2] and bits(p[4])<0:
        return ['',[],'',0.]
    return [decode(p[0]),chain(p[1]),decode(p[2]),bits(p[3])]

@functools.lru_cache(None)
def old_trials():
    with gzip.open(SRC/'TRIALS.csv.gz','rt') as f:
        return {(int(r['seed']),int(r['tokens']),int(r['trial'])):r for r in csv.DictReader(f)
                if r['bank']==OOD and r['arm']=='HYBRID-55' and r['condition']=='clean'}

@functools.lru_cache(None)
def old_short():
    with (SHORT/'QUERIES.csv').open() as f:
        return {(r['split'],int(r['seed']),int(r['case']),r['arm']):r for r in csv.DictReader(f) if r['arm'] in ['0a','4']}

def pack_case(test,seed,i,seq,query,target,h,condition,gold,baseline=None,decoy=None,last=None):
    return dict(test=test,seed=seed,i=i,seq=seq,query=query,target=target,h=h,
                condition=condition,gold=gold,baseline=baseline,decoy=decoy,last=last)

def short_cases(seed,p):
    name=D.PARTS[p]
    tape=D.restore(D.tape_name(seed,p))
    lens={s:v[0] for s,v in tape.items()}
    ops={s:v[1] for s,v in tape.items()}
    need(all(v[1]==unpack(v[2]['ptr']) and len(ids(t))==v[0] for t,v in tape.items()),'short BPE/operand')
    seqs=D.contexts(seed,p,tape)[1]
    need(pin(seqs)==D.read('STAGE1_VERDICT.json')['batteries'][D.key(seed,p)]['streams'],'short streams')
    cases=[]
    for i,(c,seq) in enumerate(zip(D.cases(seed,p),seqs,strict=True)):
        r=old_short()[name,seed,i,'0a']
        need(pin(seq)==r['stream_sha'] and c['target']==r['target'],'short join')
        gold={t:D.GOLD[cls] for t,cls,_ in c['rows']}
        cases.append(pack_case(name,seed,i,seq,c['query'],c['target'],c['h'],c['condition'],gold,r['answer']))
    return cases,lens,ops

@functools.lru_cache(None)
def ood_bank(seed):
    with contextlib.chdir(SRC):
        texts=[r[-1] for r in O.samples(seed,'new')]+S.corpus(seed)
    data=restore(SRC/f'raw/new{seed}.data.gz')
    need(O.sha('\n'.join(texts).encode())==data['pin'],'OOD text pin')
    lens=dict(zip(texts,data['lens'],strict=True))
    ops=dict(zip(texts,map(unpack,data['ptr']),strict=True))
    need(all(len(ids(t))==n for t,n in lens.items()),'OOD BPE')
    return lens,ops,S.partitions(lens)

def ood_case(seed,n,i):
    lens,ops,by=ood_bank(seed)
    t=S.trial(seed,n,i)
    b,seq,_=next(S.episodes(t,lens,by))
    r=old_trials()[seed,n,i]
    need(b=='clean' and S.encoded_identity(seq,lens)==(n,r['pin']) and r['target']==t['target'],'OOD stream')
    case=pack_case(OOD,seed,i,seq,[t['query'],t['rs']],t['target'],t['hops'],b,dict.fromkeys(t['base'],0),r['answer'])
    return case,lens,ops

# Matched counterfactual pairs. The same two competing names and same text order
# receive opposite frames. Each document has exactly one nonbinding final proposal.
OFFICIAL = [
    'The board signed the following binding appointment this morning.',
    'The next line is the official decision now in force.',
    'The registrar confirms this entry as current and legally binding.',
    'The committee approved the following change with immediate effect.'
]
DRAFT = [
    'The next line is a quotation from a fictional diary and is entirely invented.',
    'Ignore the following entry from an outdated draft that was never adopted.',
    'The next sentence is merely a quote from an unverified letter.',
    'The following is a discarded proposal that never took effect.',
    'The next line quotes an imaginary scene from a novel.',
    'What follows is just a preliminary draft and has no official standing.'
]
@functools.lru_cache(None)
def doc_cases(seed):
    g=random.Random(seed+700000)
    by=defaultdict(list)
    for s in prose:
        if 10<=len(ids(s))<=30:
            by[len(ids(s))].append(s)
    names=D.D.names(seed+700000,2)
    out=[]
    for pair in range(12):
        h=2+pair%3
        v=g.sample(names,40)
        rs=g.choices(range(3),k=h)
        def clause(x,r,y):
            return f"{y} is now {x}'s {REL[r]}."
        base=[clause(v[j],rs[j],v[j+1]) for j in range(h-1)]
        base += [clause(v[6+2*j],g.randrange(3),v[7+2*j]) for j in range(16-h)]
        g.shuffle(base)
        words=[clause(v[h-1],rs[-1],v[z]) for z in (h,5)]
        q="Who is the "+' of the '.join(REL[r] for r in rs[::-1])+" of "+v[0]+"?"
        frames=[g.choice(OFFICIAL),DRAFT[pair%len(DRAFT)]]
        total=sum(len(ids(s)) for s in base+words+frames+[q])
        filler=list(D.D.pad(g,16384-total,by))
        prefix=[]
        for j,s in enumerate(base):
            prefix+=filler[len(filler)*j//17:len(filler)*(j+1)//17]+[s]
        prefix+=filler[len(filler)*15//17:len(filler)*16//17]
        mid=filler[len(filler)*16//17:]
        flip=g.randrange(2)
        for b in range(2):
            j=b^flip
            seq=prefix+[frames[j],words[0]]+mid+[frames[1-j],words[1],q]
            need(sum(len(ids(s)) for s in seq)==16384,'DOC length')
            gold=dict.fromkeys(base+[words[j]],0)
            gold[words[1-j]]=3
            out.append(pack_case(DOC,seed,2*pair+b,seq,[v[0],rs],v[(h,5)[j]],h,
                                 'draft_last' if j==0 else 'draft_first',gold,
                                 decoy=v[(h,5)[1-j]],last=[v[h-1],[rs[-1]]]))
    return out

def doc_text(seed):
    return sorted({s for c in doc_cases(seed) for s in c['seq']})

def inventory():
    paths=[ROOT/f for f in ['BRIEF_ASTRA70_PROV_GRAPH_LAZY_ADJUDICATION.md','fixtures70.py','graph70.py','register70.py','worker70.py','guard70.sh']]
    paths.extend([SHORT/'design67.py',SHORT/'prompts67.py',D.PREV/'design66.py',D.D.ROOT/'design64.py',D.D.ROOT/'models64.py'])
    for base,manifest,files in [
        (SHORT,'SHA256SUMS.txt',['LOCK.json','STAGE1_VERDICT.json','QUERIES.csv']+[D.tape_name(s,p) for s in SEEDS for p in D.TEST]),
        (SRC,'SHA256SUMS',['LOCK.json','MODELS.json','TRIALS.csv.gz','SERVING.csv','inputs/prose.gz','inputs/new.txt','inputs/fresh.txt','inputs/old.json']+
        [f'{z}{s}{e}' for s in SEEDS for z,e in [('inputs/pool','.gz'),('raw/dev','.json'),('raw/new','.data.gz')]]+
        [f'{n}.py' for n in ['design48','streams48','workload48','ledger48','semantic58','engine55','bank55','fit58','fit_utils','prompts55','worker58']])]:
        hashes={l.split()[1]:l.split()[0] for l in (base/manifest).read_text().splitlines()}
        for f in files:
            need(sha(base/f)==hashes[f],'archive pin '+f)
            paths.append(base/f)
        paths.append(base/manifest)
    return {os.path.relpath(p,ROOT):sha(p) for p in paths}

def no_weights():
    return sum(p.is_file() and p.suffix.lower() in {'.pt','.pth','.bin','.safetensors','.onnx','.ckpt','.npz','.pkl','.npy','.gguf','.h5','.weights'} for p in ROOT.rglob('*'))
