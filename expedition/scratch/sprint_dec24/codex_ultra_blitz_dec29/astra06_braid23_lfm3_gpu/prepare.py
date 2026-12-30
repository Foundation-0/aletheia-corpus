"""CPU-only source registration. Never scores a model."""
from pathlib import Path
import hashlib, json, random, re, io, tokenize, sys
import pyarrow.parquet as pq
from tokenizers import Tokenizer
H=Path.home()
hub=H/'.cache/huggingface/hub'
out=Path(__file__).resolve().parent
study=out/'../../gpu_strike20_gauss_seidel_deconv/deliverable'
rel=H/'hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2'
teacher=hub/'models--LiquidAI--LFM3-1.7B/snapshots/f72dfe953f534820b0cbbbff63b003fd2d43ced5'
base=H/'.cache/strike18-lfm3/A.safetensors'
def sha(f):
    with f.open('rb') as fp: return hashlib.file_digest(fp,'sha256').hexdigest()
def digest(v):
    return hashlib.sha256(json.dumps(v,separators=(',',':'),sort_keys=True).encode()).hexdigest()
def check(v):
    if not v: raise ValueError('source integrity')
def record(name,data):
    b=(json.dumps(data,indent=2,sort_keys=True,ensure_ascii=True)+'\n').encode()
    if name.exists(): check(name.read_bytes()==b)
    else: name.write_bytes(b)
    return sha(name)
tok=Tokenizer.from_file(str(rel/'tokenizer.json'))
def encode(s): return tok.encode(s,add_special_tokens=False).ids
def grams(x,n=8): return set(zip(*(x[i:] for i in range(n))))
old=json.loads((base.parent/'data.json').read_text())
old8=set()
for seq in old['cal']+sum(old['eval'].values(),[]): old8.update(grams(seq))
D=out/'plans'
plans=[]
for name,seed,domain,root,family,lex,rule in [
 ('wiki',6109,'English encyclopedia','Salesforce/wikitext','wikitext-2-raw-v1','whitespace word boundaries','official splits, one random word start per paragraph, exclude first 250 test rows'),
 ('python',6263,'Python source','google-research-datasets/mbpp','full-task-id','Python tokenize.NAME','official disjoint task ids, def or import starts, code field only'),
 ('arabic',6407,'Arabic historical pharmacology','hozifa1/islamic-scientific-heritage','Ibn al-Baytar al-Jami thirds','Arabic letter run starts','one full_text, 256-character blocks in separate 60/20/20 percent bands')]:
    rng=random.Random(seed)
    files={}; wins=[]; used=set(old8); split_hash={}; wids=set()
    for split,num in zip(['train','validation','test'],[48,8,8]):
        if name=='arabic':
            f=next(H.glob('hf-datasets/islamic-scientific-heritage-text/01_medicine/diya*/*/ibn_al_baytar_jamic_mufradat.jsonl'))
            doc=json.loads(f.read_text())['full_text']
            a,b={'train':(0,6),'validation':(6,8),'test':(8,10)}[split]
            rows=[(j,doc[j:j+256]) for j in range(len(doc)*a//10,len(doc)*b//10-256,256)]
        else:
            f=next(hub.glob('datasets--'+root.replace('/','--')+'/snapshots/*/'+('full' if name=='python' else family)+'/'+split+'-*.parquet'))
            data=pq.read_table(f).to_pylist()
            rows=[(i,r['text']) for i,r in enumerate(data) if len(r.get('text',''))>380 and (split!='test' or i>=250)] if name=='wiki' else [(r['task_id'],r['code']) for r in data]
        key=str(f.relative_to(H)); files[key]=sha(f); rng.shuffle(rows)
        batch=[]
        for idx,s in rows:
            if name=='wiki':
                starts=[m.start() for m in re.finditer(r'\S+',s[:len(s)//4])]
            elif name=='python':
                try: starts=[len(''.join(s.splitlines(True)[:t.start[0]-1]))+t.start[1] for t in tokenize.generate_tokens(io.StringIO(s).readline) if t.type==tokenize.NAME and t.string in ('def','import') and t.start[1]==0]
                except (tokenize.TokenError,SyntaxError): continue
            else: starts=[m.start() for m in re.finditer('[ء-ي]+',s[:50])]
            if not starts: continue
            start=min(starts) if name=='python' else rng.choice(starts)
            ids=encode(s[start:])[:64]
            if len(ids)!=64 or used & grams(ids): continue
            id_key=idx if name!='wiki' else (split,idx)
            check(id_key not in wids); wids.add(id_key)
            used.update(grams(ids))
            batch.append(dict(split=split,file=key,record=idx,start_char=start,ids=ids))
            if len(batch)==num: break
        print(name,split,len(batch),flush=True); check(len(batch)==num)
        split_hash[split]=digest(batch); wins.extend(batch)
    plan=dict(name=name,seed=seed,domain=domain,root=root,split_family=family,source_lexer=lex,sampling=rule,
        files=files,windows=wins,split_digests=split_hash,model_tokenizer=sha(rel/'tokenizer.json'),
        primary='mean forward KL raw minus frozen v2, 8 untouched test windows, 64 targets each; local receiver fit on 48 train only, validation descriptive, independent cold replay',
        analysis_unit={'wiki':'paragraph','python':'Python problem','arabic':'text block'}[name])
    if name=='wiki':
        # Additional fixed benchmark for the separate Savant gate, outside primary windows.
        stream=encode('\n\n'.join(r['text'] for r in data))
        extra=[]
        for width,n in [(256,8),(512,32)]:
            for j in range(20000,len(stream)-width, width):
                ids=stream[j:j+width]
                if grams(ids)&used: continue
                used.update(grams(ids)); extra.append(dict(start=j,ids=ids))
                if sum(len(e['ids'])==width for e in extra)==n: break
        check(len(extra)==40)
        plan['supplement']=extra
    plan['study']=digest(plan)
    pin=record(D/(name+'.json'),plan)
    plans.append({k:v for k,v in plan.items() if k not in ('windows','supplement')}|dict(plan_sha256=pin))
sys.path.insert(0,str((out/'../../portal_enuminous/inbound_upgrades').resolve()))
import lineage_applicability_gate as leg
def gate(rows):
    xs=[leg.Evidence(str(i),leg.Source(p['root'],digest(p['files']),p['seed'],p['model_tokenizer'],p['split_family'],p['study']),1,True,(('source',),)) for i,p in enumerate(rows)]
    g=leg.assess(xs,{'source':'verified'})
    return [g.effective_lineages,g.status]
g=gate(plans); dup=gate(plans[:1]*3); check(g==[3,'accepted'] and dup==[1,'vetoed_single_lineage'])
print(g,dup,flush=True)
pins={str(f.relative_to(H)):sha(f) for f in [base,teacher/'model.safetensors',teacher/'config.json',rel/'model.safetensors',rel/'config.json',rel/'lut4.py',rel/'tokenizer.json',rel.with_name(rel.name[:-3])/'model.safetensors',base.parent/'data.json',H/'.cache/lfm3-gs20/M2.safetensors']}
check(pins[str(base.relative_to(H))]==json.loads((study/'pins.json').read_text())['base'])
check(sha(study/'runtime.py')==sha(rel/'lut4.py'))
record(D/'sources.json',dict(lineages=plans,pins=pins,upstream_gate_with_unit_gain=g,upstream_clone=dup,
   upstream_gate_sha256=sha(Path(leg.__file__)),preparer=sha(Path(__file__))))
