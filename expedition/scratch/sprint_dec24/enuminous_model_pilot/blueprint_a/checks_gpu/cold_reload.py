"""Offline, independent logit check. No imports of either preregistered script."""
import os, json, hashlib, gzip, collections
from pathlib import Path
if os.environ.get('CUDA_VISIBLE_DEVICES') != '' or os.environ.get('HF_HUB_OFFLINE') != '1':
    raise RuntimeError("Expected offline CPU mode")
os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")
import numpy as np
import pyarrow.parquet as pq
from safetensors import safe_open
from safetensors.numpy import load_file

def check(condition, label):
    if not condition:
        raise RuntimeError(label)

def sha(path):
    with path.open('rb') as fp:
        return hashlib.file_digest(fp,'sha256').hexdigest()

here = Path(__file__).resolve().parent.parent
cfg = json.loads((here/'stage1_a.json').read_bytes())
root = Path(cfg['output'])
base = Path(cfg['base']['snapshot'])
frozen = json.loads((root/'freeze.json').read_bytes())
ref = 'grad_only'
treat = 'rsi_coord'
control = 'uniform_search'
for filename in ('vocab.json','model.safetensors'):
    check(sha(base/filename) == cfg['base']['sha256'][filename], filename)
vocab = json.loads((base/'vocab.json').read_bytes())
ids = []
extra = 256
for b in range(256):
    if 33<=b<=126 or 161<=b<=172 or b>=174:
        token = chr(b)
    else:
        token = chr(extra)
        extra += 1
    ids.append(vocab[token])
check(ids == frozen['base']['byte_ids'], 'byte ordering')
with safe_open(str(base/'model.safetensors'), framework='pt', device='cpu') as weights:
    projection = weights.get_slice('model.embed_tokens.weight')[:256].float().numpy()[ids]
check(np.isfinite(projection).all(), 'projection')
models = {}
for arm in (ref, control, treat):
    path = root/(arm+'.safetensors')
    check(sha(path)==frozen['models'][arm],arm)
    state = load_file(str(path))
    a,b = state['A'],state['B_folded']
    check((a.shape,b.shape)==((8,1536),(256,8)) and all(x.dtype==np.float32 and np.isfinite(x).all() for x in (a,b)),arm)
    models[arm]=(a,b)
ga,gb = models[ref]

def labels_for(name, lock):
    source = here.parent/'studies'/(name+'.json')
    check(sha(source)==lock['input_plan'],name)
    plan=json.loads(source.read_bytes())
    src=Path(plan['path'])
    check(sha(src)==lock['artifact'],name)
    field=plan['field']
    if src.suffix=='.gz':
        def lines():
            with gzip.open(src,'rb') as fd:
                for row in fd:
                    yield json.loads(row)[field]
        records=lines()
    else:
        records=pq.read_table(src, columns=[field],use_threads=False)[field].to_pylist()
        if plan['order']=='reverse':
            records.reverse()
    unique={}
    for text in records:
        raw=text.encode()
        if len(raw)<129:
            continue
        i={'center':(len(raw)-129)//2,'prefix':0,'suffix':len(raw)-129}[plan['cut']]
        unique[raw[i:i+129]]=True
        if len(unique)>max(lock['indices']):
            break
    windows=list(unique)
    sample=b''.join(windows[i] for i in lock['indices'])
    check(hashlib.sha256(sample).hexdigest()==lock['selected'],name+' windows')
    return np.frombuffer(sample,dtype='u1').reshape(96,129)[:,1:]

report={'studies':{},'max_abs_logit_diff':0.0,'logits_checked':0,'finite':True}
for name,lock in cfg['studies'].items():
    labels=labels_for(name,lock)
    receipt=json.loads((root/(name+'.json')).read_bytes())
    path=root/(name+'.features.safetensors')
    check(sha(path)==receipt['features_sha256'],name+' features')
    hidden=load_file(str(path))['hidden']
    check(hidden.shape==(96,128,1536) and hidden.dtype==np.float32 and np.isfinite(hidden).all(),name)
    scores={}
    winners={}
    result={'arms':{},'transitions_to_rsi':{}}
    for arm,(a,b) in models.items():
        expected_b=gb*np.asarray(frozen['gains'][arm],dtype='f4')
        check(np.array_equal(ga,a) and np.array_equal(expected_b,b),arm+' gains')
        digest=hashlib.sha256()
        delta=0.0
        rows=[]
        hits=[]
        preds=[]
        for h,y in zip(hidden,labels,strict=True):
            reconstructed=(h@projection.T)+(h@ga.T)@expected_b.T
            actual=(h@projection.T)+(h@a.T)@b.T
            check(np.isfinite(actual).all() and np.isfinite(reconstructed).all(),arm+' logits')
            delta=max(delta,float(abs(actual-reconstructed).max()))
            digest.update(actual.astype('<f4',copy=False).tobytes())
            report['logits_checked']+=actual.size
            pred=actual.argmax(1)
            conf=np.float32(1)/np.exp(actual-actual.max(1)[:,None]).sum(1)
            status=np.where(conf>=np.float32(.67),np.where(pred==y,'C','W'),'A')
            rows.append([int((status=='C').sum()),int((status=='W').sum())])
            hits.extend(status.tolist())
            preds.extend(pred.tolist())
        check(digest.hexdigest()==receipt['logits_sha256'][arm] and rows==receipt['rows'][arm] and delta<=1e-5,arm+' replay')
        result['arms'][arm]=dict(logits_sha256=digest.hexdigest(),matches_frozen_hash=True,rows_matched=len(rows),max_abs_logit_diff=delta)
        report['max_abs_logit_diff']=max(delta,report['max_abs_logit_diff'])
        scores[arm]=hits
        winners[arm]=np.array(preds)
    for arm in (control,ref):
        transitions=collections.Counter(x+'>'+y for x,y in zip(scores[arm],scores[treat],strict=True))
        both=(np.array(scores[arm])!='A')&(np.array(scores[treat])!='A')
        changed=winners[arm]!=winners[treat]
        result['transitions_to_rsi'][arm]=dict(counts=dict(transitions),winner_changes=int(changed.sum()),winner_changes_both_emitting=int((changed&both).sum()))
    report['studies'][name]=result
print(json.dumps(report,indent=2,sort_keys=True,allow_nan=False))
