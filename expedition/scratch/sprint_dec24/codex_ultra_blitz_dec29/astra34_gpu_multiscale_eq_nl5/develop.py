"""Pre-selection on a disjoint dev set. Maximize exact four-commit episodes, then commits."""
import os,sys,gc,time,json,hashlib
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import torch
import numpy as np
from inference import load,tensor,parse,corpus,release
import joint,prose,devset
from router import CANDIDATES
from models import digest,require

class Untimed:
    def measure(self,key,n,fn):
        return fn()

@torch.no_grad()
def evaluate(net,heads,seed,pool):
    raw,truth=zip(*devset.rows(seed,pool))
    data=b''.join(raw)
    flags={k:[] for k in heads}
    ids=tensor(np.frombuffer(bytearray(data),dtype='u1').reshape(-1,512))
    with torch.autocast('cuda',dtype=torch.bfloat16):
        for i in range(0,len(ids),32):
            x=ids[i:i+32]
            for k,events in parse(net,heads,x,net(x)).items():
                for gold,row in zip(truth[i:],events):
                    flags[k].append(''.join(str(int(e in row)) for e in gold))
    return dict(prompt_sha=hashlib.sha256(data).hexdigest(),flags=flags)

def run():
    p=json.loads(Path('../astra32_gpu_eq_window_nl4/PREREGISTRATION.json').read_bytes())
    pool=prose.pool(corpus(p)['validation'])
    results=[]
    for seed in p['seeds']:
        net,_,source=load(seed,'C',p)
        ids,a,b,index,target,events,pin=joint.supervision(seed)
        require(pin==p['training_pins'][str(seed)]['corpus'],'pin')
        features=joint.cache(net,ids,a,b)
        heads={}
        info={}
        for k in ('nl4',*CANDIDATES):
            r,receipt=joint.fit(seed,k,features,index,target,events,Untimed())
            require(receipt['draws']==p['training_pins'][str(seed)]['draws'],'draws')
            heads[k]=r.eval()
            info[k]={field:receipt[field] for field in ('draws','params','final')}
        data=evaluate(net,heads,seed,pool)
        require(digest(net)==source['core'],'core')
        print(seed,[(k,sum(v.count('1') for v in flags),flags.count('1111')) for k,flags in data['flags'].items()])
        results.append(dict(seed=seed,pin=pin,info=info,source=source,**data))
        del ids,features,heads,net,r
        release()
    return results

if __name__=='__main__':
    require(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1' and os.getenv('ALETHEIA_RESOURCE_GUARD_LOCK'),'guard')
    torch.cuda.set_per_process_memory_fraction(.8)
    torch.backends.cuda.matmul.allow_tf32=False
    torch.backends.cudnn.allow_tf32=False
    start=time.time_ns()
    try:
        runs=run()
    finally:
        release()
        live=torch.cuda.memory_allocated()
        print('live bytes',live)
        require(live==0,'live memory')
    Path('diag/dev.json').write_text(json.dumps(dict(runs=runs,cleanup=live,started=start,ended=time.time_ns()))+'\n')
