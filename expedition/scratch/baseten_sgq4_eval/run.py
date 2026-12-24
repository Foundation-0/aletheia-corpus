"""Offline entry point for a private, externally time-limited Baseten job."""
import json,sys,time,os,signal
from pathlib import Path
import hashlib
ROOT=Path(__file__).resolve().parent
def sha(b): return hashlib.sha256(b).hexdigest()
def plan(): return map(json.loads,(ROOT/"prompts.jsonl").read_text().splitlines())

def generate(predict,f,deadline):
    prompts=list(plan())
    if sha(json.dumps(prompts,sort_keys=True).encode())!='f51de6e2066deb6d613c0717bf748b63580e92fde37001d4fb352266259410ca':
        raise ValueError('prompt drift')
    for i in [0,*range(64,1600,64)]:
        batch=prompts[i:i+64]
        start=time.monotonic()
        for m in (1024,2048):
            if time.monotonic()>=deadline: raise TimeoutError
            result=predict(dict(max_tokens=m,batch=batch))['rows']
            for p,r in zip(batch,result,strict=True):
                if (r['seed'],r['record_id'],r['max_tokens'])!=(p['seed'],p['record_id'],m):
                    raise ValueError('misaligned')
                print(json.dumps(r,ensure_ascii=False),file=f)
            f.flush()
        if i==0 and time.monotonic()+24*(time.monotonic()-start)>deadline:
            raise TimeoutError('eight-target pilot too slow')

if __name__=='__main__':
    if os.environ.get('LPI102_BOUNDED_JOB')!='1': sys.exit('Requires externally capped Baseten job')
    signal.alarm(3300)
    deadline=time.monotonic()+3240
    sys.path.insert(0,str(ROOT/'truss'))
    from model.model import Model
    model=Model(ROOT/'truss/data')
    try:
        model.load()
        with (ROOT/'generations.jsonl').open('x') as f:
            generate(model.predict,f,deadline)
    finally:
        if hasattr(model,'llm'):
            shutdown=getattr(model.llm.llm_engine,'shutdown',None)
            if shutdown: shutdown()
