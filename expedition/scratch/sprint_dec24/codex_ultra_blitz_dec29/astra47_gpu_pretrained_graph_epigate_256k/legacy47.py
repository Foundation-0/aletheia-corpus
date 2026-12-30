from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from design47 import *
from collections import defaultdict,Counter
def store(f,items):
    with gzip.GzipFile(f,'wb',compresslevel=4,mtime=0) as fp:
        for item in items:fp.write(json.dumps(item,separators=(',',':')).encode()+b'\n')
def load(f):
    with gzip.open(f,'rb') as fp:
        for row in fp:yield json.loads(row)
def history(seed):
    check(Path('TEST_OPEN.json').exists(),'opening')
    plan=obj(OLD/'PREREGISTRATION.json')
    vocab=design.names(plan)
    pool=prose.pool(design.split(plan,'test'))
    pins={s[66:]:s[:64] for s in (OLD/'SHA256SUMS').read_text().splitlines()}
    for t,pairs in zip(design.LONG,plan['long']['pairs']):
        f=f'raw/L{seed}-{t}.gz'
        check(digest(OLD/f)==pins[f],'native pin')
        with gzip.open(OLD/f,'rb') as fp:prior=json.load(fp)
        for task,cell in zip(design.TASKS,prior['cells'],strict=True):
            check(cell['task']==task,'order')
            examples=list(design.generate(seed+580000,t,task,pool,vocab,count=pairs))
            for branch,rows in enumerate(cell['data']):
                for i,((x,m),row) in enumerate(zip(examples,rows,strict=True)):
                    labels=[]
                    if branch:x,labels=clauses.poison(x,m,vocab,i//2)
                    check(sha(x)==row['pin'],'parent mismatch')
                    ev=[]
                    for e in row['events']:
                        j=e[0]
                        start=max(x.rfind(bytes([c]),0,j) for c in b'.!?\n')+1
                        s=x[start:j+1].decode().strip(' \t') if e[3] else ''
                        cue=next((z[-1] for z in labels if z[:4]==e[:4]),'')
                        ev.append([*e[:5],s,cue])
                    parent={k:[row['spans'][k],int(bytes.fromhex(row['out'][k]).startswith(m['target'].encode()))] for k in ['FIFO-32','SPANCONF-32','EPIGATE-SPAN-32']}
                    yield [t,task,i,branch,sha(x),m['target'],len(m['gold'][-1][2]),parent,ev]
def prepare():
    for seed in SEEDS:
        index={}
        def gen():
            for row in history(seed):
                for e in row[-1]:
                    e[5]=index.setdefault(e[5],len(index)) if e[3] else -1
                yield row
        store(f'raw/old{seed}.gz',gen())
        dump(f'raw/old{seed}.json',list(index))
        print(seed,len(index),max(map(len,index)),flush=True)
if __name__=='__main__':prepare()
