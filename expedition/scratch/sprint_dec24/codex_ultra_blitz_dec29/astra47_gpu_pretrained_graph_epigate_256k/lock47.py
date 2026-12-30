import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from metrics47 import *
if __name__=='__main__':
    models=sys.argv[1:] or ['smol','qwen']
    for m in models:
        run=obj('raw/fit_'+m+'.run.json')
        check(run['state']=='ok' and run['cleanup_bytes']==0,'worker')
    lock,layers=selection(models)
    table('VALIDATION.csv',layers)
    dump('LOCK.json',dict(lock,locked_ns=time.time_ns()),True)
    for k,v in lock['choices'].items():print(k,v)
