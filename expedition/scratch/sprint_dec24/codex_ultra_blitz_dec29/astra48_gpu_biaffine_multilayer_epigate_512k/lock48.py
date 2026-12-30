import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from metrics48 import *
def phase():
    check(not Path('TEST_OPEN.json').exists(),'already opened')
    check(digest('PREREGISTRATION.json')==Path('PREREGISTRATION.sha256').read_text().split()[0],'seal')
    for m in paths:
        check(any(obj(f)['state']=='ok' and obj(f)['cleanup_bytes']==0 and list(map(int,Path(str(f).replace('.run.json','.post_mib')).read_text().split()))[1:] in [[0,mib] for mib in range(6)]
                  for f in Path('raw').glob('fit_'+m+'*.run.json')),'fit '+m)
    lock,validation=selection()
    if sys.argv[1]=='lock':
        table('VALIDATION.csv',validation)
        dump('LOCK.json',dict(lock,locked_ns=time.time_ns()),True)
        print(lock['scores'],lock['winner'],digest('LOCK.json'))
    elif sys.argv[1]=='open':
        check(lock=={k:v for k,v in obj('LOCK.json').items() if k!='locked_ns'} and digest('LOCK.json')==Path('LOCK.sha256').read_text().split()[0],'lock')
        dump('TEST_OPEN.json',dict(lock=digest('LOCK.json'),opened_ns=time.time_ns()),True)
        print(digest('TEST_OPEN.json'))
    else:raise ValueError('lock or open')
if __name__=='__main__':phase()
