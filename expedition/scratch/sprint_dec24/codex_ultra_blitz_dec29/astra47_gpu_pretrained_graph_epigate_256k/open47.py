import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from metrics47 import *
if __name__=='__main__':
    lock=obj('LOCK.json')
    check(digest('LOCK.json')==Path('LOCK.sha256').read_text().split()[0] and lock['preregistration']==digest('PREREGISTRATION.json'),'pins')
    check(all(digest(f)==h for f,h in lock['artifacts'].items()),'weights')
    dump('TEST_OPEN.json',dict(lock=digest('LOCK.json'),opened_ns=time.time_ns()),True)
