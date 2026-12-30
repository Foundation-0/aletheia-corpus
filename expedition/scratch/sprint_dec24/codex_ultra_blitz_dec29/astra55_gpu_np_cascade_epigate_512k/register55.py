"""Seal both evaluation designs and every development input before fitting."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bank55 import *
INPUTS='PROTOCOL.md register55.py MODELS.json guard.sh worker55.py fit_utils.py fit55.py engine55.py routing55.py prompts55.py bank55.py calibration55.py metrics48.py design48.py streams48.py workload48.py fixtures48.py causes48.py pressure48.py ledger48.cu ledger48.py compile.sh'.split()
INPUTS+=['inputs/'+s for s in ['old.json','prose.gz','fresh.txt','english.gz']+['pool'+str(s)+'.gz' for s in SEEDS]]
def plan(local=False):
    return dict(inputs={f:digest(f) for f in INPUTS},quarantine=quarantine(local),seeds=list(SEEDS),lengths=list(LENGTHS),prompts=PROMPTS,**obj('MODELS.json'))
if __name__=='__main__':
    check(not list(Path('raw').glob('*.run.json')),'no prior experiments')
    Path('raw/fresh').mkdir(exist_ok=True)
    p=plan(True)
    dump('PREREGISTRATION.json',dict(p,registered_ns=time.time_ns()),True)
    print('preregistered',digest('PREREGISTRATION.json'))
