import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bank54 import *
from diagnostic54 import D
def plan():
    prior=obj(D/'PREREGISTRATION.json')
    check(digest(D/'PREREGISTRATION.json')==(D/'PREREGISTRATION.sha256').read_text().split()[0],'archive')
    files={f:h for f,h in prior['inputs'].items() if f.startswith(('../astra44','../astra38'))}
    for f in ['design48.py','streams48.py','workload48.py','fixtures48.py','causes48.py','pressure48.py','ledger48.cu','ledger48.py']:
        check(digest(f)==digest(D/f),'generator '+f)
    for f in files:check(digest(f)==files[f],f)
    for f in 'PROTOCOL.md register54.py MODELS.json guard.sh worker54.py fit52.py fit54.py engine52.py engine54.py prompt52.py bank54.py quarantine54.py SNOWBALL.json stem_audit54.py diagnostic_filter.py shadow54.py diagnostic54.py DIAGNOSTIC.json SHADOW.json SHADOW_STRICT.json design48.py streams48.py workload48.py fixtures48.py causes48.py pressure48.py ledger48.cu ledger48.py compile.sh build/ledger48.so'.split():files[f]=digest(f)
    return dict(inputs=files,quarantine=quarantine(),seeds=list(SEEDS),lengths=list(LENGTHS),prompts=PROMPTS,**obj('MODELS.json'))
if __name__=='__main__':
    p=plan(); dump('PREREGISTRATION.json',dict(p,registered_ns=time.time_ns()),True)
    print('preregistered',digest('PREREGISTRATION.json'))
