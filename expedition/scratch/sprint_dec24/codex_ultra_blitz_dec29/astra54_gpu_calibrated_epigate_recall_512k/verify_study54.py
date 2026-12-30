"""Offline deterministic re-derivation. No external Python packages."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from release54 import *
from figure54 import figure
def verify():
    check_environment()
    validate_release();cleaned()
    t=get_tables()
    check(Path("PAIRED_512K.svg").read_text()==figure(t),"paired figure")
    mutations=obj('MUTATIONS.json')
    count=verify_mutations(mutations)
    if os.environ.get('ASTRA54_CAPTURE')=='1':
        check(not any(Path(f).exists() for f in ['R4_PARITY.json',REPORT,'GATES.csv']),'first capture only')
    else:
        runs=obj('R4_PARITY.json')
        modes=check_r4(runs)
        t['GATES']=gate_rows(t,count,modes)
        from paper54 import report
        check(Path(REPORT).read_text()==report(t,mutations,runs),'report reproduction')
    for name,rows in t.items():verify_table(name,Path(name+'.csv').read_bytes(),rows)
    check({p.stem for p in Path('.').glob('*.csv')}==set(t),'table coverage')
    check_environment()
    print('ASTRA54 verified',len(t['WORKERS']),'workers,',len(t['LIVE']),'branches,',sum(r['clauses'] for r in t['LIVE']),'actions, WEIGHTS=0')
if __name__=='__main__':verify()
