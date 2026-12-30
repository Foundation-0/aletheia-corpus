from streams47 import *
from ledger47 import event
from collections import Counter
import struct
def detail(tables):
    failures=[];counts=defaultdict(Counter)
    results={(r['seed'],r['length'],r['trial']):r for r in tables['E2E_OUTPUTS'] if r['condition']=='clean' and r['method']=='GATE'}
    for seed in SEEDS:
        ev={s:event(row) for s,row in zip(corpus(seed),struct.iter_unpack('<5q',Path(f'raw/streams{seed}.events').read_bytes()),strict=True)}
        for tr in cases(seed):
            actual=results[seed,tr['t'],tr['i']]
            reason='complete'
            for j,(a,r,b) in enumerate(tr['facts'][:tr['hops']]):
                s,=[s for s in tr['base'] if {a.lower(),b.lower()}<=set(words(s))]
                x,rs,y,score,gate=ev[s]
                if (x,rs,y)!=(a,[r],b):reason='pointer'
                elif gate!=0:reason='authorization'
                if reason!='complete':
                    failures.append(dict(seed=seed,tokens=tr['t'],trial=tr['i'],hop=j+1,reason=reason,clause=s,source=a,relation=REL[r],target=b,predicted=repr((x,rs,y)),gate=gate))
                    break
            c=counts[tr['hops']];c.update(dict(n=1,hits=actual['correct'],pointer=int(reason=='pointer'),authorization=int(reason=='authorization'),complete=int(reason=='complete')))
            check(actual['correct']==int(reason=='complete'),'path attribution')
    return dict(FIRST_MISS=failures,CHAIN=[dict(hops=h,**v) for h,v in sorted(counts.items())])
