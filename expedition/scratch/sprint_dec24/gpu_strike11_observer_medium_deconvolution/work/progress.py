import sys, json
from pathlib import Path
sys.path.insert(0,str(Path('../deliverable/src').resolve()))
import verify_cpu as v
for k in v.STAGES:
    if not (v.ROOT/f'experiment-{k}.util').is_file():continue
    item=v.audit(k)
    print(k,item['outcome'],item['gates'],item['telemetry'])
    if k in sys.argv:
        print(item.get('local'),item.get('wins'))
        for a,m in item['metrics'].items():
            print(a,m,item['medians'][a])
