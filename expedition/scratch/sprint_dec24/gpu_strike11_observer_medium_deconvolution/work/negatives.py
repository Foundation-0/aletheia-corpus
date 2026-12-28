import sys, json
from pathlib import Path
sys.path.insert(0,str(Path('../deliverable/src').resolve()))
import verify_cpu as v
base=v.ROOT/'experiment-lens'
meta=json.loads(base.with_suffix('.nvml.json').read_text())
x=json.loads(base.with_suffix('.json').read_text())
def reject(fn, *args):
    try:fn(*args)
    except ValueError: return
    raise RuntimeError('failed negative test')
for k,value in [('cleanup_bytes',8),('success',False),('nvml_peak_mib',5940),('disclaimer','')]:
    reject(v.audit_trace,base,{**meta,k:value},x['runs'])
reject(v.audit_trace,base,meta,[{**x['runs'][0],'energy_tok_per_j':10}])
reject(v.text_metrics,{**x['quality']['raw'],'ppl':1},256)
print('6 negative checks passed')
