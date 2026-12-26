from pathlib import Path
import json
from statistics import mean
doc=json.loads((Path(__file__).resolve().parents[1]/'STAGE1_VERDICT.json').read_text())
a=doc['KG-ML-1']
for stage in ('primary','repair'):
    for c,sumry in a[stage].items():
        print(stage,c,sumry['verdict'])
        print('BPB',*[round(d['mean'],8) for d in sumry['bpb'].values()])
        for k,d in sumry['paired_savings_bpb'].items():
            print(k, *[round(x,8) for x in [d['mean'],*d['ci95']]])
        for k,d in sumry['diagnostics'].items():
            print(k,*[round(x['mean'],8) for x in d.values()])
for c,info in a['corpora'].items():
    print(c,{k:v for k,v in info.items() if k.endswith(('bytes','tokens','replacements'))})
for key,r in doc.items():
    if r.get('telemetry'):
        print(key,r['telemetry'],r['peak_allocated_mib'],r['peak_reserved_mib'])
    for arm in dict.fromkeys(x['arm'] for x in r['runs']):
        print(arm,mean(x['wall_ms_per_step'] for x in r['runs'] if x['arm']==arm))
