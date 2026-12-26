import json,sys
from pathlib import Path
sys.path.insert(0,'scripts')
import stage_cathedral as st
root=Path(__file__).resolve().parent
e=[json.loads(s) for s in (root/'events.jsonl').read_text().splitlines()][1:]
if ('\n'.join(x['data'] for x in e)+'\n').encode()!=(root.parent/'glimmer_h200_run2.log').read_bytes(): raise ValueError('log')
items=[json.loads(x['data']) for x in e if x['data'].startswith('{"')]
rows=[r for r in items if 'matrix' in r and 'held' in r]
layers={r['layer_id']:r for r in items if 'progress' in r}
scores={r['matrix']:r['held'] for r in rows}
gauges={r['matrix']:r['gauge'] for r in rows}
a=st.model_quality(scores,gauges)
print(a)
print('match',a==next(r['aggregate'] for r in items if 'aggregate' in r), 'rows',len(rows),'layers',len(layers))
print('max vram',max(r['vram_mib'] for r in layers.values()))
print('totals',sum(g['nonzero_channels'] for g in gauges.values()),sum(g['channels'] for g in gauges.values()))
stats=[]
for i in range(52):
 names=[n for n in scores if int(n.split('.')[3])==i]
 s=st.summarize({n:scores[n] for n in names},{n:gauges[n] for n in names})
 if s['mean']!=layers[i]['mean'] or 100*s['nonzero_gauge_frac']!=layers[i]['nonzero_k_pct']: raise ValueError(i)
 stats.append(dict(layers[i],identity=[n.split('.')[4]+'.'+n.split('.')[5] for n in names if gauges[n]['is_identity_gauge']],**{k:v for k,v in s.items() if k!='mean'}))
print('identity',sum(len(x['identity']) for x in stats),'whole', [x['layer_id'] for x in stats if len(x['identity'])==6])
(root/'live.json').write_text(json.dumps(dict(layers=stats,projections=rows,metrics=[r for r in items if 'matrix' not in r and 'progress' not in r]),indent=2))
