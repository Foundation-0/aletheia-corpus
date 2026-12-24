import sys
import json
import math
from pathlib import Path
import numpy as np
from scipy.stats import ttest_rel
r=json.loads(Path('STAGE1_VERDICT.json').read_text())
if json.loads(Path('.streams/manifest.json').read_text())!=r['corpora']:raise RuntimeError('replay input')
count=0
for key,g in r['groups'].items():
    val=g['scores']['LexFree_MTF_L2']['values']
    for arm,s in g['savings'].items():
        paired=ttest_rel(g['scores'][arm]['values'],val)
        if not math.isclose(paired.pvalue,s['p'],abs_tol=1e-13,rel_tol=1e-9):raise RuntimeError((key,arm))
        count+=1
print('Independent paired checks',count)
for name,c in r['scaling'].items():
    x,y=c.values()
    print(name, 'static min',min(t['bpb'] for t in x),'merged max',max(t['bpb'] for t in y))
    print('endpoint difference', x[-1]['bpb']-y[0]['bpb'])
    if not min(t['bpb'] for t in x)>max(t['bpb'] for t in y): raise RuntimeError('inspect crossings')
    if any(t['other_over_this'] for t in x+y):raise RuntimeError('false intersection')
    print('measured ratios',x[-1]['params']/y[0]['params'],x[-1]['flops']/y[0]['flops'])
for s in ('wiki','cpython'):
    docs=r['corpora'][s]['splits']['test']['by_document']
    runs=[t for t in r['runs'] if t['corpus']==s and t['scale']==1510]
    for arm in ['L1_Flat_LargeVocab','LexFree_MTF_NoL2','LexFree_MTF_ShuffledNull']:
        a,b=[np.mean([t['doc_nats'] for t in runs if t['arm']==k],axis=0) for k in (arm,'LexFree_MTF_L2')]
        rates=np.array([(d.get('hot',0)+d.get('warm',0))/sum(d.get(k,0) for k in ('hot','warm','new','far')) for d in docs])
        print(s,arm,'wins',sum(a>b),'hit range',min(rates),max(rates),'min winning',min(rates[a>b],default=None),'max losing',max(rates[a<=b],default=None))
print('meter',sum(t['telemetry']['wall_seconds'] for t in (r,r['initial'])),sum(t['telemetry']['energy_j'] for t in (r,r['initial'])))
