"""Independent arithmetic and stored-outcome audit; no PyTorch or model forward."""
import hashlib
import json
from pathlib import Path
R=Path('scratch/lpi206_ml_campaign')
W=R/'w16a_work'
x=json.loads((R/'w16a_results.json').read_text())
old=json.loads((R/'w14a_results.json').read_text())
script=R/'scripts/probe_w16a_superadditive_synergy_peel8.py'
if x['script_sha256']!=hashlib.sha256(script.read_bytes()).hexdigest():raise RuntimeError('source hash')
for model,m in x['models'].items():
    c=m['controls']; word=m['basis']['word'][:10]; digit=m['basis']['digit']; src=m['swaps']['source']; tgt=m['swaps']['target']
    if len(src)!=150:raise RuntimeError('swap count')
    for key,a in c.items():
        top=a['top']; expected=[sum(y==word[t] for y,t in zip(top,tgt)),sum(y==digit[t] for y,t in zip(top,tgt)),sum(y==word[s] for y,s in zip(top,src))]
        if expected!=[a['word_sub'],a['digit_hijack'],a['orig_add']] or sum(expected)+a['other']!=150:raise RuntimeError((model,key,'counts'))
    ref=old['models'][model]['E1']['tests']['D_ADD_to_W_SUB']['h23']['1.0']
    for key,prior in [('full','full'),('par','both'),('perp','perp')]:
        if c[key]['top']!=ref[prior]['top']:raise RuntimeError((model,key,'W14 top'))
        if abs(c[key]['margin_word']-c['clean']['margin_word']-ref[prior]['margin'])>0.0005:raise RuntimeError((model,key,'W14 margin'))
    for tag in ('','cross_perp_gate_','cross_par_gate_',*[f'freeze_{mode}_{s}_' for mode in ('attn','mlp','gate','value') for s in ('all','24','25','26','27')]):
        for metric in ('word','digit'):
            exp=c[tag+'full']['margin_'+metric]-c[tag+'par']['margin_'+metric]-c[tag+'perp']['margin_'+metric]+c[tag+'clean']['margin_'+metric]
            if abs(exp-c[tag+'full']['interaction_'+metric])>1e-10:raise RuntimeError((model,tag,metric,'interaction'))
    for metric in ('word','digit'):
        if abs(m['traces']['final_ln']['lens_'+metric]['interaction']-c['full']['interaction_'+metric])>0.0005:raise RuntimeError((model,metric,'final lens'))
    print(model,'counts, W14 top and margins, factorial interaction and final lens OK')
for f in ('norm','opt','werr'):
    p=W/('r4_'+f+'.json')
    if p.read_bytes()!=(R/'w16a_results.json').read_bytes():raise RuntimeError((f,'byte parity'))
print('Source and three R4 snapshots OK')
