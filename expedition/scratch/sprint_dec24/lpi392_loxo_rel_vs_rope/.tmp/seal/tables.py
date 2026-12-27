from fractions import Fraction as F
import json
from pathlib import Path
root = Path('deliverable')
obj = json.loads((root/'results.json').read_text())
cfg = obj['config']
methods = cfg['models']
abbrev = dict(zip(methods, ('None', 'Rotary','Bias','YaRN','Pure','Hybrid','Boost'),strict=True))
head = '|'.join(abbrev.values())+'|'
tables = {'summary':['|Task|Length|'+head, '|---|---:|'+'---:|'*7],
          'joint':['|Length|'+head, '|---:|'+'---:|'*7],
          'pairs':['|Task|Length|Variant|'+head,'|---|---:|---|'+'---:|'*7]}
rows = {(r['task'],r['factor'],r['a'],r['b']):r for r in obj['comparisons']}
for t in cfg['tasks']:
    for f in cfg['factors']:
        length = f*cfg['train']
        n = cfg['test']*len(cfg['seeds'])
        scores = {}
        output = f'|{t.title()}|{length}|'
        parts = f'|{length}|'
        for m in methods:
            recs = [s[m][str(f)] for s in obj['records'][t]]
            scores[m] = sum(r['hits'] for r in recs)
            acc = scores[m]*100/n
            loss = sum(r['loss'] for r in recs)/len(recs)
            output += f'{acc:.2f} / {loss:.3f}|'
            if t == 'joint':
                parts += ' / '.join(f'{sum(r["component_hits"][j] for r in recs)*100/n:.1f}' for j in range(2))+'|'
        tables['summary'].append(output)
        if t == 'joint': tables['joint'].append(parts)
        for v in methods[4:6]:
            diffs = f'|{t.title()}|{length}|{abbrev[v]}|'
            for m in methods:
                if v == m:
                    diffs += '.|'
                    continue
                r = rows.get((t,f,v,m)) or rows[t,f,m,v]
                diff = F(scores[v]-scores[m],n)
                if diff != F(r['mean_diff'])*(1 if v == r['a'] else -1):
                    raise ValueError('difference mismatch')
                star = '†' if F(r['p_holm'])<=F(1,20) else ''
                diffs += (f'{float(diff)*100:+.2f}' if diff else '0')+star+'|'
            tables['pairs'].append(diffs)
for name,lines in tables.items():
    body='\n'.join(lines)+'\n'
    if body != Path('.tmp',name+'.md').read_text(): raise ValueError(name)
    Path('.tmp/seal',name+'.md').write_text(body)
    print(name, len(lines)-2,'rows match the prior computation')
