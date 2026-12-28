from pathlib import Path
import json,math,statistics
def choose():
    root=Path('results')
    data=sum((json.loads((root/f'grid{i}.json').read_text()) for i in range(5)),[])
    scores={}
    for name in ('A','B'):
        rows=[r for r in data if r['method']==name and r['b'] in (1,2,4,8,16)]
        if len(rows)!=50 or any(r['bitdiff'] or max(r['linf'],r['l2'])>1.e-5 for r in rows):
            raise RuntimeError('incomplete design validation')
        scores[name]=statistics.geometric_mean(r['ratio'] for r in rows)
    best=max(scores,key=scores.get)
    (root/'selection.json').write_text(json.dumps(dict(ratios=scores,best=best),indent=2)+'\n')
    print(best)
if __name__=='__main__':
    choose()
