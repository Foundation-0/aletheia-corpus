"""Archive audit. Only validation operands and the clean-grid slice are used."""
import sys,inspect,ast
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from design48 import *
from ledger48 import event
from collections import Counter
D=Path('../astra52_gpu_sparse_prompt_epigate_512k')
def run():
    frames=[r for r in readcsv(D/'FRAMES.csv') if r['arm']=='SPAN-PTR' and r['kind']=='grid_clean']
    clean={k:sum(int(r[k]) for r in frames) for k in ['n','exact','null','read','reversed','proposed']}
    dev={}
    for model in ('instruct','base'):
        counts=Counter()
        for seed in SEEDS:
            rows=list(samples(seed,'validation'))
            ev=obj(D/f'raw/{model}{seed}.val.json')['events']
            for r,e in zip(rows,ev[:len(rows)],strict=True):
                x,rs,y,*_=event(e+[0])
                counts['exact' if (x,rs,y)==(r[4],[r[5]],r[6]) else 'null' if not x else 'read' if not y else 'wrong']+=1
            counts['prose']+=240
            counts['proposals']+=sum(bool(e[2]) for e in ev[-240:])
        dev[model]=dict(counts)
    src=(D/'engine52.py').read_text()
    return dict(clean=clean,by_frame=frames,validation=dev,
      gates=[ast.unparse(a.value) for a in ast.walk(ast.parse(src)) if isinstance(a,ast.Assign) and ast.unparse(a.targets[0]) in ['write','intent','joint']],
      code={f:digest(D/f) for f in ['core52.py','engine52.py','fit52.py']},
      interpretation='A single tag count error or a lost intent argmax can suppress even a correct top pair. Archived events discard these logits. Test these competing explanations with an ID-only shadow fit.')
if __name__=='__main__':
    result=run();dump('DIAGNOSTIC.json',result);print(result)
