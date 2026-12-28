from pathlib import Path
import json
D=Path('deliverable')
with (D/'runs.jsonl').open('w') as f:
    for name in ['bench','transfer','dory','real','windows','steady']:
        lines=Path(name+'.log').read_text().splitlines()
        allocation=next(l for l in lines if l.startswith('allocated ')).split()
        tokens=next(l for l in lines if l.startswith('run ')).split('] ')[-1].split()
        data=dict(stage=name,**{k:float(v) for k,v in zip(tokens[::2],tokens[1::2])},
                  allocated=int(allocation[1]),peak_reserved=int(allocation[-1]))
        print(json.dumps(data),file=f)
        (D/(name+'.jsonl')).write_text(''.join(l+'\n' for l in lines if l.startswith('{')))
