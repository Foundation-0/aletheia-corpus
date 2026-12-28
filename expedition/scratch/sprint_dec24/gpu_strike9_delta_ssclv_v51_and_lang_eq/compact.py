from pathlib import Path
import gzip, hashlib, json, math, statistics, sys
sys.path.insert(0, str(Path('deliverable/src').resolve()))
from losses import compact, evaluate, quantile
for seed in (11,22,33):
    path=Path(f'deliverable/results/language-{seed}.json.gz')
    big=json.load(gzip.open(path))
    small=compact(big)
    path2=path.with_suffix('')
    orig=json.loads(path2.read_text())
    print(path, path.stat().st_size, hashlib.sha256(path.read_bytes()).hexdigest())
    for key, columns in big.items():
        n=len(columns[0])
        adaptive=key in ('validation','C')
        for label,threshold in (orig['limits'].items() if adaptive else [(key,None)]):
            if key=='validation' and threshold!=quantile(small[key],n,int(label[1:])):
                raise ValueError('threshold')
            vals, exits=columns[0],0
            if adaptive:
                vals=[b if m>=threshold else a for a,b,m in zip(*columns,strict=True)]
                exits=sum(m>=threshold for m in columns[2])
            ref=(math.exp(statistics.mean(vals)),exits)
            if evaluate(small[key],n,threshold)!=ref:
                raise ValueError((key,label,ref))
            saved=orig['dev' if key=='validation' else 'full'][label]
            print(key,label,ref, 'ppl difference vs gpu',ref[0]-saved['ppl'])
            if abs(ref[0]-saved['ppl'])>1e-10 or exits !=saved.get('exits',0):
                raise ValueError(label)
    orig['losses']=small
    path2.write_text(json.dumps(orig,allow_nan=False,separators=(',',':'))+'\n')
