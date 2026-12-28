from pathlib import Path
import json
for path in ['bench','transfer','dory']:
    file=Path(path+'.log')
    if file.exists():
        data=[json.loads(l) for l in file.read_text().splitlines() if l.startswith('{') and l.endswith('}')]
        print(path,len(data))
        for d in data[-16:]:
            print(*[f'{k}={round(v,4) if isinstance(v,float) and abs(v)>1e-3 else v}' for k,v in d.items() if k in 'us n k m kind method l2 max_ulp nvml_avg_power_w arm ppl kl output_l2 extra'.split()])
