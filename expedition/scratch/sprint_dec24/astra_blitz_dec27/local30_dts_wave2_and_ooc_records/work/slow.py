import json,subprocess
from pathlib import Path
for row in json.load(open('deliverable/construction/parameters.json')):
 n,k=row['n'],row['k']
 if (n,k)not in [(6,7),(12,7),(12,6),(15,6),(14,6),(15,7),(9,9),(7,8)]:continue
 label=f'n{n}k{k}'
 data=Path(f'deliverable/data/{label}.txt').read_bytes()
 params=' '.join([str(n),str(k),str(max(map(int,data.split()))),*row['parameters']])
 x=subprocess.run(['./full2'],input=params.encode(),stdout=subprocess.PIPE,check=True)
 if data!=x.stdout:raise Exception(label)
 print('Matched',label,flush=True)
