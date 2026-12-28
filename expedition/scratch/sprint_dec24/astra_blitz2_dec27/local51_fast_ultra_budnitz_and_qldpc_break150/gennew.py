import json, re
from pathlib import Path
s=Path('deliverable/src/cpp/layers.cpp')
t=s.read_text().split('int main()')[0]+'int main(){\n'
result=[]
lines=[]
for file,code in [('new3','layers3.cpp'),('newresult','deliverable/src/cpp/layers.cpp'),('new2','layers2.cpp')]:
 for line in Path(file).read_text().splitlines():
    w,p,L,count,sign,seed,d=map(int,line.split())
    if (2*(p-(w==6))**2*d*d)<(2*(p*L)**2*(65 if w==6 else 150)): continue
    if any((r['w'],r['d'])==(w,d) for r in result):continue
    expr=next(x for x in Path(code).read_text().splitlines() if f'Model<{w},{p},{L}>' in x)
    a=json.loads('['+expr.split('{{')[1].split('}}')[0]+']')
    result.append(dict(w=w,p=p,shifts=a,sign=sign,seed=seed,d=d))
    lines.append(line)
    t+=expr+'\n'
Path('deliverable/data/products.json').write_text(json.dumps(result,indent=1)+'\n')
Path('deliverable/results/layers.txt').write_text('\n'.join(lines)+'\n')
Path('layers_final.cpp').write_text(t+'}\n')
