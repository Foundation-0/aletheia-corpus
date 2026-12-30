from pathlib import Path
import numpy as np
for line in Path('prior_art/cohn.txt').read_text().splitlines():
 d,n,t,*p=line.split(',')
 path=Path(f'prior_art/seeds/{d}-{n}.csv')
 if not path.exists(): continue
 x=np.loadtxt(path,delimiter=',')
 x/=np.linalg.norm(x,axis=1,keepdims=True)
 g=(x@x.T)[np.triu_indices(len(x),1)]
 print(d,n,int(n)*(int(d)-1)-int(d)*(int(d)-1)//2, f'{(float(t)-max(g))*1e12:.3f}', *(np.sum(g>max(g)-10.**-j) for j in [14,12,10,8,6,4,3]))
