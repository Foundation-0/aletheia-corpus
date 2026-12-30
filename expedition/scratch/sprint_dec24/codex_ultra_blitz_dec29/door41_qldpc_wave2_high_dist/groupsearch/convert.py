from pathlib import Path
import json,itertools,math
def convert(p):
 a=json.loads(p.read_text())
 a['coordinates']=[[x+y/2,y*math.sqrt(3)/2] for x,y in a['coordinates']]
 X,Z=a['X'],a['Z'];C=a['coordinates']
 if max(math.dist(C[i],C[j]) for r in X+Z for i,j in itertools.combinations(r,2))>4.0000001: raise ValueError('too far')
 if min(math.dist(i,j) for i,j in itertools.combinations(C,2))<.9999999: raise ValueError('too close')
 if any(len(set(x)&set(z))%2 for x in X for z in Z):raise ValueError('comm')
 (Path('solutions')/p.name).write_text(json.dumps(a)+'\n')
if __name__=='__main__':
 for p in Path('layouts').glob('*.json'):convert(p)
