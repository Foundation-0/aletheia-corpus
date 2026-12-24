from pathlib import Path
import sys
def load(p):
    lines=Path(p).read_text().splitlines()
    n,t=map(int,lines[:2])
    R={tuple(map(int,s.split())) for s in lines[2:2+t]}
    E={}
    for s in lines[t+3:]:
        i,j,g,*ws=map(int,s.split())
        if g != len(set(ws)) or g != len(ws) or (i,j) in E:raise ValueError(s)
        E[i,j]=sorted(ws)
    return n,R,dict(sorted(E.items()))
if __name__=='__main__':
    n,R,E=load(sys.argv[1])
    print(n,len(R),sep='\n')
    for t in sorted(R):print(*t)
    print(len(E))
    for e,ws in E.items():print(*e,len(ws),*ws)
