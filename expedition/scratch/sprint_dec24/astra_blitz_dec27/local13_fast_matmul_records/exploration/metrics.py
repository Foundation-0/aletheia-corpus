import sys
def read(path):
 f=open(path)
 k,n,r=f.readline().split();r=int(r);n=int(n)
 dims=[n*n if c=='g' else n*(n+(-1 if c=='k' else 1))//2 for c in k+'g']
 rows=[list(map(int,l.split())) for l in f]
 return [[tuple(row[sum(dims[:i]):sum(dims[:i+1])]) for row in rows] for i in range(3)]
def canon(x):
 return max(x,tuple(-i for i in x))
def scan(path):
 parts=read(path)
 ns=[sum(c!=0 for row in X for c in row) for X in parts]
 lb=[len(set(canon(x) for x in X if sum(map(abs,x))>1)) for X in parts]
 h=max(abs(c) for X in parts for row in X for c in row)
 r=len(parts[0]);o=len(parts[2][0])
 print(path,'h',h,'nnz',ns,sum(ns),'exp',sum(ns)-2*r-o,'lb',lb,sum(lb)+r-o)
if __name__=='__main__':
 for path in sys.argv[1:]:scan(path)
