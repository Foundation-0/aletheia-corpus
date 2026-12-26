import sys,collections,itertools
from pathlib import Path
rows=Path('../teorth_c49a/gupta.txt').read_text().splitlines()
old=[10*i+j for l in rows[3+int(rows[1]):] for i,j,k,*ws in [list(map(int,l.split()))] for w in ws]
R=set(tuple(map(int,l.split())) for l in (open(sys.argv[2]) if len(sys.argv)>2 else rows[2:2+int(rows[1])]))
a=collections.defaultdict(set)
for l in open(sys.argv[1]):
 e,x,i,j=map(int,l.split())
 if j<0:a[i].add((e,x))
def forbidden(s,t,u):
 (e,x),(f,y),(g,z)=s,t,u
 if (e//10,f//10,g//10) not in R:return False
 if (e%10,f%10,g%10) in R and not e%10==f%10==g%10:return False
 return x&y==x&z==y&z
def valid(c):
 return not any(forbidden(s,t,u) for s,t,u in itertools.combinations_with_replacement(c,3) if s!=u)
totals=collections.Counter()
for i,s in a.items():
 for c in itertools.combinations(sorted(s),3):
  if valid(c):totals[old[i],-1,*(e for e,x in c)]+=1
for key,c in totals.items():print(*key,c)
