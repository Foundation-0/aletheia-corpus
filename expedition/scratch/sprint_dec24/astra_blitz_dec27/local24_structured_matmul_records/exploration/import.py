import json,itertools
for file in ["arab","mars_z","mars_zt"]:
 if file=="arab":
  def convert(u,v,w,a,b):
   if a!=1 or b!=1:raise ValueError()
   return [dict(f).get(i,0) for f,d in zip((u,v,w),(10,10,25)) for i in range(d)]
  M=[convert(*row) for row in json.load(open("refs/kk5.json"))['rows']]
 else:
  M=[]
  for line in open("refs/"+file):
   if not line[0].isdigit():continue
   tail=line.split(':')[1].split()
   M.append([int(c) for g in tail if g!='|' for c in g.split(',')] if file=='mars_z' else ['0+-'.index(c) if c!='-' else -1 for c in ''.join(tail)])
 ix=list(itertools.combinations(range(5),2))
 def unit(p,i,j):return int(ix[p]==(i,j))-int(ix[p]==(j,i))
 errors=[]
 for i,j in itertools.product(range(10),repeat=2):
  for a,b in itertools.product(range(5),repeat=2):
   t=sum(row[i]*row[10+j]*row[20+5*a+b] for row in M)
   d=sum(unit(i,a,k)*unit(j,k,b) for k in range(5))
   if t!=d:errors.append((i,j,a,b,t,d))
 print(file,len(errors),errors[:3])
 with open(file+'.dat','w') as f:
  print("kk 5 45",file=f)
  for row in M:print(*row,file=f)
