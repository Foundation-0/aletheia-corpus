import sys
for i,line in enumerate(open(sys.argv[1])):
 name,*rows=line.split('/')
 slug,p,n,k,d,w,r=name.split()
 p,n,k,d,w,r=map(int,(p,n,k,d,w,r))
 print(i,p,n//p,r,w,1,99999,5000,0)
 print(*(d if j==k else 0 for j in range(n+1)))
 coeff=[]
 for row in rows:
  entries=[tuple(map(int,entry.split(':')))for entry in row.split()]
  print(len(entries),*[c for c,e in entries])
  coeff.extend(e for c,e in entries)
 print(*coeff)
