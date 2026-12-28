import json,glob
def scale(v,x):
 return tuple(x*i for i in v)
def add(x,y):
 return tuple(i+j for i,j in zip(x,y))
def merge(vs):
 a=vs[0]
 for b in vs[1:]:
  a=add(a,b)
  nodes.append(a)
 return a
def basis(i,n):
 return tuple(int(j==i) for j in range(n))
def canon(x):
 return max(x,scale(x,-1))
for f in sorted(glob.glob('refs/*.json')):
 d=json.load(open(f))
 n,m,p=d['n'];r=d['m']
 with open(f.replace('.json','.in'),'w') as out:
  print(n,m,p,r,file=out)
  print(n,m,p,r,d['complexity']['reduced'],end='  ')
  for s,b in zip('uvw',[n*m,m*p,n*p]):
   nodes=[basis(i,b) for i in range(b)]
   v=nodes[:]
   if s!='w':
    for line in d[s+'_fresh']+d[s]:
     v.append(merge([scale(v[k['index']],k['value']) for k in line]))
    t=v[-r:]
   else:
    terms=[[] for i in range(r+len(d['w_fresh']))]
    for i,line in enumerate(d[s]):
     for k in line: terms[k['index']].append(scale(v[i],k['value']))
    for i,line in reversed(list(enumerate(d['w_fresh']))):
     z=merge(terms[r+i])
     for k in line: terms[k['index']].append(scale(z,k['value']))
    t=[merge(col) for col in terms[:r]]
   key=set(map(canon,v[:b]+t))
   extra=sorted(set(map(canon,nodes))-key)
   print(len(nodes)-b,len(extra),max(max(map(abs,x)) for x in nodes),end='   ')
   print(len(extra),file=out)
   for x in t+extra:
    print(''.join('0+-'[k] if abs(k)<=1 else '?' for k in x),file=out)
   if s=='u': U=t
   if s=='v': V=t
  print(sum(sum(map(abs,x)) for x in U+V+t)-2*r-n*p)
  for i in range(n*m):
   for j in range(m*p):
    for k in range(n*p):
     if sum(x[i]*y[j]*z[k] for x,y,z in zip(U,V,t)) != (i%m==j//p and i//m==k%n and j%p==k//n):
      print('fail',i,j,k); break
    else: continue
    break
   else: continue
   break
