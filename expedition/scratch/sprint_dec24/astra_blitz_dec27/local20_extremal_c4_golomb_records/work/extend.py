exec(open('explore.py').read().split('for n in (')[0])
a=read(open('ae.g6','rb').readlines()[4])
def clqs(a):
 c=[{j for j in range(i+1,len(a)) if j not in x and not x&a[j]} for i,x in enumerate(a)]
 def cli(p,l):
  if not p:
   yield l
  else:
   for x in p:yield from cli(p&c[x],l+[x])
 return [s for s in cli(set(range(len(a))),[]) if len(s)>=4]
for g in (a,read(open("first164","rb").readline())):
 print(len(g),clqs(g)[:40])
 for l in clqs(g)[:3]:
  b=[x|({len(g)} if i in l else set()) for i,x in enumerate(g)]+[set(l)]
  print(l,clqs(b)[:20])
