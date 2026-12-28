import json,sys,collections,os
for name in sys.argv[1:]:
 n,k,d=map(int,name.split('-')[:3])
 if not os.path.exists('work/h/'+name+'.json'):continue
 h=json.load(open('work/h/'+name+'.json'))
 print(name)
 for t in 'XZ':
  a=h[t]; print(t,len(a),collections.Counter(map(len,a)),collections.Counter(collections.Counter(sum(a,[])).values()))
  print(*a[:2],*a[len(a)//2:len(a)//2+1])
 for p in range(n//2,1,-1):
  if n%p or len(a)%p:continue
  if all(all(set((q//p)*p+(q+1)%p for q in row)==set(m[(i//p)*p+(i+1)%p]) for i,row in enumerate(m))for m in h.values()):
   print('p',p)
   for t in 'XZ':print(t,*[['%d:%d'%divmod(q,p) for q in row]for row in h[t][::p]][:10])
   break
