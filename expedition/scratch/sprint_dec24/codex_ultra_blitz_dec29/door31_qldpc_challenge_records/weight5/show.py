import json
data=json.load(open('board.json'))
for locality in [1,2,3]:
 d=[v for v in data if v[4]<=locality]
 print('TOTAL',len(d),locality,'best kd2n',max((k*t*t/n,s) for n,k,t,w,l,s,f in d))
 for ds in range(2,16):
  a=[v for v in d if v[2]>=ds]
  if len(a)==0: continue
  print('d>=',ds,'best k/n',max((round(k/n,4),s) for n,k,t,w,l,s,f in a), 'increases', ' '.join([s for n,k,t,w,l,s,f in a if all(m>=n or j<k for m,j,*_ in a) and all(m>n or j<=k for m,j,*_ in a)]))
