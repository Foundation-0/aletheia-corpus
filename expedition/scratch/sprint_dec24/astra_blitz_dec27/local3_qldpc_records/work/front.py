import csv,json
rows=[tuple(map(int,r[:4]))+(r[4],) for r in list(csv.reader(open('deliverable/data/board.csv')))[1:]]
a=json.load(open('work/boardrows.json'))['data']['attrs']['code']['v']
a=set(a)
b=[i for i in json.load(open('work/board.json'))['codes'] if i['code_type']=='CSS' and i['id'] not in a and i['n']<=192]
print(len(b),[i['id'] for i in b][:80])
for W in [6,7,8]:
 print('w',W)
 print('N  ',*(f'{d:3}' for d in range(4,17)))
 for N in [48,54,60,64,70,72,78,80,84,88,90,96,98,100,104,108,112,120,126,128,132,136,140,144,150,154,156,160,168,176,180,184,192]:
  print(f'{N:3}',*(f'{max([0]+[k for n,k,d,w,s in rows if n<=N and d>=D and w<=W]):3}' for D in range(4,17)))
 for D in range(5,14):
  m=0; pts=[]
  for n,k,d,w,s in rows:
   if w<=W and d>=D and k>m:
    m=k
    if n>50:pts.append((n,k))
  print(D,pts)
