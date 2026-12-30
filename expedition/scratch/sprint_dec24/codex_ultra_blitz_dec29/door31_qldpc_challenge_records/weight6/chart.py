import json
a=json.load(open('board.json'))
for l in (1,2,3):
 s=[x for x in a if x[4]<=l]
 print(l,len(s))
 for d in range(2,15):
  p=[x for x in s if x[2]>=d]
  f=[x for x in p if x[2]==d and not any(y[0]<=x[0] and y[1]>=x[1] and y[3]<=x[3] and y[:4]!=x[:4] for y in p)]
  print(d,len(f),' '.join(f'{x[0]}/{x[1]}[{x[3]}]{x[-1]}' for x in (f if len(f)<35 else f[:20]+f[-4:])))
