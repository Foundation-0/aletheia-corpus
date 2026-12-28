import csv
def load(f):return [tuple(map(int,row[:4])) for row in list(csv.reader(open('deliverable/data/'+f+'.csv')))[1:]]
a=load('board')+load('prior')
for w,l,h,mi,ma in [(4,40,400,6,14),(5,242,640,11,15),(6,72,240,8,16),(6,360,640,14,20),(7,380,640,14,20),(8,420,640,16,20)]:
 for d in range(mi,ma+1):
  b=[0]*641
  for i,k,dd,ww in a:
   if dd>=d and ww<=w and i<=h:b[i]=max(b[i],k)
  for i in range(1,h+1):
   b[i]=max(b[i],b[i-1],max((b[j]+b[i-j] for j in range(1,i//2+1)),default=0))
  print(w,d,' '.join(f'{i}:{b[i]}' for i in range(l,h+1) if (i==l or b[i]>b[i-1])))
