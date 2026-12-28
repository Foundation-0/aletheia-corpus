import csv
rows=[tuple(map(int,r[:4]))+(r[4],r[5]) for r in list(csv.reader(open('deliverable/data/board.csv')))[1:]]
for n,k,d,w,s,t in rows:
 if n>192 or n<42 or w<6 or d<6 or d>15:continue
 prev=max([0]+[k1 for n1,k1,d1,w1,*_ in rows if n1<=n-2 and w1<=w and d1>=d-1])
 if prev<k:print(s,w,t,k-prev)
