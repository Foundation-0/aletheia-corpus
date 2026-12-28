import csv
D={tuple(map(int,r[:3])):list(map(int,r[3:7]))+[int(r[9])] for r in list(csv.reader(open('deliverable/evidence/scan.csv')))[1:]}
def get(n,d,w):
 if w<d//2:return 1
 if w==d//2:return n//w
 if (n,d,w) in D:return D[n,d,w][-1]
 return n*get(n-1,d,w-1)//w
for (n,d,w),(hi,j,k,loss,m) in D.items():
 if hi!=m or m<10:continue
 cap=[get(n-i,d,w-i) for i in range(w-d//2+2)]
 rem=[(n-i)*a-(w-i)*b for i,(a,b) in enumerate(zip(cap[1:],cap))]
 if m<j or rem[0]==0:continue
 if len(rem)>=3 and rem[1]==0:
    print(n,d,w,hi,cap,rem)
