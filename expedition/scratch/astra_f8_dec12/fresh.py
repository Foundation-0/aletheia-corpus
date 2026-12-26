"""Independent integer checks for fresh research. Each failing branch raises."""
from itertools import combinations
from fractions import Fraction as Q
def demand(b,x):
    if not b:
        raise ValueError(x)
m=dict(zip('ABCDE',[74,48,57,23,39]))
minus=[dict(zip(s,u)) for s,u in [('AB',[48,14]),('ACD',[0,57,21]),('BCD',[48,17,0]),('CE',[17,32]),('ADE',[48,21,0])]]
plus=[dict(zip(s,u)) for s,u in [('AC',[26,40]),('AD',[26,23]),('BD',[34,2]),('ABE',[74,0,7]),('BCE',[34,0,39])]]
sizes=[]
masks=[0]*32
for bit,rows in enumerate((minus,plus)):
    for row in rows:
        size=sum(m[x] for x in row)+1+bit
        surplus=2*(sum(row.values())+bit)-size
        demand(surplus>0 and all(0<=row[x]<=m[x] for x in row),row)
        sizes.append(size)
        for n in range(32):
            masks[n]+=int(all((n>>'ABCDE'.index(x))%2==bit for x in row))
demand(min(masks)>=1,masks)
count=0
for x in minus:
    for y in plus:
        common=set(x)&set(y)
        if len(common)==1:
            z=next(iter(common))
            demand(x[z]+y[z]<=m[z],(x,y))
            count+=1
demand(count==15,count)
print('Majority patterns',len(masks),'minimum cover',min(masks),'opposite singleton contacts',count)
demand(sizes[8]==163 and max(n for n in sizes if n!=163)==155,sizes)
for n in range(155**2,163**2):
    for d in sizes+[3]:
        if d==163:
            full=1 if n%2 else 2
            demand(n>=full*d and (n-full*d)%2==0,n)
        else:
            demand(n//d>n%d,(n,d))
print('Uniform extension checked all',163**2-155**2,'new orders, sizes',sorted(sizes+[3]))
left=Q(12,20)*Q(7,11)
demand((1/left-Q(19,11))**2>Q(1,2) and 1/left>Q(19,11),left)
for k in range(1,25):
    for b in range(k,k+60):
        for r in range(1,15):
            x=b*(4*b-2*k+1)
            gap=(b+r)*(4*(b+r)-2*k+1)-((1+Q(1,b))*x+(5*r-1)*b+Q(5*r*r+4*r-1,2))
            demand(gap==(r-1)*(3*b-2*k+Q(3*r+1,2)) and gap>=0,(b,r,k))
print('Goodman deletion gap checks',24*60*14,'and first-column j=5')
for n in range(20,250):
    b=3600
    demand((n//4)*(b-1)*10>=n*b,n)
demand(Q(19,10)*Q(9,10)-Q(101,100)*(Q(1,2)+Q(1,10**40))>1,'Hall')
print('H5 page count and cube Hall slack pass')
