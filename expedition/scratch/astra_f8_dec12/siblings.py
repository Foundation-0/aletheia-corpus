"""Read only the three-colour certificate data from Git. Recompute from the prose."""
import json, subprocess
from itertools import combinations as comb, permutations as perm, product
from fractions import Fraction as Q
from collections import defaultdict

def need(flag):
    if not flag:
        raise ArithmeticError("sibling check failed")
def read(path):
    return subprocess.check_output(['git','show',path])
def affine():
    costs=[Q(14,512),Q(16,512)]
    for n in range(2,513):
        if n<4:
            w=Q(n)
            end=1
        else:
            w=sum(Q(((q+1)*n+5)//6-(q*n+5)//6,2**q) for q in range(6))
            end=Q(1,2**(6*(n-1)//n))
        for i,y in enumerate([Q(27*n-23,4),Q(432,23)*(w-end)+2*end]):
            costs[i]+=min(j-1+y/(2**j) for j in range(1,20))/(n*(n-1))
    need(costs[0]<Q(3988,1000) and costs[1]<Q(4997,1000))
    print('affine upper ceilings, billionths',*[1+int(v*10**9) for v in costs])
affine()
data=json.loads(read('cbf5dfee:research/erdos-triangle-free-bipartization/three_colours.json'))
idx=range(6)
pal=list(perm(range(3)))
edges=list(comb(idx,2))
switch=list(perm(idx))
B=Q(1,25)
coef={}
unit=1
import math
for e,match,link,t,f,eq,ne,d in product(range(2),range(2),range(2),(-1,0,1),(-1,0,1),range(2),range(2),range(2)):
    J=Q(link,2)-B*e+3*B**2
    total=d*data['second']*((e*match-B*ne)/2+2*J-t*eq)
    need(data['second']>=0)
    for i,k,m in data['fourth']:
        v,s=Q(i,10),Q(k,50)
        need(0<=v<=1 and s>0 and m>0)
        a=2*s*(1+v+v*v)/(3+3*v)
        total+=m*((1+v**3)*(Q(e,2)-3*B)+2*(1-v**3)*J/(a*a)-Q(3*t,2*s)+Q(f,2*s**3))
    unit=math.lcm(unit,total.denominator,50)
    coef[e,match,link,t,f,eq,ne,d]=total
coef={k:int(v*unit) for k,v in coef.items()}
rules=defaultdict(list)
for tag,r,key,flags,mat in data['squares']:
    need(tag in ('1','density','class','max','min','pair0','pair1','pair2'))
    need(all(len(row)==len(flags) for row in mat) and len(flags)==len(set(flags)))
    tab={(a,b):sum(row[i]*row[j] for row in mat) for i,a in enumerate(flags) for j,b in enumerate(flags)}
    k=(6-r)//2 if tag=='1' else (4-r)//2 if r!=1 else 2
    rules[r,key].append((tag,k,tab))
cuts=defaultdict(list)
for key,plus,zero,weight in data['cuts']:
    need(weight>0 and set(plus).isdisjoint(zero))
    cuts[key].append(([1 if i in plus else 0 if i in zero else -1 for i in range(48)],weight))
def score(W,c):
    a,b,h,j,k,l=c
    e,d=W[0][1],W[4][5]
    link=(a==h and b==j)
    t=e*W[0][2]*(1 if b==h else -1)
    f=t*W[0][3]*W[0][4]*(1 if j==k else -1)
    ans=coef[e,link,e*link*W[2][3],t,f,a==j,a!=b,d]
    def ext(r,k):
        out=[]
        for start in (r,r+k):
            vals=[]
            for u in perm(range(start,start+k)):
                y=0
                for i in range(r):
                    for q in u:
                        y=y*2+W[i][q]
                for i,q in comb(u,2):
                    y=y*2+W[i][q]
                for q in u:
                    y=y*3+c[q]
                vals.append(y)
            out.append(min(vals))
        return tuple(out)
    for r in (0,1,2,4):
        code=0
        for q in reversed(range(r)):
            for i in reversed(range(q)):
                code=2*code+W[i][q]
        for q in reversed(range(r)):
            code=3*code+c[q]
        cache={}
        for tag,size,tab in rules.get((r,code),()):
            if size not in cache:
                cache[size]=ext(r,size)
            s=50
            if tag=='density':s=16-50*d
            if tag=='class':s=25-50*(l==0)
            if tag=='min':s=50*W[0][5]-8
            if tag=='max':s=25-50*W[0][5]
            if tag.startswith('pair'): s=50*d*(int(tag[-1]) not in (l,k))-4
            ans+=unit//50*s*tab[cache[size]]
        if r==4 and code in cuts:
            left,right=ext(4,1)
            for values,n in cuts[code]:
                x,y=values[left],values[right]
                if x or y:
                    ans+=n*unit//25*(25*d*(1+x*y)-4)
    return ans
# First quotient all 2^15 ordinary graphs by vertex permutations, then
# quotient their proper colorings by graph automorphisms and color permutations.
seen=set()
count=n=0
largest=None
for mask in range(32768):
    if mask in seen:continue
    w=[[0]*6 for i in idx]
    for h,(i,j) in enumerate(edges):
        if mask>>h&1:w[i][j]=w[j][i]=1
    if any(w[i][j]*w[i][k]*w[k][j] for i,j,k in comb(idx,3)):continue
    images={}
    autos=[]
    for p in switch:
        z=sum(w[p[i]][p[j]]<<h for h,(i,j) in enumerate(edges))
        if z==mask:autos.append(p)
        seen.add(z)
        images[z]=p
    progress=set()
    for c in product(range(3),repeat=6):
        if c in progress or any(c[i]==c[j] and w[i][j] for i,j in edges):continue
        cols={tuple(q[c[p[i]]] for i in idx) for q in pal for p in autos}
        progress.update(cols)
        total=0
        for p in images.values():
            W=[[w[a][b] for b in p] for a in p]
            for cc in cols:
                total+=score(W,tuple(cc[i] for i in p))
        size=len(cols)*len(images)
        need(total<0)
        mean=Q(total,size*unit)
        largest=mean if largest is None else max(largest,mean)
        count+=1
        n+=size
print('weighted certificate',count,n,largest)
need((count,n,largest)==(307,622995,Q(-16135989855478977257,16204387500)))
