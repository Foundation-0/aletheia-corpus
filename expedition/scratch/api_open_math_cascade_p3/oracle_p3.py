"""Stage 2. Independent diagnostics on structured proposals."""
from collections import deque,Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import prompts
from wells import seek,S
import json
def check(q,j,x):
    if q==1:
        if j<10:
            a,b,c,d,e,f,g,h,i,k,l=x
            P=[(a,0,1),(b,c,1),(d,e,1),(f,g,1),(f,-g,1),(d,-e,1),(b,-c,1)]
            seeds=[(h,i),(k,l),(h,-i),(k,-l)]
            alpha=1+j%2
        else:
            b,c,B,C,y,t,z=x
            P=[(-1,0,1),(0,-b,B),(1,0,1),(0,c,C)]
            seeds=[(0,y),(t,z),(-t,z)]
            alpha=8
        if min(r[2] for r in P)<=0:return 'FAIL','charge'
        for i,(u,v,_) in enumerate(P):
            w,h,_=P[(i+1)%len(P)]
            for k in range(2,len(P)):
                a,b,_=P[(i+k)%len(P)]
                if (w-u)*(b-v)<=(h-v)*(a-u):return 'FAIL',dict(edge=i,offset=k,cross=str((w-u)*(b-v)-(h-v)*(a-u)))
        # A nonzero component of the exact force at the proposed first centre
        # is a diagnostic, never a global exclusion.
        X,Y=seeds[0]
        L=U=0
        for u,v,Q in P:
            r=(X-u)**2+(Y-v)**2
            if not r:return 'FAIL','pole'
            z=F(Q)*(u-X)/r**((alpha+2)//2)
            if alpha%2:
                from math import isqrt
                t=isqrt(10**48*r.denominator//r.numerator)
                a,b=z*t/10**24,z*(t+1)/10**24
                L+=min(a,b);U+=max(a,b)
            else:L+=z;U+=z
        return 'PARTIAL',dict(alpha=alpha,force_x=[str(L),str(U)],distinct_trial_centres_scaled=seek(P,alpha,seeds),scale=S)
    if q==2:
        a,b,r,c=x
        m=71+j%6
        if not max(abs(a),abs(b))<=r<1:return 'FAIL','pair modulus'
        def sums(t):
            z=[2,2*t]
            for i in range(3):z.append(2*t*z[-1]-r*r*z[-2])
            return z
        ps=[-4**i-m*u-(136-m)*v for i,(u,v) in enumerate(zip(sums(a),sums(b)))]
        poly=[F(1)]
        for k in range(1,5):poly.append(-sum(t*ps[k-h] for h,t in enumerate(poly))/k)
        poly.append(c)
        gaps=[]
        while len(poly)>1:
            gaps.append(str(poly[0]-abs(poly[-1])))
            if poly[0]<=abs(poly[-1]):return 'FAIL',dict(schur_gaps=gaps)
            poly=[poly[0]*u-poly[-1]*v for u,v in zip(poly,poly[::-1])][:-1]
        return 'PASS_EXACT',dict(schur_gaps=gaps)
    if q in (3,4,5):
        if any(y.denominator!=1 for y in x):return 'FAIL','noninteger'
        x=list(map(int,x))
    if q==3:
        if len(x)!=8 or not set(x)<=set(range(8)) or len(set(x))!=7:return 'FAIL','domain or rank'
        full=frozenset(range(8))
        todo=deque([(full,0)])
        seen={full}
        while todo:
            s,l=todo.popleft()
            if len(s)==1:
                p=next([a,b] for a,b in combinations(range(8),2) if x[a]==x[b])
                target=[[0,1],[0,2],[1,2],[0,3]][j%4]
                return ('PASS_EXACT' if l>=34 and p==target else 'PARTIAL' if l>=33 else 'FAIL'),dict(reset=l,kernel=p,requested=target)
            for t in [frozenset(x[i] for i in s)]+[s^{i,i+1} for i in range(7) if (i in s)!=(i+1 in s)]:
                if t not in seen:seen.add(t);todo.append((t,l+1))
    if q==4:
        n=5+j%3
        if not x or len(x)!=len(set(x)) or min(x)<0 or max(x)>=3**n:return 'FAIL','invalid code'
        for t in combinations(x,3):
            if not any(len({v//3**i%3 for v in t})==3 for i in range(n)):return 'FAIL',dict(n=n,forbidden=t)
        return ('PASS_EXACT' if len(x)>=[10,13,16][n-5] else 'PARTIAL'),dict(n=n,size=len(x),rainbow=comb(len(x),3))
    if q==5:
        p=[7,17,29,31,37,41,43,47,53,59,61,67][j]
        s,k=x
        orders={}
        for t in range(3,p+1):
            A=4+sum((-4)**(p-i)*comb(p,i)*comb(2*i,i)*(-1)**(i*t)*comb(p-1,i*t) for i in range(1+(p-1)//t))
            h=0
            while A and A%p==0:h+=1;A//=p
            if h>=2:orders[str(t)]=h
        ok=(s==k==0) if not orders else orders.get(str(s))==k==max(orders.values())
        return ('PASS_EXACT' if ok else 'PARTIAL' if str(s) in orders else 'FAIL'),dict(p=p,constant_orders=orders)
    if q==6:
        n=5+j
        t,a=x
        H=F(j+1,3)
        L=[[0]*n for _ in range(n)]
        for u,v in combinations(range(n),2):
            if [v-u in (1,n-1),u==0,True][j%3]:
                w=-t if (u,v)==(0,1) else F(1)
                L[u][u]+=w;L[v][v]+=w;L[u][v]-=w;L[v][u]-=w
        M=[row[1:] for row in L[1:]]
        det=1
        for i in range(n-1):
            k=next((k for k in range(i,n-1) if M[k][i]),None)
            if k is None:det=0;break
            M[i],M[k]=M[k],M[i]
            det*=(-1 if i!=k else 1)*M[i][i]
            for k in range(i+1,n-1):
                z=F(M[k][i],M[i][i])
                M[k]=[u-z*v for u,v in zip(M[k],M[i])]
        ev=[(a+2)*v-(2+(n-2)*H) for v in (1,H)]
        count=int(t>=0 and det==0)+int(min(ev)==0)
        return ['FAIL','PARTIAL','PASS_EXACT'][count],dict(n=n,det=str(det),signs=list(map(str,ev)))
    raise ValueError('question')
def run():
    verdicts=[]
    for stage in ['stage1','fill']:
        if not Path(stage+'_results.jsonl').exists():continue
        for cid,d in sorted(prompts.read(stage)):
            q,j=map(int,cid.split('Q')[1].split('_'))
            if d:
                try:result,value=check(q,j,list(map(F,d['data'])))
                except (ValueError,ZeroDivisionError):result,value='FAIL','format'
            else:result,value='FAIL','incomplete'
            verdicts.append(dict(id=cid,verdict=result,data=d and d['data'],detail=json.loads(json.dumps(value))))
    selected=[]
    for q in range(1,7):
        valid=[r for r in verdicts if f'Q{q}_' in r['id'] and r['verdict']!='FAIL']
        if valid:selected.append(max(valid,key=lambda r:(r['verdict']=='PASS_EXACT',len(str(r['detail']))))['id'])
    return dict(counts=dict(Counter(v['verdict'] for v in verdicts)),selected=selected,verdicts=verdicts)
