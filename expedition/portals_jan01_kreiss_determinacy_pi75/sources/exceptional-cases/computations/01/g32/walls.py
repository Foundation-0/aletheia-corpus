"""All hyperplanes and all Calogero--Moser families of G32."""
import trunc as t
from trunc import p,arr,id4,matinv,key,inv
from math import gcd
import numpy as np, json
t.load()
T=t.T
z=t.z
S=t.sizes
R=t.reps
n=len(S)
A=arr([matinv(g) for g in R])
J=[t.ctable[key(g)][0] for g in A]
assert np.all((T[:,J]*S%p@T.T-np.eye(n,dtype=int)*155520)%p==0)
L=arr(json.load(open('g32.json'))['T'])
a,b=L[:,1].T
assert np.all(L[:,4]==np.stack([a-b,-b],axis=1))
D=L[:,0,0,None]
E=40*np.stack([2*a-b,-a+2*b,-a-b],axis=1)
assert np.all(E%D==0)
E=E//D
def normal(h):
    d=gcd(*h)
    if d==0:return None
    return tuple(map(int,h//(d if next(x for x in h if x)>0 else -d)))
walls={normal(x-y) for x in E for y in E}
walls.remove(None)
print(len(walls),'Euler walls',flush=True)
def adams():
    G=np.zeros((n,n),bool)
    X=np.tile(id4,(n,1,1))
    for i in range(1,155521):
        X=X@A%p
        f=X.trace(axis1=1,axis2=2)%p
        H=(T[:,J]*(S*f%p)%p@T.T)%p
        G|=(H!=0)|(H.T!=0)
        if np.all(X==id4):print('exponent',i);return G
G=adams()
def lower(e):
    C=G & np.all(e[:,None]==e[None,:],axis=2)
    for i in range(n):C |= C[:,i,None]&C[i,None,:]
    return [[int(k+1) for k in np.flatnonzero(q)] for j,q in enumerate(C) if np.argmax(q)==j]
Z={d:t.calc(d) for d in [4,6]}
def upper(h,e,k):
    if h:
        _,b,c=h;u=(z*b-z*z*c)%p;v=(z*z*b-z*c)%p
    B={}
    col=[e]
    for d,X in Z.items():
        if d<=k:col.append((X@arr([pow(u,d-i,p)*pow(v,i,p)%p for i in range(d+1)])%p)[:,None] if h else X)
    for i,x in enumerate(np.column_stack(col)):B.setdefault(tuple(x),[]).append(i+1)
    return list(B.values())
test={normal(arr(x['h'])):x['parts'] for x in json.load(open('g32-test.json'))}
out=[]
for h in [None]+sorted(walls):
    e=E if not h else (E@arr([0,-h[2],h[1]]))[:,None]
    P=lower(e)
    if h in test:assert P==test[h],(h,P,test[h])
    if not h:generic=P
    for k in (1,4,6):
        if P==upper(h,e,k):break
    else:print('OPEN',h,len(P),len(upper(h,e,6)));continue
    out.append(dict(h=h,d=k,parts=P))
assert set(test)<=walls|{None}
print('resolved',len(out),'generic blocks',len(generic))
for k in (1,4,6):print('degree',k,sum(x['d']==k for x in out))
special=[x for x in out if x['h'] and x['parts']!=generic]
print('special',len(special),'other',len([x for x in special if x['h'] not in test]))
assert len(out)==len(walls)+1
json.dump(out,open('G32walls.json','w'))
