"""Seeded search on a fixed integer lattice, followed by exact rational reconstruction.
The descent is only a proposal mechanism. No convergence estimate enters the proof.
"""
from random import Random
from pathlib import Path
from runpy import run_path

E=1<<26


def make():
    orbits=run_path(str(Path(__file__).with_name("symmetry.py")))["ORB"]
    return [([(k,7+(k+i)%7,14+(k+j)%7) for i,j in orb for k in range(7)],t)
            for orb,t in orbits]


def jac(eq,x):
    J=[]
    for terms,t in eq:
        row=[0]*len(x)
        residual=t*E**3
        for i,j,k in terms:
            a,b,c=x[i],x[j],x[k]
            row[i]+=b*c
            row[j]+=a*c
            row[k]+=a*b
            residual-=a*b*c
        J.append([u//E for u in row]+[residual//(E*E)])
    return J


def cost(eq,x):
    return sum(((sum(x[i]*x[j]*x[k] for i,j,k in terms)-t*E**3)//(E*E))**2 for terms,t in eq)


def solve(J,n,reg):
    # normal equations, rounded elimination
    B=[[0]*(n+1) for _ in range(n)]
    for row in J:
        for i,k in enumerate(row[:-1]):
            if k:
                r=B[i]
                for j in range(i,n+1):
                    r[j]+=k*row[j]
    for i,r in enumerate(B):
        k=r[i]+reg
        if k<1:k=1
        for h in range(i+1,n):
            p=r[h]
            if p:
                s=B[h]
                for j in range(h,n+1):
                    s[j]-=p*r[j]//k
        r[i]=k
    dx=[0]*n
    for i in reversed(range(n)):
        r=B[i]
        dx[i]=(r[-1]*E-sum(r[j]*dx[j] for j in range(i+1,n)))//r[i]
    return dx


def descend(eq,x,it,lock=None):
    n=len(x)
    c=cost(eq,x)
    reg=E*E//10
    for _ in range(it):
        J=jac(eq,x)
        for i,z in (lock or {}).items():
            r=[0]*(n+1)
            r[i]=E
            r[-1]=z-x[i]
            J.append(r)
        if lock:c=cost(eq,x)+sum((x[i]-z)**2 for i,z in lock.items())
        for _ in range(8):
            dx=solve(J,n,reg)
            y=[u+v for u,v in zip(x,dx)]
            f=cost(eq,y)+sum((y[i]-z)**2 for i,z in (lock or {}).items())
            if f<c:
                x,c=y,f
                reg=max(reg//3,E)
                break
            reg*=5
        else:break
        if c<1000:break
    return c,x


def check(eq,x):
    m=len(x)//3
    abc=[]
    for h in (0,m,2*m):
        a=x[h:h+m]
        p=max(map(abs,a))
        if not p:return
        for d in range(1,129):
            v=[(u*d+p//2)//p for u in a]
            if max(abs(u*d-q*p) for u,q in zip(a,v))*100<p:
                abc+=v
                break
        else:return
    vals=[(sum(abc[i]*abc[j]*abc[k] for i,j,k in terms),t) for terms,t in eq]
    den=next(a*t for a,t in vals if t)
    if den and all(k==t*den for k,t in vals):return abc,den


def discover():
    eq=make()
    m=21
    rng=Random(19)
    for trial in range(21):
        c,x=descend(eq,[rng.randint(-E,E) for _ in range(m)],50)
        if c>10**9:continue
        v=check(eq,x)
        if v:return trial,v
        lock={}
        for h in (0,7):
            j=max(range(h,h+7),key=lambda j:abs(x[j]))
            lock[j]=x[j]
        for _ in range(8):
            j=min((j for j in range(m) if j not in lock),key=lambda j:abs(x[j]))
            if abs(x[j])*3>E:break
            lock[j]=0
            c,x=descend(eq,x,20,lock)
            if c>10**10:break
            v=check(eq,x)
            if v:return trial,v
    raise ArithmeticError("no seeded hit")


if __name__=="__main__":
    print(discover())
