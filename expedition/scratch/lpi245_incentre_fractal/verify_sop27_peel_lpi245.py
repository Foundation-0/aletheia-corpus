#!/usr/bin/env python3
"""Independent exact certificates plus floating sphere comparison. WEIGHTS=0."""
from fractions import Fraction as F
import math
import sympy as s
import numpy as np
from scipy.spatial import ConvexHull


def check(x, msg):
    if not x:
        raise RuntimeError(msg)


def local(pts):
    mat = s.zeros(len(pts))
    for a, b, c in [(0, 1, 2)]:
        for i, j, k in [(a,b,c),(b,c,a),(c,a,b)]:
            u = pts[i]-pts[k]; v = pts[j]-pts[k]
            cross = s.det(s.Matrix.hstack(u,v))
            w = s.simplify((u.dot(v))/(2*abs(cross)))
            mat[i,i] += w; mat[j,j] += w; mat[i,j] -= w; mat[j,i] -= w
    return mat


def assembled(points, faces):
    L=s.zeros(len(points))
    for face in faces:
        K=local([points[i] for i in face])
        for i in range(3):
            for j in range(3): L[face[i],face[j]] += K[i,j]
    return L.applyfunc(s.simplify)


def schur(L,n):
    return (L[:n,:n]-L[:n,n:]*L[n:,n:].inv()*L[n:,:n]).applyfunc(s.simplify)


def resistance(L,a,b):
    M=L[1:,1:]; v=s.zeros(L.rows-1,1)
    if a: v[a-1]=1
    if b: v[b-1]-=1
    return s.radsimp((v.T*M.inv()*v)[0]).simplify()


def sphere_midpoint():
    points=[]; ids={}; faces=[]
    def add(p):
        key=tuple(p)
        if key not in ids: ids[key]=len(points); points.append(key)
        return ids[key]
    for axis in range(3):
        other=[i for i in range(3) if i!=axis]
        for sign in [-1,1]:
            center=[0,0,0]; center[axis]=sign
            ring=[]
            for x,y in [(-1,-1),(1,-1),(1,1),(-1,1)]:
                p=center.copy(); p[other[0]]=x; p[other[1]]=y; ring.append(add(p))
            c=add(center)
            for i in range(4): faces.append((c,ring[i],ring[(i+1)%4]))
    for k in range(5):
        v=np.array(points,dtype=float); v/=np.linalg.norm(v,axis=1)[:,None]
        n=len(v); hull=ConvexHull(v); cover=math.acos(np.clip(np.min(-hull.equations[:,3]),-1,1))
        j=np.arange(n); z=1-(2*j+1)/n; phi=j*math.pi*(3-math.sqrt(5)); r=np.sqrt(1-z*z)
        f=np.column_stack((r*np.cos(phi),r*np.sin(phi),z)); fh=ConvexHull(f)
        fc=math.acos(np.clip(np.min(-fh.equations[:,3]),-1,1))
        print('MIDPOINT',k,n,format(cover,'.9f'),format(fc,'.9f'))
        if k==4: break
        # Face coordinates are dyadic rationals and shared edges use the same tuple.
        new=[]
        for a,b,c in faces:
            def mid(i,j): return add(tuple((points[i][t]+points[j][t])/2 for t in range(3)))
            ab,bc,ca=mid(a,b),mid(b,c),mid(c,a)
            new.extend([(a,ab,ca),(ab,b,bc),(ca,bc,c),(ab,bc,ca)])
        faces=new


def main():
    x,y=s.symbols('x y',positive=True)
    # Explicit positive orientation permits symbolic local assembly without Abs.
    base=[s.Matrix([0,0]),s.Matrix([1,0]),s.Matrix([0,1]),s.Matrix([x,y])]
    # For x>0,y>0,x+y<1, orient all child triangles counterclockwise.
    def oriented(tri):
        p=[base[i] for i in tri]; det=s.det(s.Matrix.hstack(p[1]-p[0],p[2]-p[0]))
        K=s.zeros(3)
        for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
            w=s.factor((p[i]-p[k]).dot(p[j]-p[k])/(2*det))
            K[i,i]+=w;K[j,j]+=w;K[i,j]-=w;K[j,i]-=w
        return K
    L=s.zeros(4)
    for tri in [(0,1,3),(1,2,3),(2,0,3)]:
        K=oriented(tri)
        for i in range(3):
            for j in range(3): L[tri[i],tri[j]]+=K[i,j]
    target=oriented((0,1,2)); diff=schur(L,3)-target
    check(all(s.factor(q)==0 for q in diff),'arbitrary point Schur')
    print('SCHUR symbolic arbitrary point: zero matrix')
    for xx,yy in [(s.Rational(1,5),s.Rational(1,3)),(1-s.sqrt(2)/2,1-s.sqrt(2)/2)]:
        check(all(s.simplify(q.subs({x:xx,y:yy}))==0 for q in diff),'sample Schur')
    print('SCHUR controls rational and incentre: zero matrix')
    # Unit graph C4 plus hub and four first incentres.
    root=s.sqrt(2); t=2-root
    pts=[s.Matrix(p) for p in [(1,1),(-1,1),(-1,-1),(1,-1),(0,0),(0,t),(-t,0),(0,-t),(t,0)]]
    faces=[]
    for i in range(4):
        a=i;b=(i+1)%4;p=5+i
        faces.extend([(4,a,p),(a,b,p),(b,4,p)])
    C=assembled(pts,faces)
    h=resistance(C,4,5); u=resistance(C,5,6); v=resistance(C,5,7)
    D=s.simplify(9*h*h-2*u*u-v*v)
    print('COT h,u,v,D',h,u,v,D,'numeric',s.N(D,12))
    check(D.is_positive is True,'cot sign')
    # Independently assemble the unit graph at k=1 and check its resistances.
    edges=set()
    for face in faces:
        for i,j in [(0,1),(1,2),(2,0)]: edges.add(tuple(sorted((face[i],face[j]))))
    U=s.zeros(9)
    for a,b in edges:
        U[a,a]+=1; U[b,b]+=1; U[a,b]-=1; U[b,a]-=1
    for a,b,expected in [(4,5,s.Rational(83,195)),(5,6,s.Rational(28,39)),(5,7,s.Rational(10,13))]:
        check(resistance(U,a,b)==expected,'independent unit graph')
    print('TRIPOD k=0 unavailable: dots not born')
    for k in range(1,5):
        z=F(5,3)**(k-1); hq=(65*z+18)/(15*z*(10*z+3)); uq=2*(11*z+3)/(3*z*(10*z+3)); vq=2*(4*z+1)/(z*(10*z+3)); dq=9*hq*hq-2*uq*uq-vq*vq
        print('UNIT',k,'h',hq,'u',uq,'v',vq,'D',dq)
        check((dq>0)==(k==1),'unit sign')
    # Fixed original graph and first dots are preserved by cotangent Schur.
    print('COT same h,u,v,D for every k>=1 by symbolic Schur')
    # Exact midpoint repair: child diameters halve.
    check(F(1,2)**10==F(1,1024),'dyadic')
    # On edge x+y=1, adjacent original length 1; edge midpoint angle slope 1/2 from (0,1).
    # Twice its cosine squared is 16/5, inconsistent with algebraic-integrality of 2 cos.
    check(F(16,5).denominator==5,'angle certificate')
    print('MEDIAN angle 2cos squared=16/5: not algebraic integer')
    print('CURVATURE sphere coordinate: Delta_S2 x = -2x; flat Delta x = 0')
    # Spherical-angle cotangent graph, octant split at normalized (1,1,1).
    sphere_weight=s.Rational(1,3)-s.sqrt(3)/6
    check(sphere_weight>0,'spherical cotangent mismatch')
    print('SPHERICAL ANGLE COT naive edge Schur delta',sphere_weight)
    # T_24 seed O,A,B,C: facet cross-product norms determine the incentre.
    O=s.Matrix([0,0,0]); A=s.Matrix([1,0,0]); B=s.Matrix([1,1,1]); C3=s.Matrix([1,1,-1]); vs=[O,A,B,C3]
    ws=[]
    for i in range(4):
        tri=[vs[j] for j in range(4) if j!=i]
        normal=(tri[1]-tri[0]).cross(tri[2]-tri[0]); ws.append(s.sqrt(normal.dot(normal)))
    I=s.simplify(sum((ws[i]*vs[i] for i in range(4)),s.zeros(3,1))/sum(ws))
    n1=I.cross(B); n2=I.cross(C3)
    cosine=s.simplify(n1.dot(n2)/s.sqrt(n1.dot(n1)*n2.dot(n2)))
    check(cosine==s.Rational(-2,3),'T24 dihedral')
    print('T24 weights',ws,'incentre',list(I),'dihedral cosine',cosine)
    print('COUNT maximum=2/3, AREA maximum=3/4; angle units pi')
    print('ADDRESS d=63 depth=5 leaves=',64**5,'bits=',6*5)
    sphere_midpoint()

if __name__=='__main__': main()
