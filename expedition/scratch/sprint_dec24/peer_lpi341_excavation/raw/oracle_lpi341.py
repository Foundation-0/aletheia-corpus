"""Small CPU witnesses for the algebra in the LPI-341 report."""
import cmath
import json
import math
from fractions import Fraction as F


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def add(a, b, sign=1):
    return [[x + sign * y for x, y in zip(row1, row2)] for row1, row2 in zip(a, b)]


def adj(a):
    return [[x.conjugate() for x in col] for col in zip(*a)]


def scale(a, z):
    return [[z * x for x in row] for row in a]


def eye(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def col(xs):
    return [[x] for x in xs]


def error(a, b):
    return max(abs(x) for row in add(a, b, -1) for x in row)


def factors(vectors, betas):
    return [add(eye(len(vectors[0])),scale(mul(k,adj(k)),beta),-1) for k,beta in zip(vectors,betas)]


def wy(vectors, betas):
    v = vectors[0]
    tri = [[betas[0]]]
    for k, beta in zip(vectors[1:], betas[1:]):
        upper = scale(mul(tri, mul(adj(v), k)), -beta)
        tri = [row + u for row,u in zip(tri,upper)] + [[0] * len(tri) + [beta]]
        v = [row + y for row,y in zip(v,k)]
    return add(eye(len(v)),mul(mul(v,tri),adj(v)),-1)


def scan_steps(state, steps):
    for a,b in steps:
        state = add(mul(a,state),b)
    return state


def compose(second, first):
    a2,b2 = second
    a1,b1 = first
    return mul(a2,a1),add(mul(a2,b1),b2)


def entry(name, observed, passed, **details):
    if not passed:
        raise ValueError(f'{name}: {observed}')
    return {'check':name,'observed':observed,**details}


def main():
    out=[]
    real_keys=[col([F(3,5),F(4,5)]),col([0,1]),col([F(5,13),F(12,13)])]
    betas=[F(1,7),F(1,2),F(4,5)]
    a,b,c=factors(real_keys,betas)
    real=mul(mul(a,b),c)
    err=error(real,wy(real_keys,betas))
    out.append(entry('real compact WY',str(err),err==0))
    determinant=real[0][0]*real[1][1]-real[0][1]*real[1][0]
    out.append(entry('real positive determinant',str(determinant),determinant==F(3,35)))
    result=[(a,col([1,2])),(b,col([-2,1])),(c,col([3,-1]))]
    x=col([F(5,4),F(-3,4)])
    lhs=compose(result[2],compose(result[1],result[0]))
    rhs=compose(compose(result[2],result[1]),result[0])
    err=error(scan_steps(x,result),scan_steps(x,[lhs]))
    out.append(entry('affine sequential and parenthesized scans',str(err),err==0 and lhs==rhs))
    keys=[col([0.6 + 0.8j,0]),col([0.6,0.8j]),col([0.8j,0.6])]
    betas_complex=[1-1j,2,0.35]
    h0,h1,h2=factors(keys,betas_complex)
    err=error(mul(mul(h0,h1),h2),wy(keys,betas_complex))
    out.append(entry('complex compact WY',err,err<1e-14))
    err=error(mul(adj(h0),h0),eye(2))
    out.append(entry('unitary complex rank-one phase factor',err,err<1e-14))
    q=col([3+2j,-4j]); values=[col([2,3]),col([1j,2]),col([3,2j])]
    lhs=col([0j,0j]); state=[[0j,0j],[0j,0j]]
    for k,v in zip(keys,values):
        lhs=add(lhs,mul(v,mul(adj(k),q))); state=add(state,mul(v,adj(k)))
    err=error(lhs,mul(state,q))
    out.append(entry('complex ket-bra reassociation',err,err<1e-14))
    x=col([0,1]); a=[[F(1,2),0],[0,1]]; b=[[F(3,4),F(-1,4)],[F(-1,4),F(3,4)]]
    diff=add(mul(mul(a,b),x),mul(mul(b,a),x),-1)
    out.append(entry('order distinguishes positive rank-one factors',str(diff[0][0]),diff[0][0]==F(1,8)))
    omega=math.pi; gamma=0.04; ts=[0.0,2.0,4.0,6.0]; end=8.0
    def ratio(times):
        weights=[math.exp(-gamma*(end-t)) for t in times]
        return abs(sum(w*cmath.exp(-1j*omega*t) for w,t in zip(weights,times))) / sum(weights)
    aligned=ratio(ts); staggered=ratio([0.0,1.0,4.0,5.0]); gap=0.37
    out.append(entry('same pulse count, different coherence',{'aligned':aligned,'staggered':staggered},aligned>0.999999 and staggered<0.03))
    decay=math.exp(-gamma*gap); det=abs(decay*math.sin(omega*gap))
    alias=abs(math.exp(-gamma)*math.sin(omega))
    out.append(entry('scalar readout rank depends on sampling gap',{'off_grid_det':det,'aliased_det':alias},det>0.8 and alias<1e-14))
    eps=1e-3
    pair=(1+eps+1j*eps)*(1-eps-1j*eps)
    symmetric=(1+1j*eps)*(1-1j*eps)
    out.append(entry('conjugate-pair phase cancellation',{'symmetric_phase':cmath.phase(symmetric),'mismatched_pair_phase':cmath.phase(pair)},abs(cmath.phase(symmetric))==0 and abs(cmath.phase(pair))>1e-6))
    print(json.dumps({'checks':out,'passed':len(out),'scope':'synthetic algebra only'},indent=2))


if __name__=='__main__':
    main()
