#!/usr/bin/env python3
"""Exact regression checks for synthesizer primitives, separate from replay."""
import math
import os
import sys
from fractions import Fraction as F
from itertools import product
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import grid_cert_engine as e

def check(ok):
    if not ok:
        raise ValueError("engine regression")

def refused(fn,*args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError("invalid input accepted")

def contains(b,x):
    check(abs(x*e.ONE-b[0])<=b[1])

def trig_test(x,pair):
    for parity,b in enumerate((pair[1],pair[0])):
        p = sum((-1)**(k//2)*x**k/math.factorial(k) for k in range(parity,61,2))
        error = abs(x)**61/math.factorial(61)
        contains(b,p-error)
        contains(b,p+error)

def eval_model(model,s):
    return sum(a*s**j for j,a in enumerate(model[0])),model[1]

def main():
    for endpoints in [(-1,2),(0,0),(1,0)]:
        refused(e.binv_pos,*endpoints)
    refused(e.ball,1,0)
    refused(e.bdivint,(1,2),-1)
    refused(e.bdot,[e.ZERO],[])
    refused(e.tdiv,((1,2,3,4),0),0)
    refused(e.PWL,e.pwl([(0,0),(0,1)],0,0))
    refused(e.Soft,dict(k=-1,U=1,wd=0))
    refused(e.kron,dict(gen=[[1,1]],nbus=1,lines=[],loads=[[1,0,1]]),None,None)
    # Both centre and radial remainders approach one unit.
    check(e.bmul((1,1),(e.ONE-1,0))==(0,2))
    for x,y in product([-2**120,-e.ONE,-1,0,1,e.ONE-1,2**130],repeat=2):
        for i,j in product([-1,1],repeat=2):
            a,b = (x,7),(y,13)
            u,v = e.fr(x+i*7),e.fr(y+j*13)
            contains(e.bmul(a,b),u*v)
            contains(e.badd(a,b),u+v)
            contains(e.bneg(a),-u)
            contains(e.bdivint(a,5),u/5)
            check(e.bsup(a)>=abs(u)*e.ONE)
    for z in [-7,-1,0,1,8]:
        x = F(z,3)
        trig_test(x,e.bsincos(e.ball(x)))
    t = ((e.ONE//3, e.ONE//8,-e.ONE//20,e.ONE//24),7)
    p = e.tdot([t],[t])
    sn,cs = e.tsincos(t)
    for s in [F(-1),F(-1,3),F(0),F(1,2),F(1)]:
        m,r = eval_model(t,s)
        for sign in [-1,1]:
            x = (m+sign*r)/e.ONE
            contains(eval_model(p,s),x*x)
            trig_test(x,(eval_model(sn,s),eval_model(cs,s)))
    law = e.PWL(e.pwl([(-1,0),(0,2),(2,-1)],0,1))
    a,b,err = law.affine(-2,3)
    for z in [-2,-1,0,2,3]:
        check(abs(law(F(z))-a*z-b)<=err)
    soft = e.Soft(dict(k=1,U=1,wd=0))
    check(soft.mode(-1,0)==("zero",0) and soft.mode(4,5)==("full",0))
    for lo,hi in [(F(-1,3),F(1,3)),(3,4),(-5,7)]:
        mode,err = soft.mode(lo,hi)
        check(err>0 and mode in {"full","trig","zero"})
    m = e.smib("test",1,1,1,2,2,2,2)
    m["sigma"] = [e.FLAT]
    dyn = e.Dyn(m,"fault")
    t0 = e.box_set([(0,0),(0,0)])
    h = F(1,128)
    ts,B,_,_ = e.advance(dyn,t0,h)
    contains(ts.hull()[0],h*h/2)
    contains(ts.hull()[1],h)
    seg = e.segment_set(dyn,t0,h,B)
    check(seg is not None)
    refused(e.segment_set,dyn,seg,h,B)
    check(e.segment_set(dyn,t0,h,[(0,0),(0,0)]) is None)
    nxt = e.advance(dyn,seg,h)[0]
    for w in [h,2*h]:
        contains(nxt.hull()[0],w*w/2)
        contains(nxt.hull()[1],w)
    check(e.captured(nxt,[[1,0],[0,1]],[0,0],F(1,100)))
    check(not e.captured(nxt,[[1,0],[0,1]],[0,0],F(1,100000)))
    print("Engine regression checks passed")

if __name__=="__main__":
    main()
