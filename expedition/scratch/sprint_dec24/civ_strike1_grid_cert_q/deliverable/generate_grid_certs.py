#!/usr/bin/env python3
"""Construct benchmark witnesses using the dyadic engine. No proof by simulation."""
import json
import math
import os
import sys
from fractions import Fraction as F
ROOT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ROOT)
import grid_cert_engine as e

Q = 1 << 60
ORDER = 9

def encode(box):
    return [[math.floor(a*Q), math.ceil(b*Q)] for a,b in box]

def decode(box):
    return [(F(a,Q), F(b,Q)) for a,b in box]

def slab(xs, pad):
    out = []
    for m,r in xs:
        dr = math.ceil(pad*r) + 128
        out.append((e.fr(m-r-dr),e.fr(m+r+dr)))
    return decode(encode(out))

def path(dyn, X, duration, step):
    # Retain plain endpoint boxes, so a verifier need not trust any basis changes.
    rows = []
    t = F(0)
    while t < duration:
        x = [e.ball(*v) for v in X]
        h = min(step, duration-t)
        while True:
            B = slab(x, F(1,10))
            for _ in range(16):
                sm = dyn.compile(B)
                f = [(m,r+err) for (m,r),err in zip(sm.field([e.ball(*b) for b in B]),sm.eps)]
                img = [e.badd(v,e.bmul(e.ball(0,h),w)) for v,w in zip(x,f)]
                if all(lo <= e.fr(m-r) and e.fr(m+r) <= hi for (lo,hi),(m,r) in zip(B,img)):
                    break
                B = slab(img,F(1,6))
            else:
                raise ValueError("no Picard inclusion")
            if not any(sm.eps) or h <= (F(1,2048) if X[0][0]>4 else F(1,524288)):
                break
            h /= 2
        if any(sm.eps):
            method = "range"
            endpoint = [e.badd(v,e.bmul(e.ball(h),w)) for v,w in zip(x,f)]
        else:
            method = "series"
            a = sm.series(x,ORDER,e.ball(h))[0]
            rem = sm.series([e.ball(*b) for b in B],ORDER+1,e.ball(h))[0][-1]
            endpoint = [(sum(z[0] for z in col), sum(z[1] for z in col)) for col in zip(*a,rem)]
        X = slab(endpoint,F(1,1000))
        rows.append([str(h),method,encode(B),encode(X)])
        t += h
    return rows,X

def single(improved,unsafe):
    law = dict(K="1/100",wd="2",a="13/20",kap="2/5",U2="8/25") if improved else None
    name = 'aware' if improved else 'droop'
    m = e.smib(name,'1/100','4/5','1/25',2,2,'6/5','6/5',law)
    # Root enclosure is certified independently by a sign change.
    X = decode(encode([(F('0.41151684606748'),F('0.41151684606750')),(0,0)]))
    t = F((186 if improved else 111)+int(unsafe),1000)
    fault,y = path(e.Dyn(m,'fault'),X,t,F(1,100))
    post,z = path(e.Dyn(m,'post'),y,(F(69,50) if improved else F(7,5)) if unsafe else F(7,20),F(1,100))
    proof = ({"barrier":"67/10","speed":"10"} if unsafe else
             {"left":"-1","right":"231/100" if improved else "167/100",
              "level":"1953/5000" if improved else "83/1000","epsilon":"1/100000"})
    return dict(model=m,claim="UNSAFE" if unsafe else "SAFE",T=str(t),x0=encode(X),fault=fault,
                post=post,proof=proof,angle="5/2",speed="12",real="-2",imag2="40*sqrt(21)-4")

def network(n):
    m = e.nine_bus('mesh'+str(n),['.012']*3,['.24']*3,[4]*3,gfm=[True]*3)
    m["current_cap"]="8"
    t = F(3,50)
    if n == 4:
        m["grid"] = dict(nbus=4, E=["1"]*3,gen=[[i,"1/5"] for i in range(1,4)],
                         lines=[[i,j,"0","1/4","0"] for i,j in [(1,2),(2,3),(3,1),(1,4),(2,4),(3,4)]],
                         loads=[[4,"3","-1/2"]])
        m['networks']['fault']['fault']=2
        m['networks']['post']['open']=[2,3]
    eq = e.Dyn(m,'pre').equilibrium([0]*5)
    X = decode(encode([(F(a)-F(1,10**11),F(a)+F(1,10**11)) for a in eq]))
    term,W,c,rho = e.terminal(m,[0]*5,lam_frac=.25)
    term.update(outer="30",lam="4")
    fault,y = path(e.Dyn(m,'fault'),X,t,F(1,200))
    post,z = path(e.Dyn(m,'post'),y,F(1,5),F(1,200))
    if not e.captured(e.box_set(z),W,c,rho):
        raise ValueError("missed terminal")
    adm = {k:[[[str(u),str(v)] for u,v in row] for row in e.kron(m['grid'],d['fault'],d['open'])]
           for k,d in m['networks'].items()}
    return dict(model=m,claim="RIDE",T=str(t),x0=encode(X),fault=fault,post=post,
                proof=term,angle="3/2",speed="8",admittance=adm)

def main():
    os.makedirs(os.path.join(ROOT,"certificates"),exist_ok=True)
    for key,make in [('droop_safe',lambda:single(False,False)),('droop_unsafe',lambda:single(False,True)),
                     ('aware_safe',lambda:single(True,False)),('aware_unsafe',lambda:single(True,True)),
                     ('mesh4',lambda:network(4)),('mesh9',lambda:network(9))]:
        doc = make()
        with open(os.path.join(ROOT,'certificates',key+'.json'),'w',encoding='ascii') as f:
            json.dump(doc,f,sort_keys=True,separators=(',',':'))
            f.write('\n')
        print(key,len(doc['fault']),len(doc['post']),flush=True)

if __name__ == '__main__':
    main()
