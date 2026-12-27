import m
from m import *
from multiprocessing import Pool
def job(z):
    k,U,S,a,phi,b,L,i=z
    m.U1,m.U2=U*.4,U*.6
    M=Mod(S=S,a=a,phi=phi,i=i)
    if k=='ss':
        x,_=M.run([480,450,150],lambda t:(L,L,.25,dict(b=b)),400,h=.2)
        return z,[round(v) for v in x]
    if k=='down' or k=='up':
        A,B=(1.,L) if k=='down' else (L,1.)
        x,_=M.run([480,450,150],lambda t:(A,A,.25,dict(b=b)),300,h=.2)
        w,tr=M.run(x,lambda t:(B,B,.25,dict(b=b)),200,h=.1)
        return z,[round(v) for v in x],[round(v) for v in w],round(min(r[1] for r in tr)),round(max(r[1] for r in tr))
jobs=[('ss',U,S,a,p,b,L,.08) for U in (.04,.06) for S in (2.,) for a,p in ((1,1),(.6,.95)) for b in (.08,.11) for L in (1,.8,.7,.6,.5,.4)]
jobs+=[(k,U,2.,a,1,b,L,.08) for k in('down','up') for U in (.04,.06) for a in (1,.6) for b in (.08,.11,.13) for L in (.7,.6)]
if __name__=='__main__':
    with Pool(12) as p:
        for r in p.imap(job,jobs): print(*r)
