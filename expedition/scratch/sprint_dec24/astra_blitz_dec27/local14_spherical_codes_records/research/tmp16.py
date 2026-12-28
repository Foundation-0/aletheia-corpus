exec(open('lp.py').read().split('for n in (16')[0])
# matrix columns integer surrogates as linear forms of phi
Z=[-2,F(-809,500),-1,F(-309,500),0,F(309,500),1,F(809,500),2]
def row(i):
 return [1,500*Z[i],[1500,809,0,-309,-500,-309,0,809,1500][i],*[round(v) for v in U(X[i])[3:6]]]
for i,x in enumerate(X): print(row(i),[10**6//(2-x)**k for k in range(1,5)] if i<8 else "")
for k in [8,9,10,11,12]:
 ix=[1,2,3,4,6,7] if False else [0,1,2,5,6]
 e=[10**6//(2-x)**k if k else (10**6 if i==7 else 0) for i,x in enumerate(X[:-1])]
 a=solve([[*row(i)[:len(ix)],e[i]] for i in ix])
 from math import lcm
 d=lcm(*(x.denominator for x in a))
 aa=[int(v*d) for v in a]+[0]*(6-len(a))
 print(k,d,aa)
 print([e[i]*d-sum(b*c for b,c in zip(row(i),aa)) for i in range(8)])
 print([(n,sh(F(n*(n*aa[0]-sum(v*c for v,c in zip(aa,row(8)))),d*2*10**6))) for n in [16,32,64]])
