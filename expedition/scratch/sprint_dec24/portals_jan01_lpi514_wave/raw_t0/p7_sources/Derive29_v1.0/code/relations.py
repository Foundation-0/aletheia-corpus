"""Search without any model: do products of two or three measured numbers of the Standard Model at v_R come out as simple numbers more often than chance allows?
18 numbers: nine masses over v, three quark mixings, two neutrino mixings, sqrt of the splittings' ratio, three couplings.
Relation: prod q_i^n_i = 2^(a/2) 3^(b/2), n_i in {+-1,+-2}, at most three different q; price of the constant |a|+|b|.
Control: the same search on 1000 sets in which every number is moved by a random factor between 1/2 and 2."""
import sys, itertools, math, numpy as np; from running import *; import data as D
L=11.276; k=3.69e-3; T=[math.log(q/3.1*k*10**L) for q in(2.8,4.3,10.8)]; EX=dict(L3=[math.log(k*10**L)]+T,Ld=[math.log(1070.)]+T)
y,C9=withcov(L,**EX); _,o=measured(L,True,**EX)
NAMES=['m_'+n for n in NM]+['Vus','Vcb','Vub','sin12','sin13','sqrt(dm21/dm31)','alpha_Y','alpha_2','alpha_3']
g=o['g']; al=[g[0]**2*.6/4/math.pi,g[1]**2/4/math.pi,g[2]**2/4/math.pi]
q=np.array(list(np.log(y))+[math.log(D.CKM['Vus'][0]),math.log(D.CKM['Vcb'][0]*o['fV']),math.log(D.CKM['Vub'][0]*o['fV']),.5*math.log(D.NU['s12'][0]),.5*math.log(D.NU['s13'][0]),.5*math.log(D.NU['dm21'][0]/D.NU['dm31'][0])]+[math.log(a) for a in al])
S=np.zeros((18,18)); S[:9,:9]=C9; rel=[.003,.018,.0227,.5*.0181,.5*.025,.5*.0109,.002,.002,.006]
for i,e in enumerate(rel): S[9+i,9+i]=e*e
S[range(18),range(18)]+=.002**2
VEC=[]
for a,b in itertools.combinations(range(18),2):
    for s in((1,1),(1,-1),(2,1),(2,-1),(1,2),(1,-2)): v=np.zeros(18); v[a],v[b]=s; VEC.append(v)
for a,b,c in itertools.combinations(range(18),3):
    for s in itertools.product((1,),(1,-1),(1,-1)): v=np.zeros(18); v[[a,b,c]]=s; VEC.append(v)
    for j in range(3):
        for s in itertools.product((1,-1),(1,-1)): 
            e=[0,0,0]; e[j]=2; o_=[i for i in range(3) if i!=j]; e[o_[0]],e[o_[1]]=s; v=np.zeros(18); v[[a,b,c]]=e; VEC.append(v)
VEC=np.array(VEC); SIG=np.sqrt(np.einsum('ij,jk,ik->i',VEC,S,VEC)); ok=SIG<.03; VEC=VEC[ok]; SIG=SIG[ok]
CON=sorted([(abs(a)+abs(b),.5*(a*math.log(2)+b*math.log(3)),a,b) for a in range(-6,7) for b in range(-4,5) if abs(a)+abs(b)<=6])
CC=np.array([c[1] for c in CON]); CP=np.array([c[0] for c in CON])
def hits(x,pmax):
    z=VEC@x; d=np.abs(z[:,None]-CC[None,:CP.searchsorted(pmax,'right')]); return (d<1.0*SIG[:,None]).any(1).sum()
if __name__=='__main__':
    print('%d monomials with a total error below 3 %%, %d constants'%(len(VEC),len(CON)))
    rng=np.random.default_rng(3); SH=[q+rng.uniform(-math.log(2),math.log(2),18) for _ in range(1000)]
    for pm in(0,1,2,3,4):
        n=hits(q,pm); m=np.array([hits(s,pm) for s in SH]); print('price <= %d (%2d constants): %4d relations hold within one error ; made-up sets %.1f +- %.1f ; share with as many %.3f'%(pm,CP.searchsorted(pm,'right'),n,m.mean(),m.std(),(m>=n).mean()))
    z=VEC@q; out=[]
    for i in range(len(VEC)):
        for c in CON:
            d=abs(z[i]-c[1])
            if d<1.0*SIG[i]: n=1+2*c[0]**2+2*c[0]; out.append((n*SIG[i]*2*(1 if (VEC[i]!=0).sum()==2 else 6),SIG[i],z[i]-c[1],i,c)); break
    out.sort(key=lambda t:t[0]); print('the sharpest and simplest:')
    for t in out[:28]:
        v=VEC[t[3]]; print('   %-46s = 2^(%d/2) 3^(%d/2) = %.4f ; off by %+.2f %% (error %.2f %%)'%(' '.join('%s^%d'%(NAMES[j],v[j]) for j in np.nonzero(v)[0]),t[4][2],t[4][3],math.exp(t[4][1]),100*t[2],100*t[1]))
