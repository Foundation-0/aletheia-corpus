from export import *
fi=120.5;_,r,F=pickle.load(open('full_455_120.5.pkl','rb'));l=Lift(4,5,forb(5,5),lb=1);f=1/fi
free=freeidx(l,f);assert len(free)==len(r['g']);den=10**10;Rs=kerR(l,f);Qf=[]
for b,Qb in zip(r['bl'],r['Q']):
    R=Rs[b];X=Qb if R is None else R@Qb@R.T;Qf.append(np.rint(den*(X+3e-8*np.eye(len(X)))).astype(np.int64).astype(object))
lam=[int(round(x*den)) if x>1e-8 else 0 for x in r['lam']];g=[int(round(x*den)) for x in r['g']]
c=build(l,'2/241',r['cuts'],lam,free,g,[np.eye(len(x),dtype=int) for x in Qf],Qf,den)
json.dump(c,open('strict_cert.json','w'),separators=(',',':'))
tb=V.tables(c,V.rules());ph=[V.phi(tb,*h) for h in V.patterns(V.rules())]
print('max phi(f0)',max(a-b*f for a,b in ph)/(192*den),'max phi(1/4)',max(a-b/4 for a,b in ph)/(192*den),'min B',min(b for a,b in ph)/(192*den))
tb,*x=V.verify(c);print('STRICT OK',x,tb['dims'],tb['cuts'])
