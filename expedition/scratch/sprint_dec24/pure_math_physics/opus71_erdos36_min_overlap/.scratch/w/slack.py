from ccp import *
S=[int(z) for z in sys.argv[1].split(",")];nf=int(sys.argv[2]);sym=int(sys.argv[3])
fr=list(range(1,61))
r=solve(fr,(0,0),{m:(v,v) for m,v in zip(S,map(float,sys.argv[4].split(",")))},{m:(0.,0.) for m in S},nf,3*nf,nobox=True,concave=S,sym=bool(sym))
lo=0 if sym else -1
e=np.linspace(2*lo,2,3*nf+1);w=2 if sym else 1
sl=[];neq=r["neq"]
for m in fr:
    xi=np.pi*m/2;A=w*(r["M"]@cint(xi,e[:-1],e[1:]));s=2*np.sin(xi)/xi
    sl.append((m,round(float(s*r["al"][m]-A-r["al"][m]**2-r["be"].get(m,0)**2),4),round(float(r["al"][m]),3)))
print(r["val"],r["status"]);print("slack>1e-3 (m,slack,alpha):",[x for x in sl if x[1]>1e-3])
print("total slack",sum(x[1] for x in sl),"int f(1-f)",w*np.sum(r["f"]*(1-r["f"]))*( (1-lo)/nf))
print(np.round(r["f"][-min(nf,100):][::2],2)); print("M near 0",np.round(r["M"][(0 if sym else 3*nf//2):][:14],3))
