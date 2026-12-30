import json,math,re,sys
D=json.load(open('../kerr_newman_kappa_spin/predictions.json')); C={(c['a'],c['Q']):c for c in D['constants']}
from asym import solve
pw=lambda x: "10"+str(int(round(math.log10(x)))).translate(str.maketrans("0123456789","⁰¹²³⁴⁵⁶⁷⁸⁹"))
m=lambda s: str(s).replace("-","−")
f=lambda x,n: m("%.*f"%(n,x))
grid=["| (a, Q) | c1 | S | C | | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ |","|---|---|---|---|---|---|---|---|---|---|"]
for a,Q in ((.3,0.),(.6,0.),(.9,0.),(.3,.5),(.6,.5)):
    c=C[a,Q]; R=[r for r in D['grid'] if (r['a'],r['Q'])==(a,Q)]; n=4 if Q else 3
    grid.append("| (%g, %g) | %s | %s | %s | full equations | %s |"%(a,Q,f(c['c1'],4 if c['c1']<100 else 2),f(c['S'],5),f(c['C'],4)," | ".join(f(r['kappa_full'],n) for r in R)))
    grid.append("| | | | | C + S ln(E_c/c1) | %s |"%" | ".join(f(r['kappa_next_order'],n) for r in R))
    grid.append("| | | | | exact slices | %s |"%" | ".join(f(r['kappa_semi_exact'],n) for r in R))
grid[0]=grid[0].replace("| | 10⁴","| E_c/c1 = | 10⁴")
sp=["| Q | C(Q) | S | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ |","|---|---|---|---|---|---|---|---|"]
for Q in (.5,.9,.99):
    R=[r for r in D['spinless'] if r['Q']==Q]
    sp.append("| %g | %s | %s | %s |"%(Q,f(R[0]['C'],6),f(R[0]['S'],6)," | ".join(f(r['kappa_equations']-r['kappa_next_order'],5) for r in R)))
nine=["| a | Q | E_c | Full equations | Published | Exact slices | Next order | Leading order |","|---|---|---|---|---|---|---|---|"]
PUB={(.1,.9,30.):.4046,(.1,.9,100.):.3758,(.5,.5,30.):.4517,(.5,.5,100.):.3980,(.5,.5,300.):.3709,(.9,.2,30.):1.2615,(.9,.2,100.):1.2274,(.6,0.,30.):.5382,(.6,0.,100.):.4742}
nx=lambda r: r['area_leading']*math.exp(2/3*r['kappa_next_order']/r['ratio'])
for r in D['nine_cases']:
    nine.append("| %g | %g | %g | %.6f | %.4f | %.4f | %s | %.4f |"%(r['a'],r['Q'],r['E_c'],r['area_full'],PUB[r['a'],r['Q'],r['E_c']],r['area_semi_exact'],"%.4f"%nx(r) if r['next_order_applies'] else "does not apply",r['area_leading']))
ah=["| a | Q | E_c | kappa, exact slices | kappa, next order | kappa, full equations | area/4π, exact slices |","|---|---|---|---|---|---|---|"]
for r in D['ahead']: ah.append("| %g | %g | %s | %s | %s | %s | %.7f |"%(r['a'],r['Q'],pw(r['E_c']),f(r['kappa_semi_exact'],3),f(r['kappa_next_order'],3),f(r['kappa_full'],3) if 'kappa_full' in r else "not run",r['area_semi_exact']))
se=["| a | Q | Published | Full equations | Next order | Exact slices |","|---|---|---|---|---|---|"]
P7={(.1,.9):"1.000",(.3,.7):"1.001",(.5,.5):"1.001",(.9,.2):"1.002",(.6,0.):"1.013",(.3,0.):"1.071"}
for r in D['at_1e7']:
    e=r['ratio']**-.5; se.append("| %g | %g | %s | %.5f | %.5f | %.5f |"%(r['a'],r['Q'],P7[r['a'],r['Q']],r['ratio_full'],1+r['kappa_next_order']*e,1+r['kappa_semi_exact']*e))
fit={}
for a,Q in ((.3,.5),(.6,.5)):
    R=[r for r in D['grid'] if (r['a'],r['Q'])==(a,Q)]; L=[math.log(r['ratio']) for r in R]; e=[r['ratio']**-.5 for r in R]
    fit[a]=solve([[1.,l,x,x*l,x*x] for l,x in zip(L,e)],[r['kappa_full'] for r in R])[1]
g=[r for r in D['grid'] if r['a']==.6 and r['Q']==0][0]; X=D['near_extremal']; c2=None
sys.path.insert(0,'.'); from asym import closed
c2=closed(X['critical_spin_uncharged'],0.)['c2']
cr=", ".join("%.3f"%(r['ln_ratio_full']/((18*c2)**(1/3)/6*r['E_c']**(-2/3))) for r in X['at_critical'])
sup=lambda x: m("%.3f"%(x*1e4))+"·10⁻⁴"
rep={"GRIDTABLE":"\n".join(grid),"SPINLESSTABLE":"\n".join(sp),"NINETABLE":"\n".join(nine),"AHEADTABLE":"\n".join(ah),"SEVENTABLE":"\n".join(se),"FITA":f(fit[.3],4),"FITB":f(fit[.6],4),
 "WINDOW":"0.670","SEMIOFF":"%.2f"%abs(g['kappa_full']-g['kappa_semi_exact']),"EXPOFF":"%.0f"%abs(g['kappa_full']-g['kappa_next_order']),"CRITVAL":cr,"SLICEMIN":sup(X['slice_minimum']),"EXTVAL":", ".join(sup(r['ln_ratio_full']) for r in X['beyond'])}
gs=["| a | Q | E_c/c1 = 10⁴ | 10⁶ | 10⁸ |","|---|---|---|---|---|"]
for a,Q in ((.3,0.),(.6,0.),(.9,0.),(.3,.5),(.6,.5)):
    R={round(math.log10(r['ratio'])):r for r in D['grid'] if (r['a'],r['Q'])==(a,Q)}; n=3 if Q else 2
    gs.append("| %g | %g | %s |"%(a,Q," | ".join("%s (%s)"%(f(R[k]['kappa_full'],n),f(R[k]['kappa_next_order'],n)) for k in (4,6,8))))
ns=["| Q | a | E_c | Full equations | Exact slices | C + S ln |","|---|---|---|---|---|---|"]
for r in D['nine_cases']: ns.append("| %g | %g | %g | %.6f | %.4f | %s |"%(r['Q'],r['a'],r['E_c'],r['area_full'],r['area_semi_exact'],"%.4f"%nx(r) if r['next_order_applies'] else "outside its range"))
hs=["| Q | a | kappa at 10⁸, full equations | 10⁸, exact slices | 10⁹, exact slices |","|---|---|---|---|---|"]
for i in range(0,8,2):
    u,v=D['ahead'][i:i+2]; hs.append("| %g | %g | %s | %s | %s |"%(u['Q'],u['a'],f(u['kappa_full'],3),f(u['kappa_semi_exact'],3),f(v['kappa_semi_exact'],3)))
G=D["grid"]
rep.update(GRIDCH="%.2g"%max(r["kappa_full_grid_change"] for r in G),GRIDLOW="%.1g"%(1.05*max(r["kappa_full_grid_change"] for r in G if r["ratio"]<2e6)),GRIDSHORT="\n".join(gs),NINESHORT="\n".join(ns),AHEADSHORT="\n".join(hs),SEMIK=f(g['kappa_semi_exact'],2),FULLK=f(g['kappa_full'],2),EXTLAST=sup(X['beyond'][-1]['ln_ratio_full']))
if __name__=="__main__":
    s=open(sys.argv[1]).read()
    for k,v in rep.items(): s=s.replace(k,v)
    open(sys.argv[2],'w').write(s)
