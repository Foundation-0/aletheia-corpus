from jobs import *
S4={'S_um':400.}
NM={'ro':'SWRO + MVR','bat':'Batch RO + MVR','cas3':'3-stage OARO cascade','cas2':'2-stage OARO cascade','cas4':'4-stage OARO cascade','hyb':'Batch RO + tapered column','hybm':'Batch RO + tapered column + MVR'}
AB={'hyb':'full design','nobleed':'no sweep bleed','notaper':'one sweep draw, no bleed','nooffset':'draws only from own retentate','noiso':'sweep return mixed at cycle start','crofront':'continuous RO front end','hyb4':'4 column sections','hyb2':'2 column sections'}
def e(b,lab): return dict(label=lab,arch=b['arch'],phys=b['ph'],design=b['design'])
def feas(b): return b and b['area']<=b['cap']*1.002
FL={'S_um':400.,'A_lmh_bar':1.05,'B_lmh':0.15,'km':1.54e-5}
D=dict(description="Frozen optimised designs. Molalities in mol/kg water; sweeps as [kg water per kg column-brine water, tap molality]; pressures in bar gauge; j in LMH; sections listed from the brine end down.",
 conventions=dict(feed_gL=35,brine_gL=250,P_max_bar=75,batch_per_pass_fraction=0.10,batch_downtime_fraction=0.05,area_cap_m2_per_m3_per_day=14),
 main=[e(best(n,14.,S4),NM[n]) for n in ('ro','cas3','bat','hyb','hybm')],
 ablation=[e(best(n,14.,S4),AB[n]) for n in ('nobleed','notaper','nooffset','noiso','crofront','hyb4','hyb2')]+[e(best(n,14.,S4),NM[n]) for n in ('cas2','cas4')],
 area_pareto=[],S_sweep=[],fouling=[])
for c in (6.,8.,10.,11.4,12.,14.,20.):
    for n in ('hybm','cas3'):
        b=best(n,c,S4)
        if feas(b): D['area_pareto'].append(e(b,f"{NM[n]}, cap {c:g}"))
        elif b: print('infeasible',n,c,b['area'])
for S in (100,200,300,400,450,500,520,540,560,580,600,700,800,1000,1200):
    for n in ('hybm','cas3','hyb'):
        b=best(n,14.,{'S_um':float(S)})
        if n=='hyb' and S<600: continue
        if feas(b): D['S_sweep'].append(e(b,f"{NM[n]}, S={S}"))
        elif b: print('infeasible at cap',n,S,round(b['area'],2))
for n in ('ro','cas3','bat','hybm'):
    b=best(n,14.,FL)
    if feas(b): D['fouling'].append(e(b,NM[n]+', fouled'))
    elif b: print('fouled infeasible',n,b['area'])
json.dump(D,open('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld/deliverable/architectures.json','w'),indent=1)
print({k:len(v) for k,v in D.items() if isinstance(v,list)})
