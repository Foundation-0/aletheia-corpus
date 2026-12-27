import sys,time,json
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable')
import universal_cert_compiler as U
from fractions import Fraction as F
JOBS=int(__import__("os").environ.get("JOBS","4"))
sel=sys.argv[1]; what=sys.argv[2] if len(sys.argv)>2 else 'all'
spec=U.Spec(U.load_json(open(f'{sys.path[0]}/specs/domain_{sel}.json').read()))
t=time.time()
def lap(m):
    global t
    print(m,round(time.time()-t,2)); t=time.time()
bad=None
if what in('all','cliff'):
    c,bad=U.compile_cliff(spec,JOBS)
    print('cliff',float(F(c['safe_at'])),float(F(c['unsafe_at'])),len(c['safe_side']),len(c['unsafe_side']),len(c['safe_tube']['steps']),len(c['unsafe_tube']['steps']),sum(len(x['steps']) for x in c['safe_side']+c['unsafe_side'])); lap('cliff')
if what in('all','screen'):
    s=U.compile_screen(spec,bad or F(spec.raw['tasks']['cliff']['range'][1])); print('screen',s['naive_tube']['box'],len(s['naive_tube']['steps'])); lap('screen')
if what in('all','env'):
    e,centre,fl=U.compile_envelope(spec,JOBS)
    print('env cells',len(e['cells']),'gain',float(F(e['gain'])),'floor',float(fl),'steps',sum(len(x['candidate']['steps'])+len(x['baseline']['steps']) for x in e['cells']),'nom',float(centre.objective()[0])); lap('env')
else: centre=U.tube(U.ClosedLoop(spec,spec.raw['tasks']['envelope']['candidate']),[(v,v) for v in spec.nominal],'safe',(20,)); fl=0
if what in('all','ceil'):
    for box in ([(v,v) for v in spec.nominal],list(spec.box)):
        r=U.compile_ceiling(spec,box); v=F(r['value']); print('ceil',float(v),'ratio',float(centre.objective()[0]/v),float(fl/v)); lap('ceil')
        print([[round(float(F(q)),3) for q in l] for l in r['levels']][::4], [[round(float(F(q)),3) for q in l] for l in r['prices']][::6])
