import sys,time,json,os
sys.path.insert(0,'.'); import yosys_verify_asynccore as v
from concurrent.futures import ThreadPoolExecutor
src=v.read_rtl(); nl=v.synth('di_mac8',src); json.dump(nl,open('../work/mac.json','w'))
core=v.core_of(nl); text,goals,_=v.phase_checkers(core)
mods={t.split('(')[0].split()[1]:t for t in text}
def go(a):
    name,mod,out,extra=a; t0=time.time()
    try: r=v.sat_run(mods[mod],[('k',mod,out,extra+' -timeout 40')])
    except RuntimeError as e: r='timeout' if 'imeout' in str(e) or 'nterrupt' in str(e) else str(e)[-300:]
    return name,'%.1f'%(time.time()-t0),r
L=[('set full','set_phase','indic',''),('rst full','reset_phase','indic','')]
for a in (1,27,255): L+= [('set a=%d'%a,'set_phase','indic','-set A %d'%a),('rst a=%d'%a,'reset_phase','indic','-set A %d'%a)]
L+=[('rst b=182','reset_phase','indic','-set B 182'),('set b=182','set_phase','indic','-set B 182')]
with ThreadPoolExecutor(10) as p:
    for r in p.map(go,L): print(r,flush=True)
