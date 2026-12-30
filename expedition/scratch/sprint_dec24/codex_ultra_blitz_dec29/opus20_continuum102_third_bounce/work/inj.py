import json,subprocess,sys,os
c,n=sys.argv[1],sys.argv[2]
def run(e,at='.3',b='work/f_d'):
    o=subprocess.run([b,f'work/i_{c}_{n}.txt',n,'.9','.001','.02',str(e),at,'.9'],env=dict(RSD='.001',RS=f'work/ck_{c}_{n}'),capture_output=True,text=True).stdout
    return {r['d']:r for r in map(json.loads,o.splitlines()) if 'ric' in r}
z=run(0)
for e in [0,1e-7,1e-6,1e-5,1e-4,1e-3,1e-2,.05]:
    r=run(e); h,g=r[.5],r[.6]
    print('%.0e'%e,'2.5: ham %.3g mom %.3g cslice %.3g cpoint %.3g own %.6f | 2.4-2.6 max c %.3g'%(h['ham'],h['mom'],h['cslice'],h['cpoint'],h['own'],max(r[d]['top_cpoint'] for d in (.45,.5,.55,.6))),
     '| T1 %.6f T2 %.5f T3 %.5f T5 %.4g T7 %.2g'%(max(r[d]['top_s2'] for d in (.45,.5,.55,.6))/30, h['k1'],g['g1'],max(q['top_ric'] for q in r.values()),g['t7_worst']))
