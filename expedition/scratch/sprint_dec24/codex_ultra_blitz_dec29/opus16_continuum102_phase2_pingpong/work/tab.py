import json,glob,math
cases=[(.9,.1,30),(.9,.1,100),(.5,.5,30),(.5,.5,100),(.5,.5,300),(.2,.9,30),(.2,.9,100),(0,.6,30),(0,.6,100)]
for c in cases:
    r={}
    for n in (256,384):
        try: r[n]=json.load(open('prod_%g_%g_%g_%d.json'%(*c,n)))
        except Exception: pass
    if not r: continue
    m=r.get(384,r.get(256)); print(c,list(r),'reached',{n:'%.1e'%x['reached'] for n,x in r.items()})
    prev=None
    for e in m['late']:
        o=[x for x in r.get(256,{'late':[]})['late'] if x['k']==e['k']]; dif=max(abs(o[0][q]/e[q]-1) for q in ('sigma2','ric','area','twist') if e[q]) if o and 384 in r else None
        s=''
        if prev: dk=e['k']-prev['k']; s='tw slope %.2f area slope %.2f len %.2f'%(math.log10(e['twist']/prev['twist'])/dk,math.log10(e['area']/prev['area'])/dk,math.log10(e['length']/prev['length'])/dk)
        print('  k%.1f peak %.1e dif %s s2 %.4g ric %.4g light %.3g tw %.3g A %.4g ric*A %.3g J %.3g/%.1e Q %.6f'%(e['k'],e['peak'],'%.1e'%dif if dif is not None else '-',e['sigma2'],e['ric'],e['light'],e['twist'],e['area'],e['ric']*e['area'],e['J'],e['J_terms'],e['Q']),s); prev=e
