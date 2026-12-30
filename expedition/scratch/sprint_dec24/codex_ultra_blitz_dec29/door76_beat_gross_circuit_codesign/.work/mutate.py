from verify_codesign_exact import *
for s,D in CASES.items():
    if not (BASE/'memory'/(s+'.json')).exists():continue
    c=data('codes',s);T=data('schedules',s)['ticks']
    w=structure(c);schedule(c,T,D)
    if s=='144-12-12':published(c,T)
    rot=data('planar',s)
    theta=embedding(c,rot)
    events,labels,opts,dem=detector(c,T)
    match(dem,data('dem',s))
    dist=data('distances',s);mem=data('memory',s)
    print(s,theta,mutations(c,T,rot,events,dem,dist,mem),flush=True)
