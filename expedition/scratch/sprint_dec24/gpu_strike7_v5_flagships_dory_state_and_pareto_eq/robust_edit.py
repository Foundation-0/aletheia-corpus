from pathlib import Path
p=Path("deliverable/src/quality.py")
x=p.read_text().replace('    return get("validation",0','    if source.cache.name=="robust":\n        return get("validation",4096,4096),get("validation",8192,1024),get("test",65536,2048)\n    return get("validation",0')
x=x.replace('    source=Source(mode)','''    source=Source("hybrid" if mode=="robust" else mode)
    if mode=="robust":
        source.cache=source.cache.with_name(mode)
        source.cache.mkdir(exist_ok=True)''')
x=x.replace('    logits(s,source,m,fit)','    for batch in fit.split(4): logits(s,source,m,batch)')
x=x.replace('    del accum','''    if mode=="robust":
        report["low_fraction"]={}
        for p,r in rms.items():
            floor=r.mean()*.1
            report["low_fraction"][p]=(r<floor).float().mean().item()
            r.clamp_min_(floor)
    del accum''')
p.write_text(x)
p=Path('deliverable/src/decode.py')
x=p.read_text().replace('    m,_=src.load(arm,True)','''    if arm=="native":
        m=src.rt.load_packed(src.root,"cuda")
    else:
        m,_=src.load(arm,True)''')
x=x.replace('        arms+=["allnf","alleq0","allv5"]','''        extra=read(Path("quality-robust.json"))
        arms+=["allnf","alleq0","allv5","robust","expanded","native"]
        original=src.cache''')
x=x.replace('            row=bench(s,src,key,prompt)','''            if src.hybrid:
                src.cache=original
                if arm in ("robust","expanded"):
                    src.cache=original.with_name("robust")
                    key=extra["sweep"]["v5" if arm=="robust" else "allv5"]["selected"]
            row=bench(s,src,key,prompt)''')
p.write_text(x)
