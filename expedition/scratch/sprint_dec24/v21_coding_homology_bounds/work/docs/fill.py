import re,sys,pathlib
B=pathlib.Path(__file__).resolve().parents[2]/"deliverable"; L=B/"lean"/"CodingHomology"
loc={}
for f in sorted(L.rglob("*.lean")):
    if "Suite/" in f.as_posix(): continue
    for i,x in enumerate(f.read_text().splitlines(),1):
        m=re.match(r"\s*(?:@\[[^\]]*\] )?theorem ([\w.]+)",x)
        if m: loc.setdefault(m[1],[]).append((f.relative_to(L).as_posix(),i))
for n in("README","FINDINGS","REPORT"):
    t=(pathlib.Path(__file__).parent/f"{n}.in").read_text()
    def go(m):
        k=m[1]
        if k not in loc or len(loc[k])!=1: raise SystemExit(f"{n}: {k} {loc.get(k)}")
        f,i=loc[k][0]; return f"`{k}` (`{f}:{i}`)"
    t=re.sub(r"\{([A-Za-z]\w*)\}",go,t)
    (B/f"{n}.md").write_text(t)
