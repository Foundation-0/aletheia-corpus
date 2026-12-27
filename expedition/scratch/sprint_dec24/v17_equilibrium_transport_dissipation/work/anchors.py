import re,sys,pathlib
D=pathlib.Path(sys.argv[1]); bad=n=0
for f in ('FINDINGS.md','README.md','EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md'):
    t=(D/f).read_text(); used=set()
    for m in re.finditer(r'`([\w.]+)`(?:, | \()`([\w/]+\.lean):(\d+)`',t):
        line=(D/'lean/EqTransport'/m[2]).read_text().splitlines()[int(m[3])-1]
        ok=re.match(r'theorem '+re.escape(m[1])+r'(?=[ :({\[]|$)',line) is not None; n+=1; bad+=not ok; used.add(m.start(2))
        if not ok: print(f,m[0],line)
    for m in re.finditer(r'([\w/]+\.lean):(\d+)',t):
        if m.start() not in used:
            line=(D/'lean/EqTransport'/m[1]).read_text().splitlines()[int(m[2])-1]
            ok=line.startswith('theorem sound '); n+=1; bad+=not ok
            if not ok: print(f,'loose',m[0],line)
    ex=set(re.findall(r'^theorem (\w+)',(D/'lean/EqTransport/Examples.lean').read_text(),re.M))
    print(f,'examples not cited:',sorted(x for x in ex if x not in t))
print('anchors',n,'bad',bad)
