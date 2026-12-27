import sys, importlib.util, json
sp=importlib.util.spec_from_file_location("t",sys.argv[1]); t=importlib.util.module_from_spec(sp); sp.loader.exec_module(t)
g=t.genuine()
for k,c in g.items():
    v=t.CK.verdict(json.dumps(c))
    if v!=("accepted",[]): print("GENUINE",k,v)
b=t.tampered(g)
alone=set(); seen={}
for it in b:
    v=t.CK.verdict(json.dumps(it["certificate"]))
    if v!=("rejected",it["expected"]): print("TAMPER",it["name"],v,it["expected"])
    seen.setdefault(it["certificate"]["kind"],set()).update(it["expected"])
    if len(it["expected"])==1: alone.add((it["certificate"]["kind"],it["expected"][0]))
m=t.malformed(g)
for it in m:
    v=t.CK.verdict(it["text"])
    if v!=("refused",it["expected"]): print("MALF",it["name"],v,it["expected"])
tags,enum=t.lean_tags()
for k in t.CK.KINDS:
    c=next(x for x in g.values() if x["kind"]==k)
    mine=[a for _,a in t.CK.tests(c)]
    if mine!=tags[k]: print("ORDER",k,mine,tags[k])
    if set(mine)!=seen[k]: print("COVER",k,set(mine)^seen[k])
    for a in mine:
        if (k,a) not in alone: print("never alone",k,a)
allt={a for v in tags.values() for a in v}
print("enum",len(enum),"used",len(allt),enum^allt)
print(len(g),len(b),len(m),sum(map(len,tags.values())),len(alone))
mu=t.mutants(g); print(len(mu),sum(not f for _,f in mu),len({a for _,f in mu for a in f}))
