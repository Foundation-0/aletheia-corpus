import sys, json, importlib.util
spec=importlib.util.spec_from_file_location("t",sys.argv[1]); t=importlib.util.module_from_spec(spec); spec.loader.exec_module(t)
g=t.genuine()
for n,c in g.items():
    v=t.CK.verdict(json.dumps(c))
    if v!=("accepted",[]): print("GENUINE",n,v)
b=t.tampered(g)
for i in b:
    v=t.CK.verdict(json.dumps(i["certificate"]))
    if v!=("rejected",i["expected"]): print("TAMPERED",i["name"],v,i["expected"])
m=t.malformed(g)
for i in m:
    v=t.CK.verdict(i["text"])
    if v!=("refused",i["expected"]): print("MALFORMED",i["name"],v,i["expected"])
order,listed=t.lean_tags()
print(set(order)^set(t.CK.KINDS))
seen={}
for i in b: seen.setdefault(i["certificate"]["kind"],set()).update(i["expected"])
for k in t.CK.KINDS:
    mine=[x for _,x in t.CK.tests(next(c for c in g.values() if c["kind"]==k))]
    if mine!=order[k]: print("ORDER",k,mine,order[k])
    if set(mine)!=seen.get(k): print("UNSEEN",k,set(mine)^seen.get(k,set()))
print(len(g),len(b),len(m),len(listed),set().union(*seen.values())^listed)
