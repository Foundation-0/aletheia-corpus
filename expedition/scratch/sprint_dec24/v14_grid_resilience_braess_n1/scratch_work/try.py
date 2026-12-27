import importlib.util,sys
sys.dont_write_bytecode=True
spec=importlib.util.spec_from_file_location("vg",sys.argv[1]); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
for n,c in m.GENUINE:
    f=m.ck.faults(c)
    if f: print("GENUINE BAD",c[0],n,f)
pairs=set()
for n,c,t in m.TAMPERED:
    f=m.ck.faults(c)
    if len(f)==1: pairs.add((c[0],f[0]))
    if f!=t.split(): print("TAMPER DIFF",c[0],n,f,"predicted",t)
print(len(m.GENUINE),len(m.TAMPERED),len(pairs))
for n,c in m.MALFORMED:
    try: m.ck.faults(c); print("READ",n)
    except m.ck.CertificateError as e: pass
for n,c in m.MALFORMED_JSON:
    try: m.ck.from_json(c); print("READ",n)
    except m.ck.CertificateError as e: pass
