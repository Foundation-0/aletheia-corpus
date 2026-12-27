import importlib.util,sys
sys.dont_write_bytecode=True
spec=importlib.util.spec_from_file_location("vg",sys.argv[1]); m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
from collections import Counter
F=m.F; T=Counter()
moves = (lambda x: x + F(1, 50), lambda x: x - F(1, 50), lambda x: -x, lambda x: x * F(9, 8), lambda x: F(0))
for n,c in m.GENUINE:
    for p in m.leaves(c):
        for g in moves:
            o=m.changed(c,p,g)
            if o==c or not m.ck.faults(o): continue
            try: r=m.confirm(o)
            except Exception as e: r=type(e).__name__
            T[c[0],r]+=1
for k in sorted(T,key=str): print(k,T[k])
