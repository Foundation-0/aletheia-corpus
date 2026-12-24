import sys, time, importlib.util
spec=importlib.util.spec_from_file_location('v','verify_strong_bsd_cr.py'); v=importlib.util.module_from_spec(spec); spec.loader.exec_module(v)
T=[time.time()]
def tick(n):
    t=time.time(); sys.stderr.write("%-12s %.1fs\n"%(n,t-T[0])); T[0]=t
F=v.FP(256); tick('init')
v.sec_audit(); v.sec_constants(F); tick('const'); v.sec_algebra(); tick('alg'); v.sec_function_field(); tick('ff')
c=v.sec_rank_curves(F); tick('rank'); iso=v.sec_isogeny(F); tick('iso'); c["11a[1]"]=iso["11a"][1]
v.sec_explicit(F,c); tick('explicit'); v.sec_tunnell(); tick('tunnell'); v.sec_stability(F,c); tick('stab')
print("SUMMARY checks=%d pass=%d"%tuple(v.CHECKS))
