import json,sys
R=[json.loads(l) for f in sys.argv[1:] for l in open(f) if l.startswith('{')]
for r in sorted(R,key=lambda r:(r['a'],r['Q'],r['Ec'],r['m'])): print("a=%g Q=%g Ec=%.4g X=%.4g m=%d k=%g A=%.8f ratio=%.5f kappa=%.6f phi=%.2f ham=%.0e n=%d %.0fs"%tuple(r[k] for k in "a Q Ec X m k A ratio kappa phi ham n sec".split()))
