import json,sys
k=int(sys.argv[1])
for f in sys.argv[2:]:
  print(f)
  for r in [json.loads(l) for l in open(f)][-k:]:
    if 'ric' in r: print('  %9.1e s2 %.4g ric %.5g rho %.4g sh %.3f A %.5g ham %.1e mom %.1e dQ %.1e N %.1e th %.2g st %d h %.1e T %.3g'%tuple(r[k] for k in 'd s2 ric rho share area ham mom dQ Nmax th_ric steps h T_eq'.split()))
    else: print(r)
