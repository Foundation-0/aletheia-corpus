import json,sys
for f in sys.argv[1:]:
 d=json.load(open(f))
 print(f,d["status"], d.get('gate_a'), d.get('telemetry'),d.get('peak_allocated_mib'),d.get('peak_reserved_mib'))
 for c,p in d['primary'].items():
  print(c)
  for a,s in p["scores"].items():
   q=p['control_minus_full'].get(a,{})
   print(a,*(round(s[k]['mean'],7) for k in ['macro_bpb','fiber_bpb','bpb']),round(s['bpb']['sd'],7),q.get('mean'),q.get('p'),q.get('passed'))
