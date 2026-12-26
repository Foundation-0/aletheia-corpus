import json,collections,sys
c=json.load(open("certificate.json"))
print(c["checks"],c["small"])
for key,r in c['summary'].items():
 print(key,*(r[k] for k in ('makespan','ttft99','tbt99','blocks','stalled','hol','overflows','starved','makespan_vs_colocated','ttft99_vs_colocated','tbt99_vs_colocated','joint_vs_colocated','makespan_vs_optimal')))
s=collections.Counter()
for r in c["batches"]:
 t=r['stress']; s.update(t['overflows']); s['caps']+=len(t['capacities']); s['slack']+=t['same_time']<t['no_wait']
 a=r['arms']
 print(r['seed'],r['size'],r['B'],r['gamma'],r['cap'],a['colocated']['makespan'],a['naive']['makespan'],a['optimal']['makespan'],a['optimal']['theta'],a['optimal']['joint_B_inf'],r['continuous']['theta'],len(r['continuous']['support']),t['same_time'],t['no_wait'])
print(s)
for x,y in [('outer','shortest'),('augmented','shortest'),('optimal','naive'),('optimal','guarded_half'),('optimal','fifo')]:
 for col in ['makespan','ttft99','tbt99']:
  from fractions import Fraction as F
  print(x,y,col,collections.Counter((a>b)-(a<b) for a,b in [(F(r["arms"][x][col]),F(r["arms"][y][col])) for r in c["batches"]]))
