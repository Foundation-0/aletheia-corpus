import json,glob,statistics
for p in sorted(glob.glob('deliverable/results/equilibrium-??.json')):
 d=json.load(open(p))
 for k,x in d['batches'].items():
  a,b,c=[[r for r in x["runs"] if r['name']==n] for n in ('shallow','fixed','adaptive')]
  def mid(z,k):return statistics.median(r[k] for r in z)
  print(p[-7:-5],k,mid(b,'tps'),mid(c,'tps'),*[mid(c,i)/mid(b,i) for i in ('tps','energy_tok_per_j')],sum(i!=j for i,j in zip(b[0]['pred'],c[0]['pred'])),c[0]['depth'][:8])
