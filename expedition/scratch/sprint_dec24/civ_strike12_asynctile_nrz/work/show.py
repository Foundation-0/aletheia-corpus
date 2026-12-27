import json
from fractions import Fraction as F
r=json.load(open('ENERGY.json')); print(r['load_and_sinks'])
for n,m in r['models'].items():
    P=m['period']
    for t,c in m['coeff'].items(): print(n,t,'live',[round(x/P,1) for x in c[0]],'zero',[round(x/P,2) for x in c[3]])
    for k,v in m['sweep'].items(): print(k,{a:round(float(F(b)),3) for a,b in v['ratio'].items()})
for n,w in r['workloads'].items():
  print(n,w['zero_tiles'])
  for q in ('no local tree/0','no local tree/25','equal leaf tree/25'): print('   ',q,{a:round(float(F(b)),3) for a,b in w['ratio'][q].items()})
