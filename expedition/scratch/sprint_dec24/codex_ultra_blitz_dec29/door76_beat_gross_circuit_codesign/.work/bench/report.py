import csv
from pathlib import Path
from decimal import Decimal as D
rows=list(csv.DictReader(Path('results/bench/memory.csv').read_text().splitlines()))
codes=list(dict.fromkeys(r['code'] for r in rows))
labels={'144-12-12':'Gross control','144-12-12-r':'Gross rescheduled','180-12-12':'[[180,12,12]] A','180-12-12-b':'[[180,12,12]] B'}
def name(c):
 return labels.get(c,'[['+c.replace('-',',')+']]')
def metric(r,key):
 return str(D(r[key]))
def rate(r,key):
 a,b,c=[D(r[key+t])*1000000 for t in ('','_lo','_hi')]
 def f(v):
  if v==0:
   return '0'
  return f'{v:.4g}' if v<1000 else f'{v:,.0f}'.replace(',',' ')
 return f'{f(a)} [{f(b)}, {f(c)}]'
def ratio(r,key):
 gross=next(g for g in rows if g['code']=='144-12-12' and g['cycles']==('12' if int(r['cycles'])>3 else r['cycles']) and g['p']==r['p'])
 val=D(r[key])
 if val==0:
  return 'n/a'
 return f'{D(gross[key])/val:.3f}'
print('The four count columns give joint X-or-Z block failures out of 131,072. The last two columns are point estimates **per million blocks** and **per million equivalent logicals** at p = 0.005 with 95% limits. The linked CSV retains full precision and all four probability points.\n')
print('| Circuit | Cycles | .001 | .002 | .003 | .005 | Block per million | Equivalent per million |')
print('|---|---:|---:|---:|---:|---:|---:|---:|')
for t in [1,3,0]:
 for c in codes:
  group=[r for r in rows if r['code']==c and int(r['cycles'])==(t or int(r['d']))]
  if len(group)<4:
   continue
  r=group[-1]
  print('|',' | '.join([name(c),r['cycles'],*[v['fail'] for v in group],rate(r,'block'),rate(r,'equiv')]),'|')
print('')
for r in rows:
 if r['p']=='0.005':
  print(r['code'], r['cycles'],ratio(r,'block'),ratio(r,'equiv'))
