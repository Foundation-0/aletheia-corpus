from pathlib import Path
import json, zipfile,csv,re,collections
base=Path('deliverable')
refs={(2,18,4):(6543,'Tseng and Yu'),(2,19,4):(13081,'Tseng and Yu')}
for src in ['vg0','vg1']:
 for row in Path('raw/'+src).read_text().splitlines():
  h=re.match(r'\| A([345])\((\d+),(\d+)\)',row)
  if h:
   fields=[s.strip() for s in row.split('|')]
   refs[tuple(map(int,h.groups()))]=(int(fields[4 if src=='vg0' else 3].replace(',','')),'Vander Galien')
with zipfile.ZipFile('raw/karmazip') as z:
 for name in z.namelist():
  if not name.endswith('bounds.tsv'):continue
  for row in csv.DictReader(z.read(name).decode().splitlines(), delimiter='\t'):
   refs[tuple(int(row[i]) for i in ('q','n','d'))]=(int(row['best_ub']),'KΛRMA')
raw=json.loads((base/'evidence/baselines.json').read_text())
cells={(x['q'],x['n'],x['d'],x['w']):x for x in raw}
results=[]; tally=collections.Counter()
for line in (base/'certificates.txt').read_text().splitlines():
 fields=line.split()
 q,n,d,w,old,b=map(int,fields[:6]); row=cells[q,n,d,w]
 result=dict(row,proved=b,route=fields[6],theorem='Bounds.'+(f'A_{n}_{d}_{w}' if w else f'Q{q}_{n}_{d}'))
 if not w:
  prior,source=refs[q,n,d]
  if prior>b:raise ValueError((q,n,d,prior,b))
  tally[(source,prior==b)]+=1
  result.update(earlier_upper=prior,earlier_source=source)
 results.append(result)
print(tally)
(base/'evidence/results.json').write_text(json.dumps(results,ensure_ascii=False,indent=2)+'\n')
with (base/'RESULTS.md').open('w') as f:
 print('''# Upper bounds by cell

Each line records one upper bound. The lower column reports the construction size listed on 27 December 2026. The table column gives the upper endpoint that day. In the proof column, D uses one projection size, N links two successive sizes and S shortens a code by one coordinate. The [formal statements](lean/Records.lean) use the namespace `Bounds`.

## Binary constant weight

All entries refer to [Brouwer’s binary constant weight table](https://aeb.win.tue.nl/codes/Andw.html). The arguments require no linearity. The unqualified priority of these bounds remains open.

| n | d | w | Lower | Table | Proved | Decrease | Proof | Theorem |
|---:|---:|---:|---:|---:|---:|---:|:---:|:---|''',file=f)
 for z in results:
  q,n,d,w,a,b=[z[x] for x in ['q','n','d','w','upper','proved']]
  if w:print(f"| {n} | {d} | {w} | {z['lower']:,} | {a:,} | {b:,} | {a-b:,} | {z['route']} | `{z['theorem'][7:]}` |",file=f)
 print('''
## Unrestricted codes

The four comparisons use the [binary](https://aeb.win.tue.nl/codes/binary-1.html), [ternary](https://aeb.win.tue.nl/codes/ternary-1.html), [quaternary](https://aeb.win.tue.nl/codes/quaternary-1.html) and [quinary](https://aeb.win.tue.nl/codes/5ary-1.html) tables. The earlier column gives a result found in the literature check. A smaller upper bound is stronger.

| q | n | d | Lower | Table | Proved | Earlier | Source | Proof | Theorem |
|---:|---:|---:|---:|---:|---:|---:|:---|:---:|:---|''',file=f)
 for z in results:
  q,n,d,w,a,b=[z[x] for x in ['q','n','d','w','upper','proved']]
  if not w:print(f"| {q} | {n} | {d} | {z['lower']:,} | {a:,} | {b:,} | {z['earlier_upper']:,} | {z['earlier_source']} | {z['route']} | `{z['theorem'][7:]}` |",file=f)
 print('''
## Literature checks

[Tseng and Yu, Table I](https://arxiv.org/abs/2612.18146v2) gives both binary comparisons. [Vander Galien’s collection](https://doi.org/10.5281/zenodo.25506338) includes the version 1.0 and 1.1 tables. The other comparisons come from the results file in the [KΛRMA release](https://doi.org/10.5281/zenodo.25627414). These figures serve as prior references. The proofs do not depend on their certificates.

[Hashimoto](https://doi.org/10.5281/zenodo.24912280) reports intermediate bounds including 1,556 at (3,12,5) and 2,311 at (4,9,4), in the order (q,n,d). The [three word method](https://ir.cwi.nl/pub/13374/13374D.pdf) of Gijswijt, Schrijver and Tanaka and the [quadruple method](https://arxiv.org/abs/1602.02531) of Litjens, Polak and Schrijver explain several earlier nonbinary entries.

For constant weight, [Kang, Kim and Toan](https://arxiv.org/abs/1108.5104) give 66,078 and 104,230 at lengths 27 and 28 for distance six and weight eleven. [Polak](https://arxiv.org/abs/1703.05171) gives 2,328 at (21,6,9), 573 at (32,12,11) and 492 at (30,12,12). [Chang](https://arxiv.org/abs/2611.00173) treats (19,6,8), outside this list.

The source notes distinguish Smith, Hughes and Perkins from Montemanni and Smith. Their longer tables and the construction updates by Östergård concern different ranges or lower endpoints. The [propagation rules of Chee, Xing and Yeo](https://arxiv.org/abs/1008.1610) concern constructions. Results on ternary constant composition by Chee, Ge and Ling address a different constraint.

The [source register](evidence/sources.json) gives response times and digests. The [cell register](evidence/results.json) joins each result to its baseline, table address and theorem. No search of the literature guarantees priority.''',file=f)
