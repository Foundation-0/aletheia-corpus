import json
from pathlib import Path
d=Path('deliverable')
j=json.loads((d/'sources.json').read_text())
a=j['families'];b=[x for x in a if x['source_bound']]
t=[x for x in a if not x['source_bound']]
def count(a,key):return sum(r[key]for r in a)
local=sum(bool(x['earlier_local']) for x in b)
def update(name,regex,repl):
 import re
 p=d/name;p.write_text(re.sub(regex,repl,p.read_text()))
update('README.md',r'for \d+ entries',f'for {len(b)} entries')
update('WHY_PEEL.md',r'The other \d+ recipes',f'The other {len(a)-4} recipes')
def source(key,label):
 return '['+label+']('+j['sources'][key]['url']+')'
def link(x):
 return f"[{x['scope']}](data/n{x['n']}k{x['k']}.txt)"
def tab(a):return ' | '.join(str(x) if x!=None else '' for x in a)
s=f'''# Scope bounds on 27 December 2026

{len(b)} explicit families improve the smallest public scopes located for their parameters. Their {count(b,'n')} rulers contribute {count(b,'distances'):,} distances across separate families. The largest reduction is three units, for eight and twelve rows with eight gaps.

## Strict improvements

Each row is one comparison. The local column records a separate unpublished study of twelve cells. {len(b)-local} entries here lie outside that study. The other {local} improve its values by one each. The saving uses the smaller available comparison. Each linked scope opens the complete family.

| Rows n | Gaps k | Public | Local | New | Saved | Historical lower | Gap to lower | Source | Code length |
|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
'''
for x in b:
 n,k,m=[x[key] for key in ('n','k','scope')]
 c=next(z for z in j['cells'] if z['n']==n and z['k']==k)
 key='V' if 'V' in c['upper'] else 'J' if k<=7 else 'S'+str(c['S_table'])
 s+='| '+tab([n,k,x['source_bound'],x['earlier_local'],link(x),(x['earlier_local']or x['source_bound'])-m,c['archived_lower'],m-c['archived_lower'],key,2*m+1])+' |\n'
s+=fr'''
The code column gives the length of a strict optical orthogonal code of weight \(k+1\) with \(n\) words. These lengths follow from the same rulers. They add no separate records to the count. The gap uses a historical lower bound, which a later lower bound could narrow.

## What the tables cover

* J is {source('J','Shehadeh, Kingsford and Kschischang, Table 1')}. The first number in each cell gives the improved value. The parenthesised number is older. {source('P','Table I of their preprint')} agrees. The table ends at 15 rulers and seven gaps.

* S6, S7 and S8 refer to Tables 6, 7 and 8 of {source('S',"Shearer's 2008 report")}. Compare the {source('U','archived upper tables')}. For twelve nine-mark rulers the bound fell from 593 to 589. The new scope is 586.

* V is the {source('V','live list of verified results')}. For 12 rulers and seven gaps the journal gives 430, {source('D','the December note, Table 1')} gives 429 and the live list gives 422. The [posted update](https://github.com/beatarxiv/beatarxiv/pull/194) also reports 422. The new family has scope 421.

* The historical lower column comes from {source('L',"Shearer's lower tables")}. The {source('O','list of known optima')} gives 121 for two ten-mark rulers. This closed case supplies no target for a strict improvement.

Other checks included {source('K','Koubi and Shalaby, Figure 1')}, {source('C','Chee and Colbourn, Table I')} and {source('T',"Orden's review of table coverage")}. The latter concerns five marks per ruler.

The [dated data](sources.json) record the comparisons for all {len(j['cells'])} requested parameter pairs, including those without a new result.

The archive preserves Shearer's 2004 tables. The active site redirected to a directory. Searches under Koukouvinos, Kravitz and Ling did not locate separate live tables of these scopes. The comparison covers the values located in this review. Publication priority, acceptance by table maintainers and optimality remain open.

## Additional bounds beyond the tables

These 20 families have more than 15 rulers. No numerical comparison was located in the reviewed tables, so they contribute no record claims. Each entry links to an independent construction.

| Rows n | Five gaps | Six gaps | Seven gaps |
|---:|---:|---:|---:|
'''
for n in range(16,26):s+='| '+tab([n]+[next((link(x) for x in t if (x['n'],x['k'])==(n,k)),None)for k in range(5,8)])+' |\n'
s+='''
## Other requested cells

The following rows show the smallest public bounds located for the remaining cells. The search gave no certified reduction against both public and earlier local results for them. An empty search result does not exclude a better family.

| Gaps k | Rows n in order | Public scopes in that order |
|---:|---|---|
'''
for k in range(5,10):
 u=[z for z in j['cells'] if z['k']==k and z['n']<=15 and not any((x['n'],x['k'])==(z['n'],k) for x in b)]
 s+=f"| {k} | "+', '.join(str(x['n'])for x in u)+' | '+', '.join(str(x['best_located'])for x in u)+' |\n'
(d/'FINDINGS.md').write_text(s)
