import json,re,pathlib,collections,hashlib
p=pathlib.Path(__file__).resolve().parent
raw=(p/'problems.yaml').read_text(encoding='utf-8')
records=[]
def val(s):
 s=s.strip()
 if s.startswith(('"','[')):
  try: return json.loads(s)
  except ValueError: raise ValueError('Bad value: '+s)
 if s in ('null','~',''): return None
 if s.isdigit(): return int(s)
 raise ValueError('Unsupported YAML scalar: '+s)
for block in re.split(r'(?m)^- number: ',raw)[1:]:
 lines0=block.splitlines(); lines=[]; in_fold=False
 for line in lines0:
  if line.startswith('      ') and in_fold:
   lines[-1] = lines[-1][:-1] + ('' if lines[-1].endswith('""') else ' ') + line.strip().replace('\"','\\\"') + '\"'; continue
  in_fold=line.rstrip().endswith('>-')
  if in_fold: line=line[:-2]+'""'
  if line.startswith('    ') and lines and (lines[-1].count('"') % 2 or ('[' in lines[-1] and ']' not in lines[-1])): lines[-1] += ' ' + line.strip()
  else: lines.append(line)
 d={'number':val(lines[0])}; parent=None
 for line in lines[1:]:
  if not line.strip() or line.lstrip().startswith('#'): continue
  m=re.fullmatch(r'  ([a-z_]+):(?: (.*))?',line)
  if m:
   k,v=m.groups(); d[k]=val(v) if v is not None else {}; parent=k; continue
  m=re.fullmatch(r'    ([a-z_]+):(?: (.*))?',line)
  if m and parent and isinstance(d[parent],dict):
   k,v=m.groups(); d[parent][k]=val(v or ''); continue
  raise ValueError('Unsupported YAML line: '+line)
 records.append(d)
if len(records)!=1221 or len({r['number'] for r in records})!=len(records): raise ValueError('Unexpected record count or duplicate numbers')
counts=collections.Counter(r['status']['state'] for r in records); tags=collections.Counter(t for r in records for t in r['tags']); opens=[r for r in records if re.match(r'^(open|falsifiable|verifiable)(?: |$)',r['status']['state'])]
index={'source':'https://github.com/teorth/erdosproblems','source_sha256':hashlib.sha256(raw.encode()).hexdigest(),'total_problems':len(records),'counts_by_status':dict(sorted(counts.items())),'counts_by_tag':dict(sorted(tags.items())),'problems':records,'open_falsifiable_verifiable':[ {k:r.get(k) for k in ('number','prize','status','tags','oeis','formalized')} for r in opens]}
(p/'ERDOS_OPEN_INDEX.json').write_text(json.dumps(index,ensure_ascii=False,indent=2)+'\n')
buckets=[('Lattice Geometry, Distances, Convexity & Discrete Point Sets',{'geometry','distances','convex','lattices','unit distances','distinct distances','planar','discrepancy'}),('Binomial Coefficients, p-Adic Valuations, Factorials & Powers',{'binomial coefficients','factorials','powers','divisors','number theory'}),('Covering Systems, Unit/Egyptian Fractions & Diophantine Equations',{'covering systems','unit fractions','diophantine','egyptian'}),('Sidon / B_h Sets, Additive Bases, Turán/Ramsey & Extremal Hypergraphs / LP-Delsarte',{'sidon sets','additive basis','additive combinatorics','ramsey theory','graph theory','hypergraphs','combinatorics'}),('Polynomials, Roots, Equidistribution & Harmonic/Spectral Analysis',{'polynomials','analysis','complex','irrationality','transcendence'})]
out=['# Erdős open-problem operator shortlist','', 'Snapshot: teorth/erdosproblems main `18cb92a53c57916bdff8621190fd6ef642ac58e7`. Status is upstream metadata, not independently verified. Recheck current status, full statements and prior art before any strike. Lists are tag matches, not mathematical relevance judgments; buckets overlap. For brevity each bucket displays at most 100 entries, prioritized by specific tags and prize. Full data and counts are in the JSON index.','']
cs=[]
for title,terms in buckets:
 found=[r for r in opens if terms.intersection(r['tags'])]; cs.append(len(found)); found.sort(key=lambda r:(-len((set(r['tags']) & terms)-{'number theory'}),r['prize'] in (None,'','$0'),int(r['number']) if str(r['number']).isdigit() else 99999)); out += ['## '+title+' — '+str(len(found))+' matches','']
 for r in found[:100]:
  out.append('- [#'+str(r['number'])+'](https://www.erdosproblems.com/'+str(r['number'])+') | '+', '.join(r['tags'])+' | prize: '+str(r.get('prize') or 'none')+' | OEIS: '+', '.join(r.get('oeis') or [])+' | status: '+r['status']['state']+' | formalized: '+r['formalized']['state'])
 out.append('')
out += ['## Existing Local Foundation-0 / Collaborator Overlap Check','', '- `cartography/frontier_portals.md` Portal 272: prior #881 k=2 and #1139 work, and teorth / Lean inventories. Portal 322: #142 atlas. Check exact statements and status before reuse.', '- `cartography/CONVERGENCE_WEAVES.md`: Erdős–Straus computational work; #935, #367 and #373 references. These are leads, not independent verification of solutions.', '- GitHub organization issue search results: `scratch/erdos_portal/github_overlap.tsv`. Search coverage is limited to indexed issues and PRs, not all source files; absence is not evidence of no overlap.', '']
(p/'ERDOS_LATTICE_AND_OPERATOR_SHORTLIST.md').write_text('\n'.join(out),encoding='utf-8')
(p/'counts.json').write_text(json.dumps({'total':len(records),'open':len(opens),'buckets':cs},indent=2)+'\n')
