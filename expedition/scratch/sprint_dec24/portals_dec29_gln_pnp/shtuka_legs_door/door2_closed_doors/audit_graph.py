#!/usr/bin/env python3
"""Read-only analysis of Lean's declaration graph, without guessing unqualified names."""
import json, re, collections
from pathlib import Path
D=Path(__file__).resolve().parent
def require(test,msg):
    if not test: raise ValueError(msg)
def put(path,obj):
    (D/path).write_text(json.dumps(obj,ensure_ascii=False,indent=1)+'\n',encoding='utf8')
def ndjson(name):
    return list(map(json.loads,(D/'evidence'/name).read_bytes().splitlines()))
G=ndjson('lean_graph.ndjson')
graph={t['name']:t for t in G}
require(len(graph)==len(G),'non-unique declaration names')
defs_raw=ndjson("definitions.ndjson")
require(len(defs_raw)==len({d["name"] for d in defs_raw}) and {d["name"] for d in defs_raw}=={n for n,v in graph.items() if v["kind"]=="definition"},"missing definition")
source=(D/'../../raw/mit_gln_challenge.lean').read_text(encoding='utf8').splitlines()
rows=json.loads((D/'targets_516_catalog.json').read_bytes())
cmpnames=json.loads((D/'../../raw/mit_gln_comparator.json').read_bytes())['theorem_names']
sites={r['name'] for r in rows}
require({n for n,v in graph.items() if "sorryAx" in v["all"]}==sites,"Lean sorryAx list differs from catalogue")
outer_list=ndjson('premises.ndjson')
outer={d['name']:d['outer'] for d in outer_list}
require(len(outer_list)==len(outer)==516 and outer.keys()==sites,"binder coverage")
def pos(n):
    return (graph[n]['range'] or [99999])[0],n
def span(n):
    r=graph[n]['range']
    return f'L{r[0]}–{r[1]}' if r else 'generated'
def verb(n):
    r=graph[n]['range']
    return '\n'.join(source[r[0]-1:r[1]]) if r else ''
def walk(name,proofs=False):
    # Type at the root. Reach data through value and type. Track constructor fields.
    seen={name}; todo=[name]; boundary=set()
    while todo:
        n=todo.pop()
        d=graph[n]
        use='type' if n==name or (not proofs and d['kind']=='theorem') else 'all'
        for t in d[use]:
            if t not in graph: boundary.add(t)
            elif t not in seen: seen.add(t);todo.append(t)
    return seen,boundary
def excerpt(name):
    return f'**{span(name)}**  `{name}`\n\n```lean\n{verb(name)}\n```\n'
def flags(s,options):
    return [k for k in options if k in s]
results={}; audit=[]; reached=set()
book=['# Results in comparator order','Root declarations and their immediate local type references. The ranges are inclusive. Repeated types from type_of% appear as their elaborated dependencies. Follow any name through DEFINITIONS.md or the typed graph. The proof holes belong to the challenge.']
summary=[]
for row in rows:
    n=row['name']; sig=row['elaborated_type']
    reachable,b=walk(n)
    # These are flags for review and do not decide the mathematical semantic traps.
    deps=sorted((reachable & sites)-{n},key=pos)
    audit.append(dict(outer_type=outer[n],name=n,source=span(n),layer=row['layer'],
        A={'forall_count':sig.count('∀'),'implication_or_arrow_count':sig.count('→'),
           'markers':flags(sig,['Nonempty','Nontrivial','IsEmpty','False','Fact ','[','≠','<','→'])},
        B={'supporting_challenge_sites':deps,'local_axioms':sorted(t for t in reachable if graph[t]['kind']=='axiom'),
           'sorryAx_in_type_closure_ignoring_theorem_bodies':'sorryAx' in b},
        C={'markers':flags(sig,['∃','∀ᶠ','∃ᶠ','Finset','cofinite','Finite','False','True',' = 0','⊥','∅','↔'])},
        D={'local_nodes_including_root':len(reachable),'external_names':len(b),
           'direct_custom_type_references':row['direct_local_type_dependencies']}))
    if row['layer']!='Results': continue
    full,other=walk(n,True)
    reached.update(reachable)
    direct=sorted(set(graph[n]['type'])&graph.keys(),key=pos)
    results[n]={'range':graph[n]['range'],'direct':direct,
        'unfolded_local_including_root':sorted(reachable,key=pos),
        'imported_or_builtin_boundary':sorted(b),
        'proof_only_extra_local':sorted(full-reachable,key=pos),
        'proof_only_extra_imported_or_builtin':sorted(other-b)}
    summary.append([n[8:],len(direct),len(reachable),len(b),len(deps)])
    book+=['## '+n,excerpt(n)]
    for x in direct:
        if graph[x]['range']: book.append(excerpt(x))
        else: book.append('Generated declaration `'+x+'` in the graph.')
require(len(results)==29 and len(audit)==516,'wrong size')
require(not [n for n in graph if graph[n]['kind']=='axiom'],'local axiom')
route={}
for name,detail in results.items():
    for field,group in [('unfolded_local_including_root','specification'),('proof_only_extra_local','internal_proof')]:
        for node in detail[field]:
            route.setdefault(node,{'specification':[],'internal_proof':[]})[group].append(name)
routes={n:route.get(n,{'specification':[],'internal_proof':[]}) for n in cmpnames}
for r in audit:
    r['reached_from_results']=routes[r['name']]
put('results_reachability.json',routes)
for keys in [sites,cmpnames]:
    print('Paths from Results',len(keys),sum(bool(routes[n]['specification']) for n in keys),sum(any(routes[n].values()) for n in keys))
for key in ['isProp','instance','sameAsConclusion','False']:
    print('Sites with binder',key,sum(any(b.get(key,b['head']==key) for b in x['binders']) for x in outer.values()))
print('True False targets',sum(x['head'] in ['True','False'] for x in outer.values()))
put('result_closures.json',results);put('audit_516.json',audit)
(D/'CLAUSES.md').write_text('\n\n'.join(book)+'\n',encoding='utf8')
defs=['# Shared definition index','Each source range is printed once in source order. Look up generated nodes without ranges by exact name in evidence/lean_graph.ndjson. The graph gives all outgoing type and definition references, including instance arguments and imported leaves.']
seen_ranges=set()
for x in sorted(reached,key=pos):
    r=graph[x]['range']
    if r and tuple(r[:2]) not in seen_ranges:
        defs.append(excerpt(x));seen_ranges.add(tuple(r[:2]))
(D/'DEFINITIONS.md').write_text('\n\n'.join(defs)+'\n',encoding='utf8')
md=['| Results target | Direct local | Local closure | External boundary | Other explicit sites |','|---|---:|---:|---:|---:|']
md += ['| '+' | '.join(map(str,t))+' |' for t in summary]
(D/'coverage.md').write_text('\n'.join(md)+'\n',encoding='utf8')
queries={'ABC':r'AbcConjecture|AbcQEff|AbcQTower|AbcPoly|\bNatAt\b','ZP':r'Zilber|Pink\b|Atypical|OptimalSubvariet',
'BSD':r'\bBSD\b|Birch|Swinnerton|TateShafarevich|analyticRank|MordellWeil|bsdQuotient',
'Tate':r'TateConjecture|TateClass|TateMultiplicity|\.tate\b|TateModule|CitedProperties',
'Hodge':r'HodgeConjecture|HodgeClass|HodgeDecomposition','Sato–Tate':r'SatoTate|Equidistributed',
'Artin':r'Artin','Langlands–Tunnell':r'Tunnell|Tunn[e]?l|Tetrahedral|Octahedral',
'Gross–Zagier':r'GrossZagier|Zagier|Heegner|NeronTate|BeilinsonBloch',
'Deligne':r'Deligne','Ramanujan–Selberg':r'Ramanujan|Selberg','Dirichlet':r'Dirichlet',
'PNT':r'PrimeNumber|PrimeSum|primesUpTo|Chebotarev|vonMangoldt|primeCounting',
'Pair correlation':r'PairCorr|Correlation|Montgomery|GUE\b|zeroSpacing|sineKernel',
'Katz–Sarnak':r'KatzSarnak|Sarnak|lowLying|oneLevelDensity',
'Stark':r'Stark|Brumer|Hilbert12','LI':r'LinearIndependenceOfZeros|ZeroIndependence|GrandSimplicity'}
hits={}
for label,reg in queries.items():
    test=re.compile(reg,re.I)
    hits[label]={'regex':reg,'source_lines':[i for i,s in enumerate(source,1) if test.search(s)],
        'comparator_names':[t for t in cmpnames if test.search(t)],
        'results_closure':{k:sorted(t for t in v['unfolded_local_including_root']+v['imported_or_builtin_boundary'] if test.search(t)) for k,v in results.items()}}
    print(label,len(hits[label]['source_lines']),sum(bool(a) for a in hits[label]['results_closure'].values()))
put('topic_scan.json',hits)
print('Module constants',len(graph),'in Results',len(reached),'distinct ranges',len(seen_ranges))
print("Definition coverage",len(defs_raw),collections.Counter(graph[n]["kind"] for n in sorted(reached)), "missing ranges",collections.Counter(graph[n]["kind"] for n in sorted(reached) if not graph[n]["range"]))
print('Direct holes',sum('sorryAx' in graph[t]['all'] for t in graph),'type alerts',sum(t['B']['sorryAx_in_type_closure_ignoring_theorem_bodies'] for t in audit))
print('Source-only flagging cannot certify premise inhabitation, mathematical equivalence or proof validity.')

# Only the statement modules imported by OffList.lean. No solution module.
off=ndjson('offlist.ndjson')
og={t['name']:t for t in off}
require(len(og)==len(off) and len({t['module'] for t in off})==13,'off-list modules')
roots=('AbcFoundations.AbcConjecture AbcVojtaHyperbolicity.AbcOverIntegers AbcVojtaHyperbolicity.AbcQEff '
       'AbcVojtaHyperbolicity.AbcQTower AbcVojtaHyperbolicity.Uniform AbcVojtaHyperbolicity.UniformEff '
       'AbcVojtaHyperbolicity.UniformTower AbcVojtaHyperbolicity.UniformOne IsogenyEstimate.AbcPoly '
       'SiegelZilberPink.ZilberPink SiegelZilberPink.ZilberPinkCurves ShimuraZilberPink.ZilberPink '
       'ZilberPinkTori.ZilberPinkAtypicalInTori ZilberPinkTori.FiniteOptimalInTori '
       'ZilberPinkModularCurves.ZilberPinkModularCurves₂ '
       'ZilberPinkModular.AbcImpliesZilberPinkAtypicalFinite ZilberPinkModular.AbcImpliesOptimalSubvarietiesFinite '
       'EllipticPowers.ZilberPinkAtypicalInEllipticPowers EllipticPowers.FiniteOptimalInEllipticPowers '
       'HypothesesPart1.ZilberPinkMixed HypothesesPart1.ZilberPinkUniv IsobaricSumTheory.ZilberPink '
       'ShimuraEffective.Effective ShimuraEffective.EffectiveOptimalBound').split()
collected={}
for n in roots:
    seen={n};todo=[n];boundary=set()
    while todo:
        for t in og[todo.pop()]['all']:
            if t not in og: boundary.add(t)
            elif t not in seen: seen.add(t); todo.append(t)
    require('sorryAx' not in boundary,(n,'sorryAx'))
    collected[n]={'custom':sorted(seen),'external':sorted(boundary)}
put('offlist_closures.json',collected)
print('Separate statement imports',len(og),'nodes, roots',len(roots))

