import json, re, sys, pathlib
W=pathlib.Path(sys.argv[1]); D=W/'deliverable'; S=D/'lean'/'EqTransport'
where={}
for f in sorted(S.rglob('*.lean')):
    for n,l in enumerate(f.read_text().splitlines(),1):
        m=re.match(r'theorem (\S+)',l)
        if m and m[1]!='sound':
            if m[1] in where: sys.exit('two theorems named '+m[1])
            where[m[1]]=f"{f.relative_to(S)}:{n}"
checker=(S/'Checker.lean').read_text().splitlines()
sound={}; ns=None
for n,l in enumerate(checker,1):
    m=re.match(r'namespace (\w+)Cert',l)
    if m: ns=m[1].lower()
    if l.startswith('theorem sound'): sound[ns]=n
R=json.loads((D/'python'/'receipt.json').read_text())['summary']
C=json.loads((D/'python'/'certificates.json').read_text())
log=(D/'lean_replay.txt').read_text()
def g(p): return int(re.search(p,log,re.M)[1])
sys.path[:0]=[]
import importlib.util
sp=importlib.util.spec_from_file_location('ck',D/'python'/'check_eq_transport.py'); ck=importlib.util.module_from_spec(sp); sp.loader.exec_module(ck)
says={'transport':'a plan is cheapest, with prices','reroute':'a plan is not cheapest, with a rotation that saves','distance':'shortest distances on a graph, a cheapest plan and one potential','split':'every map costs more than a plan that splits, or none exists','balance':'a weight balances the rates','affinity':'no weight balances the rates, with a cycle','steady':'a weight is steady, with its dissipation','entropy':'bounds for entropy production','circulation':'a current as a sum of cycles','forest':'the graph has no cycle, so every steady state is balanced','proximal':'implicit steps and the resting point of a convex quadratic energy','explicit':'the explicit step settles, alternates or diverges','work':'a field is not the slope of a convex energy','gradient':'a flow is a gradient','curl':'a flow is not a gradient','hodge':'gradient and circulation part of a flow','precision':'mean, variance and dissipation of a count, and whether the bound is tight','response':'transport matrix between terminals, and whether it is symmetric'}
rows=['| Kind | What an accepted certificate proves | Tests | Genuine | Altered | `sound` |','|---|---|---|---|---|---|']
for k in ck.KINDS:
    gen=[c for c in C['genuine'] if c['certificate']['kind']==k]
    rows.append(f"| `{k}` | {says[k]} | {len(ck.tests(gen[0]['certificate']))} | {len(gen)} | {sum(c['certificate']['kind']==k for c in C['tampered'])} | `Checker.lean:{sound[k]}` |")
f=lambda x:f"{x:,}"
sc=R['scans']
v=dict(theorems=g(r'^theorems (\d+)$'),theory=g(r'^theory theorems (\d+)'),suite=g(r'^certificate suite theorems (\d+)'),free=g(r'^theorems without any axiom (\d+)'),nochoice=g(r'^theorems without Classical.choice (\d+)'),modules=g(r'^modules (\d+)'),constants=f(g(r'^constants audited (\d+)')),kinds=R['kinds'],sound=min(sound.values()),genuine=R['genuine_accepted'],tampered=R['tampered_rejected'],malformed=R['malformed_refused'],tags=R['fault_tags'],mutants=f(R['mutants']['total']),macc=R['mutants']['accepted'],mrej=f(R['mutants']['rejected']),scans=f(R['scan_checks']),suitecerts=R['genuine_accepted']+R['tampered_rejected'],pairs=R['kind_tag_pairs'],alone=R['pairs_seen_alone'],rest=R['kind_tag_pairs']-R['pairs_seen_alone'],reasons=R['refusal_reasons'],certtable='\n'.join(rows),networks=sc['balance']['networks'],balanced=sc['balance']['balanced'],trees=sc['balance']['trees'],swaps=sc['transport']['swaps_fine_but_not_cheapest'],greedy=sc['transport']['greedy_not_cheapest'],hidden=sc['precision']['driven_but_symmetric_for_two_terminals'],compared=f(R['genuine_accepted']+R['tampered_rejected']+R['mutants']['total']),**{'s_'+k:f(x['checks']) for k,x in sc.items()})
if v['mutants']!=f(g(r'^verdicts compared (\d+)')) or R['mutants']['verdicts_sha256'] not in log: sys.exit('mutant record differs')
for name in ('FINDINGS.md','README.md','EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md'):
    t=(W/'work'/'prose'/name).read_text()
    t=re.sub(r'\(\[\[(\w+)\]\]\)',lambda m:f"(`{m[1]}`, `{where[m[1]]}`)",t)
    t=re.sub(r'\[\[(\w+)\]\]',lambda m:f"`{m[1]}` (`{where[m[1]]}`)",t)
    t=re.sub(r'\{(\w+)\}',lambda m:str(v[m[1]]),t)
    (D/name).write_text(t); print(name,len(t.splitlines()),'lines',len(t.split()),'words')
