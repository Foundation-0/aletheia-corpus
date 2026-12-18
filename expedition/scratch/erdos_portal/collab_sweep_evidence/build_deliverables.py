import json, pathlib, hashlib, collections, re, datetime
ROOT=pathlib.Path(__file__).parent
OUT=ROOT.parent
BASE=pathlib.Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition')
def load(p): return json.loads(p.read_text())
def rel(p): return str(p.relative_to(OUT))
def entry(p): return {'path':rel(p),'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
def source_link(o,r,ref,p): return f'https://github.com/{o}/{r}/blob/{ref}/{p}'
idx=load(OUT/'ERDOS_OPEN_INDEX.json')
open_numbers={int(x['number']) for x in idx['open_falsifiable_verifiable']}
index={int(p['number']):p for p in idx['problems']}
def status(n):
    p=index.get(n,{})
    return {'number':n,'status':p.get('status',{}).get('state','unlisted'),'in_608':n in open_numbers,'tags':p.get('tags',[]),'url':f'https://www.erdosproblems.com/{n}'}
baseline=load(BASE/'cartography/collaborator_portals_state.json')
old=baseline['collaborators']['1337isnot1337']['primary_portals']['1337isnot1337/solved-conjectures']
graphs={}; counts={}
for owner in ['1337isnot1337','0thernes']:
    repos=load(ROOT/(owner+'_repos.json'))
    records=[]
    for repo in repos:
        assert repo['isPrivate'] is False
        p=ROOT/owner/repo['name']; raw=load(p/'census.json'); branches=raw['branches']; prs=raw['open_prs']
        assert isinstance(branches,list) and isinstance(prs,list)
        rec={'metadata':repo,'default_head':raw.get('head',next((b['commit']['sha'] for b in branches if b['name']==(repo['defaultBranchRef'] or {}).get('name')),None)),'branches':[{'name':b['name'],'sha':b['commit']['sha'],'protected':b.get('protected')} for b in branches],'non_main_branches':[b['name'] for b in branches if b['name']!='main'],'open_prs':prs,'math_or_recent_screen':raw['math_or_recent'],'recent_commits':raw.get('commits',[]),'census_evidence':rel(p/'census.json'),'tree_count':raw.get('tree_count'),'tree_truncated':raw.get('tree_meta',{}).get('truncated'),'nondefault_tip_errors':[k for k,v in raw.get('nondefault_activity',{}).items() if 'error' in v]}
        if (p/'tree.json').exists():
            tree=load(p/'tree.json')
            rec['tree_evidence']=rel(p/'tree.json')
            rec['proof_file_counts']={ext:sum(x['type']=='blob' and x['path'].lower().endswith(ext) for x in tree) for ext in ['.lean','.tex','.md','.py']}
        if (p/'root_tree.json').exists():rec['root_tree_evidence']=rel(p/'root_tree.json')
        docs=[]
        for f in sorted((p/'sources').glob('*/*')):
            if f.is_file() and f.name in ('README.md','CLAIMS.md','LIMITATIONS.md'):
                docs.append(entry(f)|{'url':source_link(owner,repo['name'],f.parent.name,f.name)})
        if docs:
            rec['claim_sources']=docs
            claim_rows=[]
            for f in sorted((p/'sources').glob('*/CLAIMS.md')):
                for ln,line in enumerate(f.read_text().splitlines(),1):
                    if line.startswith('|') and re.match(r'^\|\s*(?:\*\*)?[A-Za-z]*\d',line):
                        claim_rows.append({'line':ln,'source':rel(f),'claim_row':line})
            if claim_rows:rec['claim_table_rows']=claim_rows
        records.append(rec)
    graphs[owner]=records
    counts[owner]={'public_repos':len(records),'math_or_recent_repos':sum(r['math_or_recent_screen'] for r in records),'branches':sum(len(r['branches']) for r in records),'non_main_branches':sum(len(r['non_main_branches']) for r in records),'open_prs':sum(len(r['open_prs']) for r in records),'readme_claim_census':sum(any(x['path'].endswith('/README.md') for x in r.get('claim_sources',[])) for r in records),'branch_tip_errors':sum(len(r['nondefault_tip_errors']) for r in records)}
m=ROOT/'1337isnot1337/solved-conjectures'; main='394c5374087e9a33b3a3d2524955c0327978faab'; research='d3ce54c4e1a2f31da73fc7bdc20e3f1030133dbe'
tree=load(m/'tree.json'); current_dirs={x['path'].split('/')[1] for x in tree if x['type']=='tree' and x['path'].startswith('results/') and x['path'].count('/')==1}
new_dirs=sorted(current_dirs-set(old['results_dirs']))
def compare(ref):
    pages=load(m/f'compare_{ref}.json')
    return {'head':ref,'ahead_by':pages[0]['ahead_by'],'status':pages[0]['status'],'commit_messages':[{'sha':c['sha'],'date':c['commit']['committer']['date'],'message':c['commit']['message'],'url':c['html_url']} for page in pages for c in page['commits']],'compare_evidence':rel(m/f'compare_{ref}.json'),'api_net_file_count':len(pages[0]['files'])}
delta_main=compare(main); delta_research=compare(research); delta_research['tree_net_changed_blob_count']=len(load(m/f'changed_{research}.json')); delta_research['tree_diff_evidence']=rel(m/f'changed_{research}.json')
delta_main['changed_result_dirs']=sorted({f['filename'].split('/')[1] for f in load(m/f'compare_{main}.json')[0]['files'] if f['filename'].startswith('results/')})
pr_delta={}
for repo in ['solved-conjectures','alpoge-lean-deobfuscated']:
    before=load(BASE/f'scratch/collab_pulse_iter4/census/1337isnot1337/{repo}.json'); after=load(ROOT/f'1337isnot1337/{repo}/census.json')
    pold={x['number'] for x in before['pulls']}; pnew={x['number'] for x in after['open_prs']}
    pr_delta[repo]={'new_open':sorted(pnew-pold),'no_longer_open':sorted(pold-pnew),'before_count':len(pold),'after_count':len(pnew),'previous_branches':before['branches'],'current_branches':{b['name']:b['commit']['sha'] for b in after['branches']},'threads':[rel(f) for f in sorted((ROOT/'1337isnot1337'/repo).glob('pr_*_threads.json'))]}
ops=load(ROOT/'operators.json')
read_manifest=[]
for op in ops:
    p=ROOT/op['owner']/op['repository']
    ref=op.setdefault('ref',load(p/'census.json')['head'])
    op['open_index_crossmatch']=[status(n) for n in op['erdos_numbers']]
    op['primary_sources']=[]
    for name in op['files']:
        f=p/'sources'/ref/name
        assert f.exists(), f
        e=entry(f)|{'url':source_link(op['owner'],op['repository'],ref,name),'operator_id':op['id'],'read_scope':'complete primary proof file or complete theorem-bearing note (semantic read)'}
        op['primary_sources'].append(e);read_manifest.append(e)
    if ref=='836b325f2e5a6c3be799245f51412d63da0a3a3c':op['current_pr_head_identical_source_blobs']='11dce19d6d44478d5315d8c90398d244048ef465'
archive_dir=ROOT/'0thernes/0thernes-research-archive/sources/cd2620bfb917a74c007ea0cfdda078a9178e43f3'
ledger=load(archive_dir/'registry/RESULTS_LEDGER.json')
ledger_counts=dict(collections.Counter(x['kind'] for x in ledger['results']))
archive_snapshot={'ledger':entry(archive_dir/'registry/RESULTS_LEDGER.json'),'count_by_kind':ledger_counts,'result_count':len(ledger['results']),'archive_entries':74,'pins_matching_live':22,'pins_with_newer_commits':52,'results':ledger['results'],'archive_claims_scope':'155 author-audited entries, no peer review, source audit scopes and cited dependencies retained; 0 of 2000 Mega-Atlas problems retired; no duplicated headline theorem counts.'}
# Direct cross-match numeric directory targets and explicitly cited numbers in proof notes.
number_rx=re.compile(r'(?i)(?:erd[oöő]s(?:[ -]?problem)?[\s_#-]*|erdosproblems\.com/)(\d{1,4})(?!\d)')
numbered={}
for p in sorted((m/'sources'/main/'results').glob('*/README.md')):
    name=p.parent.name
    match=re.match(r'erdos-(\d+)(?:-|$)',name)
    nums={int(match[1])} if match else set()
    nums.update(int(n) for n in number_rx.findall(p.read_text()) if int(n) in index)
    if nums:
        numbered[name]={'numbers':[status(n) for n in sorted(nums)],'source':entry(p),'baseline_present':name in old['results_dirs'],'note':'explicit references include sibling and background problems; scope from source, no automatic retirement'}
catalogue_file=m/'sources'/main/'CONTENTS.md'
aliases_file=m/'sources'/main/'site/search-aliases.json'
aliases=load(aliases_file)
catalogue_rows=collections.defaultdict(list)
for line_no,line in enumerate(catalogue_file.read_text().splitlines(),1):
    if line.startswith('|'):
        matches=re.findall(r'\(results/([^/)]+)',line)
        if matches: catalogue_rows[matches[0]].append({'line':line_no,'text':line})
catalogue_number_crossmatch={}
for directory in sorted(current_dirs):
    rows=catalogue_rows.get(directory,[])
    alias=aliases.get(directory,[])
    nums=set(int(n) for n in number_rx.findall(' '.join(alias)+' '+' '.join(row['text'] for row in rows)) if int(n) in index)
    match=re.match(r'erdos-(\d+)(?:-|$)',directory)
    if match:nums.add(int(match[1]))
    if nums:
        catalogue_number_crossmatch[directory]={'numbers':[status(n) for n in sorted(nums)],'catalogue_rows':rows,'search_aliases':alias,'baseline_present':directory in old['results_dirs'],'scope':'Catalogue and aliases identify related numbers; exact scopes require result proof, parent retirement is not inferred.'}
other_num=collections.defaultdict(set)
for p in sorted((ROOT/'0thernes').glob('*/sources/*/*.md')):
    if p.name not in ['README.md','CLAIMS.md','LIMITATIONS.md','RESULTS.md']:continue
    for n in number_rx.findall(p.read_text()):
        if int(n) in index:other_num[int(n)].add(p.relative_to(ROOT).parts[1])
for n in [142,160,3,30,689]:other_num[n]
cross={'index_count':len(open_numbers),'index_source_sha256':idx['source_sha256'],'1337_readme_numbers':numbered,'1337_catalogue_number_crossmatch':catalogue_number_crossmatch,'1337_catalogue_evidence':[entry(catalogue_file),entry(aliases_file)],'0thernes_explicit_number_mentions':[status(n)|{'repositories':sorted(rs),'scope':{142:'partial and finite frontier',160:'partial growth and exact finite cases',3:'related external proof/statement fidelity, parent open in supplied index',30:'catalogued open',689:'bounded n≤232 formal audit, no global closure'}.get(n,'reference only')} for n,rs in sorted(other_num.items())]}
fresh_main=[
 {'name':'erdos-hajnal-lifts','number':61,'scope':'purity and average-density block equivalence for every fixed H; iterated free lifts; construction of blocks open','status':'partial'},
 {'name':'erdos-nesetril','number':149,'scope':'even degree conjectured strong-edge coloring bound for components with ≤5d²/2+2 edges; center deletion extensions, odd parity qualifications','status':'partial'},
 {'name':'erdos-turan-additive-basis','number':28,'scope':'grammar, prefix complexity, mixed representation obstructions','status':'partial'},
 {'name':'searles-counterexample','number':None,'scope':'35 facets and flippable pairs on eight atoms, disproves both Fibonacci formulas; farilyaz contribution','status':'full disproof of named predictions'}]
fresh_research=[
 {'name':'chu-fujita-matching','scope':'External candidate, matching of ≥ceil((3n+2)/8) avoiding prescribed edge whose deletion preserves 2-connectivity. Reduction existence remains written; reviewer requested checking essential three-edge cut.'},
 {'name':'triangular-height','scope':'Proposed bound T<p^20 for extensions of n,2n triangular pair, O(H^{2/3+η}) parameter count and prime O(H^{1/2+η}); finite p≤2000 result depends on analytic estimates.'},
 {'name':'triangular-split','scope':'Pell orbit character/congruence sieve exploration, not full triangular extension solution.'},
 {'name':'kelly-ulam-colored-anchors','scope':'Restricted selector obstruction families, central/simple group kernels, compressed row decks, determinant/involution/Tracy–Widom overlap rates; unrestricted graph reconstruction open.'},
 {'name':'three-difference-windings/nonmixed-forbidden-period/malek-compound-norm/saxton-yu-capacities','scope':'Four Pulse-4 full-read PRs #2574–#2577 merged into research 2026-12-17; do not double count as new solutions.'}]
# Already indexed in pulse4: newly added formal coverage warrants a Law-4 hold.
law4=[66,176,611,819,1035]
law_notes={
66:'Complete logarithmic-limit existence for each positive constant, both counting conventions; prior written claim, new formal PR.',
176:'Fixed-interior exponential forcing disproof, new simultaneous formal endpoint; prior written result.',
611:'Both maximal-clique transversal questions answered in project. Leading threshold constant remains open.',
819:'Leading 1/2 coefficient for floor(sqrt N) integers; external Lean claimed. #840 remains distinct.',
1035:'Positive spanning cube answer, external full Lean cited; shared source conditional on large-dimension hypothesis.'}
partial_updates={
107:'convex-quotient restriction',901:'contact spread',149:'bounded size and center deletion',61:'purity reduction',28:'restricted grammars and prescribed sets',142:'finite AP caps and interval split bounds',160:'finite transition/product upper bound',1095:'exact LCM exceptions; g(k) growth and ratios open',634:'double-angle exclusion refuted; parent remains open',544:'gap≥4; divergence open',866:'positive-five subcase; other variants open',917:'nine-color prediction refuted; optimum and six-color case open',1100:'open PR #1324 finite seven-prime extrema; asymptotic open',840:'coefficient reduction to convolution extremum, numerical value open'}
targets=[
 (142,'P0','O08,O09,O10,O11,O12','Prove generalized odd-circuit fiber density bound, then compute n=5,6 exact obstruction; or optimize affine intercept via rational positive-combination certificate. Explicitly distinguish finite torus and integer carry transfer.','math0/studies/sidon-gramian-heritage; math0/studies/ultrametric-tensor-rank-witnesses; quotient-lp-bounds'),
 (28,'P0','O01','Find unavoidable recursive/independent complement structures in dense bounded-representation basis prefixes, or prove that an arbitrary hypothetical basis cannot exhibit the required exponential width. First strike finite fixed cap with exact grammar/path witnesses.','math0/studies/sidon-gramian-heritage; quotient-lp-bounds'),
 (107,'P0','O04','Effective weighted circular bound; enumerate potential weighted ordinary-center obstruction and formalize exact orientation realization. Later remove convex quotient hypothesis.','incentre-lattices; quotient-lp-bounds'),
 (160,'P0','O02,O11','Improve explicit deterministic modular construction: exact coloring hypergraph with first-nonzero p-adic digit, finite normal forms and cubic collision constraints. Main asymptotic stronger than fixed p tower remains open.','math0; quotient-lp-bounds'),
 (901,'P1','O03','Derive global contradiction from low contact load plus shared exact-intersection witnesses; seek a dual incompatibility certificate rather than count contacts alone.','quotient-lp-bounds; math0'),
 (1100,'P1','O06','Extend exact subset-order chambers to 8 prime factors via symmetry, strict comparison normals and exact LP feasibility; seek asymptotic upper bound on disjoint adjacencies. PR #1324 seven-value finite result is old and open.','quotient-lp-bounds; math0/projects/permutation-sums'),
 (840,'P1','O01','Optimize convolution-square peak C with step-function rational certificates, then prove metric lifting from quasi-Sidon sets. Distinguish solved #819 from #840.','math0/studies/sidon-gramian-heritage'),
 (1095,'P1','O10','Remaining g(k) growth/successive ratio: exact valuation carry sieve with LCM/divisor obstruction; seek uniform upper bounds and identify finite vs asymptotic gaps.','math0/projects/covering-min-modulus; quotient-lp-bounds'),
 (634,'P1','O07','General tile-count classification by exact oblique lattice norms, nonnegative cone widths and boundary winding certificates.','incentre-lattices'),
 (149,'P2','O05,O06','Use exact coloring conflict graph reciprocal clique weights and center extension; show global center existence or better odd-degree bound.','math0; quotient-lp-bounds'),
 (61,'P2','O05','Prove pure block existence for a new forbidden graph using finite quotient/iterated lift and rank intersection; reduction alone insufficient.','math0')]
targets=[status(n)|{'priority':prio,'operators':ids.split(','),'attack':attack,'foundation0_asset':asset} for n,prio,ids,attack,asset in targets]
assert all(x['in_608'] for x in targets)
interpose=[]
for p in sorted(ROOT.glob('interpose_*.json')):
    if p.name=='interpose_queries.json':continue
    d=load(p);interpose.append(d|{'evidence':entry(p),'independent_transfer_status':'candidate only; tool ranking/gate labels not independent mathematical proof'})
interpose_count=sum(len(x['rag_hits']) for x in interpose)
assert len(interpose)==5 and all(x['pillars_total']==7 for x in interpose)
assert len(read_manifest)==17 and len(ops)==12
hygiene={'LAKE_BUILDS':0,'GPU_RUNS':0,'PYCACHE':len(list(ROOT.rglob('__pycache__')))+len(list(ROOT.rglob('*.pyc'))),'THIRD_PARTY_PRS':0,'SPEND_USD':0,'WEIGHTS':0,'clones_created':0,'cleanup_ok':True,'only_requested_scratch_paths':True,'hygiene':'PASS'}
assert hygiene['PYCACHE']==0
report={
 'schema':'collab_sweep_1337_0thernes_v1','capture_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'baseline_utc':baseline['pulse4']['utc'],'baseline_capture_complete_utc':baseline['pulse4']['capture_complete_utc'],'baseline_main_sha':old['main_sha'],'baseline_result_count':old['results_count'],
 'census_counts':counts,'1337isnot1337':{'public_repo_graph':graphs['1337isnot1337'],'main_delta':delta_main,'research_delta':delta_research,'new_result_directories':new_dirs,'new_catalogue_results':fresh_main,'new_research_candidates':fresh_research,'pr_delta':pr_delta,'formalization_pr_2580':{'full_stated_results':38,'partial_new_checks':17,'head':'11dce19d6d44478d5315d8c90398d244048ef465','body_candidate':'836b325f2e5a6c3be799245f51412d63da0a3a3c','full_head_source_blobs_identical':True,'scope':'No new catalogue item from the PR; 5 complete formalizations are partial mathematical results. Overall hosted gate pending per body.'}},
 '0thernes':{'public_repo_graph':graphs['0thernes'],'official_archive_ledger':archive_snapshot,'fresh_nonledger_claims':'See O08–O12, plus per-repo live claim_sources and commits. Archive lag means no additive counts across author repositories. MRST threshold includes external finite cases. Dales–Żelazko disproof is faddat et al.; 0thernes independently audits it and proves positive finite-codimensional/PI/principal-radical results.'},
 'newly_solved_erdos_numbers':[],'newly_solved_erdos_explanation':'No newly added catalogue entry establishes an entire numbered Erdős problem since Pulse 4. Searles is an unnumbered refutation. Existing numbered claims now have fresh formal evidence; they are conservative Law-4 exclusions below. This is claim triage, not an independent proof or update to the upstream index.',
 'law4_exclusion_numbers':law4,'law4_exclusion_details':[status(n)|{'scope':law_notes[n],'previously_scanned':True,'disposition':'exclude whole-question strike pending independent verification'} for n in law4],
 'partial_numbered_updates':[status(n)|{'scope':v,'disposition':'retain appropriate unresolved variants'} for n,v in partial_updates.items()],
 'crossmatch':cross,'reusable_operators':ops,'high_ev_open_sibling_targets':targets,'interposition_hits':interpose,
 'held_contribution_ideas':[{'operator_id':o['id'],'idea':o['held'],'state':'HELD_NO_THIRD_PARTY_PR'} for o in ops],
 'full_text_reads':read_manifest,'independent_small_checks':load(ROOT/'independent_small_checks.json'),
 'limitations':['Complete public repository/branch/open PR census. Recent commit/tree coverage is metadata for math/recent repos; long-tail proofs, all historical revisions and all branch-only theorem statements are not semantically audited. Three recursive GitHub tree responses were truncated for old forks/RH archive; complete root directory listings retained.','12 highest-leverage result clusters with 17 complete primary proof files or notes read; additional source/README and correction reads and claim ledgers retained, not counted as full proof reads.','Author-reported Lean/kernel checks were read, no local Lake builds. No independent mathematical determination of all 155 archival statements. Public graph is a rolling observation, not an atomic global GitHub snapshot.','Direct problem web pages inaccessible via web tool; target statuses are the supplied local 608 open index and pinned author statements.'],
 'hygiene':hygiene}
(OUT/'COLLAB_SWEEP_1337_0THERNES.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
md=[]
def add(s=''):md.append(s)
add('# Deep fresh mathematics portal sweep — 1337isnot1337 and 0thernes')
add(f"\nCapture UTC {report['capture_utc']}. Pulse 4 watermark {report['baseline_utc']}. Cross-match against all **{len(open_numbers)}** open/falsifiable/verifiable problem numbers in the supplied index. Full graph, pinned sources, SHA-256 read ledger and raw interposition results are in [structured JSON](COLLAB_SWEEP_1337_0THERNES.json).")
add('\n## Strike decision and Law-4')
add('\n**One new complete named disproof** on 1337 main (Searles Fibonacci predictions, external contributor farilyaz), three new partial Erdős entries, 12 main commits and 79 research commits. **Zero entirely new numbered Erdős closures since Pulse 4** established from the fresh evidence. #66, #176, #611, #819 and #1035 are existing complete-answer claims with fresh formal/review evidence and all still show open in the supplied index. Exclude their already-answered whole questions from Wave 2 pending independent scrutiny. #176 specifically receives a simultaneous all-large-length formal endpoint in the open shared-library PR.')
for n in law4:add(f"- [#{n}](https://www.erdosproblems.com/{n}) — {law_notes[n]} Index: {status(n)['status']}.")
add('\n#142 and #160 remain open. Keep #28, #61, #107, #149, #634, #840, #901, #1095 and #1100 available at the actual unresolved scope. #544, #866, #917 also retain unresolved variants. None of the finite cases or conditional theorem endpoints retires its parent problem.')
add('\n## Public census — SOP-9/10')
add('\n| Author | Public repos | Math/recent inspected | Branches | Non-main | Open PRs |')
add('|---|---:|---:|---:|---:|---:|')
for o,c in counts.items():add(f"| {o} | {c['public_repos']} | {c['math_or_recent_repos']} | {c['branches']} | {c['non_main_branches']} | {c['open_prs']} |")
add('\nAll repos filtered isPrivate=false; 0thernes exceeded requested first 100, so paginated to 187. Every listed repository has paginated branches and PRs with pinned branch SHA and full open PR bodies. Recent commit lists, tree inventories and branch-tip activity are recorded per mathematical/recent repo. Three recursive trees truncated on large old forks/RH archive; root trees retained. No recursive subtree or full theorem audit of those long tails is claimed.')
add(f"\n1337 Solved Conjectures main [{old['main_sha'][:12]}](https://github.com/1337isnot1337/solved-conjectures/tree/{old['main_sha']}) → [{main[:12]}](https://github.com/1337isnot1337/solved-conjectures/tree/{main}), 560 → {len(current_dirs)} result directories. Research [{research[:12]}](https://github.com/1337isnot1337/solved-conjectures/tree/{research}), 79 commits and {delta_research['tree_net_changed_blob_count']} net changed blobs on complete pinned tree comparison. The compare endpoint capped files at 300; the full tree diff recovers all changes.")
add('\n| New main entry | Parent | Scope |')
add('|---|---|---|')
for x in fresh_main:add(f"| [{x['name']}](https://github.com/1337isnot1337/solved-conjectures/tree/{main}/results/{x['name']}) | {('#'+str(x['number'])) if x['number'] else 'Searles'} | {x['scope']} ({x['status']}) |")
add('\nOther main result supplements include lonely runner residue stability (bounded majority and o(N) edits; finite consequence depends on Ren L6), Chvátal saturated repair/scarce interface reservation, Reed bounded quotient substitutions with fractional equality and explicit cutoff, Property B contact spread, ordered polygon clusters, Rota repetition and two-row completion, Berge–Fulkerson prescribed-pair NP-completeness, and Caccetta–Häggkvist deficient local triangles and cyclic support descent. The parent conjectures remain open.')
add('\nResearch-branch outcomes from commits and changed tree paths:')
for x in fresh_research:add(f"- **{x['name']}** — {x['scope']}")
add('\nCurrent Solved Conjectures open PRs (all 11), with relevant review outcomes:')
for x in next(r for r in graphs['1337isnot1337'] if r['metadata']['name']=='solved-conjectures')['open_prs']:add(f"- [#{x['number']}]({x['html_url']}) · {x['user']} · {x['title']}")
add('\n#2574–#2577 all approved by 1337 and merged to research on 17 Dec 22:52–22:53 UTC. #2579 approved, remains open. #2580 is open with 38 complete checks of stated results (5 of them partial mathematics), 17 partial checks, no new catalogue entry. PR head 11dce19d6d44, body pins 836b325f2e5a; all 25 fetched source blobs from body revision compared identical with current head. Full combined 692-module / 169-endpoint gate pending per author description. #1324 reports exact seven-prime sequence 1,2,4,7,13,22,38 and maximum witness 58,976,615,394,895; #1100 asymptotic open. #1311 handles specialized Searles flippable pairs.')
add('\nAlpoge main c3a8a4741ea9 contains guide/readability changes in sampled last 50 commits, 221 open PRs, up from 21; #1557 consolidates 209 name-audit PRs and #1558 combines reading/audit branches. #1001 merged after owner approval. This is an annotated reading edition of asserted source proofs. New theorem closures were not inferred from renamings. The other recently pushed portfolios are cops, author website, agent-mail fork; commit screens and project descriptions show tooling/site work. Full graph has the older math repos, including collatz, Riemann, factoring, matrix bounds and erdos-99.')
add('\n## 0thernes author graph and archived theorem census')
add('\nThe [canonical numbered ledger](https://github.com/0thernes/0thernes-research-archive/blob/cd2620bfb917a74c007ea0cfdda078a9178e43f3/RESULTS.md) records 155 results in 74 entries, 22 pins matching live and 52 newer than archived pins. Counts by author classification: 4 answers to published/open questions, 62 new theorems, 16 bounded cases, 1 refutation, 57 known results formalized, 15 engineering suites. Zero Mega-Atlas grand problems retired. The JSON carries **all 155 records**, statements, audited commits, Lean declarations, axioms and limits; per-repository live README/CLAIMS/LIMITATIONS evidence and recent commit/tree data cover the current graph. Counts refer to registry entries and must not be added to raw Lean declaration totals.')
for x in ledger['results']:
    if x['kind'] in ['ANSWERS_PUBLISHED_QUESTION','REFUTATION']:add(f"- R{x['n']} — {x['title']}. {x['evidence']}; audited {x['audited_commit'][:12]}. [Ledger entry](https://github.com/0thernes/0thernes-research-archive/blob/cd2620bfb917a74c007ea0cfdda078a9178e43f3/RESULTS.md#r{x['n']})")
add('\nR44 explicit contextuality counts (7^k−5^k)/2 and (6^k−4^k)/2, R45 representative-case failure uses cited orbit identification outside Lean, R100 classification count 198 vs 202 has certificate hypotheses and the Laver period conjecture remains open. The Dales–Żelazko disproof belongs to faddat et al.; 0thernes teardown and exterior tower independently replay the submitted theorem and derive positive PI/principal-radical results. Spectral lab and Persistent Products contain norm-dependent joint radius, exact divisibility and infinite-product existence results. Other archive themes include Fuglede weak tiling, Barker–Hadamard, Weyl magic, quantum Latin designs, noncommutative algebra, cap-set relaxations and Shannon capacity. Consult the per-result limits in JSON.')
add('\nThe unusually concentrated new #142 frontier has seven recent anomaly repos (Z4 cap, class-3 Baer impossibility, quadratic recurrence, Ising/Terwilliger, Rényi spectra, cyclic degree-five, composite exchange), dyadic affine/SA3, direct Behrend, MRST all-prime, 160 direct shells, ten-frontiers/capacity, torsion, cyclotomic and slice-rank constraints. Each repository current source and claims ledger are pinned in JSON. The frontier dossier openly corrects the Heisenberg H5 coordinate map: T(x,y,z)=(x,y,z+2xy) over F5, canceling quadratic second difference. 42-point lower bound is formal; upper bound 42 takes no_43_ge11/no_43_eq10 as premises, with external computer search. Also distinguishes the duplicate (16,13) group labels from intended (16,3). [Corrections](https://github.com/0thernes/erdos-142-frontier-dossier/blob/93ada7e2f0a01f9f6caaf2d5dfedfc6d0055539e/paper/CORRECTIONS-2026-12-17.md)')
add('\nAdditional live claim-ledger results (not counted as complete proof reads):')
live_notes=[
 ('erdos142-step3-baer-impossibility','Class-3 Baer obstruction 128(q.a−p.a)=1 mod m; no right-3-AP bijection to class≤2; UT4(F2) lower caps 20 and 34 in Lean, upper caps externally certified.'),
 ('erdos142-post-szekeres-echo','Palindromic AP-free mirror immunity and scale-invariant boundary signature with echo counts 1,4,14,41,99,260 for m≥5. Unpruned base catalogue completeness is external.'),
 ('erdos142-ising-sign-terwilliger','F2 switching positivity, Z3 Eisenstein sign obstruction, AGL(1,Fp) cross-ratio AP characterization {2,2^-1,p−1} and mod-6 orbit collapse.'),
 ('erdos142-exact-renyi-entanglement','Block area moment identity N^k Tr(ρ^k)=Σ A_i^k, Rényi-2 mirage Tr(ρ²)=1/4 but Tr(ρ³)=11/144, order-16 atlas claim. The corrected Dossier group labels demand remapping this older 14-group atlas before promoting its completeness.'),
 ('erdos142-cyclic-rigidity-degree5','Odd cyclic repetition inequality u|A|≤t r3(u), no pair t<v≤2t both with cyclic/interval equality, degree≥6 deletion improves 2^|B|(7/8)^e3; external anchors for larger finite gaps.'),
 ('erdos142-composite-sqrt-exchange','Primality dichotomy for S_k excluding multiples of k in [1,k(k−1)]; exact parity fracture r_k(2k−1)=2k−2 odd, 2k−3 even; stride-29 product exchange amplifies 935 vs 867. Composite threshold exact values k=4..10 externally certified.')]
for name,note in live_notes:
    c=load(ROOT/'0thernes'/name/'census.json')
    add(f"- {name} — {note} [Claim ledger]({source_link('0thernes',name,c['head'],'CLAIMS.md')})")
add('\n## K-11 — 12 selected proof clusters (17 complete primary proof files or theorem-bearing notes)')
add('\nAll primary files below were read from pinned GitHub source, with bytes and SHA-256 in the manifest. Scope is the specified file and written proof; cited dependencies and all other historical source versions were not independently reconstructed. Author kernel/replay statements are reported evidence. Three independent small arithmetic controls confirm the Searles 256 distinct sums/35 flips/35 walls, Z4 128-fiber witness with zero incompatible parity pairs, and mod-41 coloring with zero violating APs.')
for op in ops:
    add(f"\n### {op['id']} — {op['title']}")
    add(f"\n**Scope:** {op['classification']}. " + ' '.join(f"[#{n}](https://www.erdosproblems.com/{n}) ({status(n)['status']})" for n in op['erdos_numbers']))
    add(f"\n**Statement.** {op['theorem']}")
    add(f"\n**Stage A.** {op['stage_a']}")
    add(f"\n**Stage B.** {op['stage_b']}")
    add(f"\n**Transfer.** {op['transfer']}")
    add(f"\n**Boundary.** {op['boundary']}")
    add(f"\n**Held contribution.** {op['held']}")
    add('\nPrimary sources: '+', '.join(f"[{pathlib.Path(e['path']).name}]({e['url']})" for e in op['primary_sources']))
add('\n## Wave 2 priority targets — checked against 608-index')
add('\n| Priority | Number | Operator | First attack and Foundation-0 assets |')
add('|---|---|---|---|')
for t in targets:add(f"| {t['priority']} | [#{t['number']}]({t['url']}) ({t['status']}) | {', '.join(t['operators'])} | {t['attack']} Assets: {t['foundation0_asset']}. |")
add('\nThe proposed generalized fiber cap proof (O08) is especially concrete. For an inconsistent system v·b=1, a minimal odd zero-sum B subset is a circuit with at most n+1 elements. The corresponding simple odd cycle in the Cayley graph has at most (ℓ−1)/2 chosen vertices; summing all translates bounds fiber density. All fibers above that threshold have normals, so the existing Hadamard-rank theorem bounds their number. The sole possible >1/2 fiber contributes at most 2^(n−1) extra. This supplies the displayed candidate finite-group bound; replay proof/statement and negative controls before promoting it. Integer #142 still needs a carry-safe bridge.')
add('\n## SOP-19 — seven-pillar Turn-0')
add('\nFive prescribed python3 -I -B portal_ingest_interpose.py calls, inline stripped mechanisms, no --rag-db. All five RAG outputs available; 40 ranked rows total. Tool gate labels are retained; even a tool EXACT_OPERATOR_VERIFIED annotation is not an independently established cross-field transfer. Relevant and rejected analogies below.')
add('\n| Cluster | Pillars matched | Top returned node | Audit decision |')
add('|---|---:|---|---|')
audit={'paired-scales':'No keyword pillar; wrong-domain attribution/Khipu hits. Preserve modular correction and arrangement count; no direct transfer established.','finite-fiber-rank':'math0 rank/Gram operators worth mapping; Hadamard transform similarity alone insufficient because the Hadamard product is entrywise, not Walsh transform.','rounded-interval-potential':'Verge/optics/attention hits unrelated. Direct use of rational Farkas certificate in quotient-lp-bounds requires deriving the same gluing laws.','tagged-reflection':'Historical exact operators and carry arithmetic plausible; no automatic transfer from neural recurrence. Use Sidon construction and complement arithmetic.','divisor-hall-wall':'Matroid greedy/intersection node directly relevant to rank/Hall lemma; Landau/Hall transport lexical homonym. LCM beta-binomial certificate has an independent classical arithmetic link.'}
for x in interpose:add(f"| {x['title']} | {x['pillars_hit']}/7 | {x['rag_hits'][0]['title']} | {audit[x['title']]} |")
add('\nRaw 7×5 pillar matrices, all matched primitives, archive nodes, rational rankings and 40 entries are in JSON. No cross-field equivalence is asserted without explicit operator proof.')
add('\n## Hygiene and remaining scope')
add('\nRead-only GitHub calls, no public mutations; no Lake builds, GPU jobs, model weights, spend or clones. Python -I -B throughout, no pycache. All artifacts inside the two authorized scratch destinations; no edits to shared cartography or PI ledger. The explicit open-index cross-match includes every explicit number from the complete 564-entry catalogue and search-alias index, plus numbered README targets and sibling mentions, including existing baseline directories, and 0thernes explicit numbered mentions. The semantic proof sweep covers 12 prioritized clusters; the long-tail repo census and archival claims are source-indexed without implying every statement has been independently proven.')
add('\n[Full graph and data](COLLAB_SWEEP_1337_0THERNES.json) · [Primary evidence](collab_sweep_evidence/) · [Open index](ERDOS_OPEN_INDEX.json)')
(OUT/'COLLAB_SWEEP_1337_0THERNES.md').write_text('\n'.join(md)+'\n')
receipt=[
 f"REPOS_1337={counts['1337isnot1337']['public_repos']} (non-main={counts['1337isnot1337']['non_main_branches']}; open PRs={counts['1337isnot1337']['open_prs']})",
 "NEW_SOLVES_1337=1 complete named disproof (Searles/farilyaz); 3 new partial numbered entries; 38 full/17 partial formal PR checks",
 f"REPOS_0THERNES={counts['0thernes']['public_repos']} (non-main={counts['0thernes']['non_main_branches']}; open PRs={counts['0thernes']['open_prs']})",
 "SOLVES_0THERNES=4 archived literature answers; 62 new theorems; 16 bounded; 1 refutation; 57 known formalized; 15 engineering; MRST mixed threshold separately scoped",
 "NEW_ERDOS_SOLVED_NUMBERS=NONE since Pulse4; LAW4_RECONFIRMED=66,176,611,819,1035",
 f"FULL_TEXT_READS={len(read_manifest)} primary files across {len(ops)} clusters",
 "TOP_REUSABLE_OPERATORS=O01 tagged reflection/grammar; O02 paired scales; O08 parity fiber rank; O09 rounded affine telescope; O10 LCM divisor obstruction",
 "TOP_OPEN_SIBLING_TARGETS=142,28,107,160,901,1100,840,1095,634,149,61",
 f"INTERPOSE_HITS={interpose_count} ranked rows across 5 runs; 0 independently proven transfers",
 f"MD_PATH={OUT/'COLLAB_SWEEP_1337_0THERNES.md'}",
 f"JSON_PATH={OUT/'COLLAB_SWEEP_1337_0THERNES.json'}",
 "HYGIENE=PASS","CLEANUP_OK=YES","PYCACHE=0","LAKE_BUILDS=0 GPU_RUNS=0 THIRD_PARTY_PRS=0 SPEND_USD=0 WEIGHTS=0",
 "COVERAGE=complete public graph; selected semantic reads; 3 old large tree truncations with root listings retained"
]
assert len(receipt)<=22
(BASE/'scratch/collab_sweep_1337_0thernes_receipt.txt').write_text('\n'.join(receipt)+'\n')
print(json.dumps({'counts':counts,'new_dirs':new_dirs,'primary_reads':len(read_manifest),'operators':len(ops),'targets':len(targets),'interpose_hits':interpose_count,'receipt_lines':len(receipt),'report_json_bytes':(OUT/'COLLAB_SWEEP_1337_0THERNES.json').stat().st_size},indent=2))
