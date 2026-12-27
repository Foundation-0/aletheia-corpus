from pathlib import Path as P
import json,collections,re,ast
def load(f):return json.loads(P(f).read_text())
def safe(v):return str(v or '').replace('|','&#124;').replace('\n',' ')
def loc(path,label=None):return '['+(label or path)+'](raw/'+path+')'
def out(f,s):P(f).write_text(s+'\n')
r=load('walk.json');w='\n## A. Public traversal and author graph\n\n'
w+='The project root is vertex 0. All first-hop destinations follow. The [complete destination ledger](raw/destinations.tsv) includes every second-hop status, final URL and body digest. [Edges](raw/edges.json) retain repeated references and image alt text. A null destination on a second-level image edge denotes a resource outside the navigation walk.\n\nID | HTTP | Destination | Local copy\n---|---|---|---\n'
for x in r[:26]:
 p='walk/%04d'%x['id'];p='site.txt' if not x['id'] else p+('.png' if x.get('mime')=='image/png' else '.txt')
 w+=f"{x['id']} | {x['status']} | [{x['url'].split('://')[1]}]({x['url']}) | {loc(p) if P(p).exists() else 'status only'}\n"
w+='\n### SOP-10 public owner snapshot\n\n[Owner](https://github.com/Toolbloxindex) · [API inventory](raw/owner.json) · [README receipts](raw/authors.json). Each API row has private=false. Size is the API repository figure in KiB, not the harvested bytes. Descriptions below are metadata. The fork flag matters for attribution.\n\nRepository | Default | Fork | Language | KiB | Pushed UTC | Readme | Description\n---|---|---|---|---:|---|---|---\n'
for x,a in zip(load('owner.json'),load('authors.json')):
 if x['private'] is not False:raise ValueError()
 n=x['name'];w+=' | '.join([f"[{n}]({x['html_url']})",x['default_branch'],str(x['fork']),x['language'] or '—',str(x['size']),x['pushed_at'],loc('authors/'+n+'.txt',a['status']),safe(x['description'])])+'\n'
w+='\n### SOP-9 full tree\n\nAll files on [the pinned revision](https://github.com/Toolbloxindex/OpenStriker/tree/f6fab570c146e06c37b49d0d09423c7881f9dc4d). Directories follow from the paths. [Tree API](raw/main.json) holds modes, full OIDs and directories, [function index](raw/bodies.json) includes verbatim Python bodies and source spans.\n\nPath | Bytes | Git blob prefix | Python entry points and line numbers\n---|---:|---|---\n'
for x in load('main.json')['tree']:
 if x['type']!='blob':continue
 p=x['path'];defs=''
 if p.endswith('.py'):defs=', '.join(f'{a.name} L{a.lineno}' for a in ast.parse(P('os',p).read_text()).body if isinstance(a,(ast.FunctionDef,ast.ClassDef)))
 w+=' | '.join([loc('os/'+p,p),str(x['size']),x['sha'][:12],defs])+'\n'
w+='\n[Branch response](raw/branches.json) · [Open pulls](raw/pulls.json) · [All pulls](raw/allprs.json) · [Issues](raw/issues.json) · [Forks](raw/forks.json) · [Commit metadata](raw/commits.json) · [Tags](raw/tags.json) · [Releases](raw/releases.json).\n'
out('appA.txt',w)
def short(i):
 if i.startswith('track:'):return i.split('-')[1].upper()
 return i.split(':')[-1]
rows=collections.defaultdict(list)
w='\n## B. Interposition receipts and test assignments\n\nThe run codes S, O, B1 and B2 denote SMAT with body, OpenStriker with body and the two corresponding primitive queries. Each archive node inherits the four-part test identified below. A repeated ID indicates a repeated retrieval, not independent evidence.\n'
for title,k in zip(['S','O','B1','B2'],['smat','os','b1','b2']):
 x=load(k+'.rag.json')
 w+='\n### '+title+' · '+loc(k+'.input.txt','input')+' · '+loc(k+'.rag.json','JSON')+'\n\nPillar | Score | Matched terms by primitive | Archive nodes\n---|---:|---|---\n'
 for r0 in x['pillar_matrix']:
  ar=[short(a['node_id']) for a in r0['archive_nodes']]
  for i in ar:rows[i].append(title)
  w+=' | '.join([r0['pillar'],str(r0['score']),safe(' · '.join(m['primitive']+' ('+', '.join(' '.join(t.split()) for t in m['terms'])+')' for m in r0['matched_primitives'])) or '—',', '.join(ar) or '—'])+'\n'
 w+='\nRank | ID | RRF | PPR | Engine verdict\n---:|---|---:|---:|---\n'
 for n,h in enumerate(x['rag_hits'],1):
  i=short(h['node_id']);rows[i].append(title+'*')
  w+=' | '.join([str(n),i,h['rrf_score_q'],h['ppr_score_q'],h['gate_status']])+'\n'
groups={
'1':'S168','2':'S142 T2_andean_amazonian_nonprose','3':'S102 P106 S162','4':'S154 S204','5':'S213','6':'S226','7':'Foundation-0/aletheia S201','8':'S31 S158 S160 S147 S87 S83 S84','9':'S164 S156B S126 S189 Moissanite-Labs/holosphere','10':'S77 S67 S175D S175 S215 S42 S80 S96','11':'S21H S21D S20A S28 S37','12':'S105 S209 S152 S82 P221','13':'S89 S145 S138 Foundation-0/bayt-al-hikma P095 Foundation-0/ramanujan','14':'S169 S172'}
g={i:k for k,v in groups.items() for i in v.split()}
if set(g)!=set(rows):raise ValueError(set(g)^set(rows))
w+='\n### All 50 unique candidates\n\nAn asterisk marks a ranked retrieval. Unstarred entries are pillar archive suggestions. The source IDs expand in [the SQLite snapshot extract](raw/nodes.json). Column 3 refers to the numbered transfer tests in the body.\n\nID | Runs | Test | Full node key\n---|---|---:|---\n'
for i in load('nodes.json'):
 n=short(i);w+=' | '.join([n,', '.join(rows[n]).replace('*','\\*'),g[n],i])+'\n'
out('appB.txt',w)
w='\n## C. Primary numerical exhibits and verbatim locators\n\nEach row links to the original LaTeX. The numerical cells below preserve printed precision and order. Costs in parentheses are USD. Source grouping, annotations, macros and color conventions are retained in the linked originals. [All 12 source files containing tabulations](raw/tex-tables.json) · [108 inline math occurrences](raw/math.json) · [full PDF layout](raw/paper.txt) · [full preprint](raw/paper.pdf).\n\nTable | Original | Contents\n---|---|---\n'
for i,(f,t) in enumerate(zip(['tables/programbench','tables/swe-sweep','tables/terminal-bench','tables/ablation','tables/claim-updates','tables/smat-membership','tables/smat-context','tables/tb-exclusions','tables/programbench-75min','appendix/gromacs','appendix/smt-solver','appendix/implementation'],['ProgramBench','SWE-sweep','Terminal-Bench','Ablation','Claim changes and conflicts','Lifecycle','Board','Exclusions','75 minutes','GROMACS','SMT','Initial sizes and caps']),1):
 w+=f"{i if i!=12 else 'A.1 unnumbered'} | {loc('tex/'+f+'.tex')} | {t}\n"
w+='\n### All figures\n\nNo interpolation of unlabelled chart points. The vector PDFs preserve labels, plotted traces, uncertainty markers and diagrams.\n\nNumber | Original | Text layer\n---:|---|---\n'
for i,f in enumerate('smt-teaser smat-overview acc-cost swe-scaling organization context sol-codecs astra smt-branches acc-time team-size-repositories team-size-terminal-1 team-size-terminal-2 smt-recruitment smt-lifetimes'.split(),1):
 w+=f"{i} | {loc('tex/figures/'+f+'.pdf')} | {loc('plots/'+f+'.txt')}\n"
w+='\n### Code, benchmark and evaluation links in the paper\n\n'
us=[]
for f,n,u in load('links.json'):
 if f=='paper.html' and any(t in u for t in ['github.com','github.io','zenodo.org','programbench','swebench','swe-sweep','swe-sweep','terminalbench']) and not any(t in u for t in ['brucemiller','html_feedback']) and u not in us:
  us.append(u);w+='- ['+u.split('://')[1]+']('+u+')\n'
out('appC.txt',w)
