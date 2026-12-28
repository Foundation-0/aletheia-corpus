from pathlib import Path
import json,hashlib,csv,re
from bs4 import BeautifulSoup
d=Path('../deliverable/evidence')
date='2026-12-27'
sources=[]
def digest(f):
 return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def ref(f,scope):
 url,code,size=Path(f+'.log').read_text().split()
 if code!='200' or Path(f).stat().st_size!=int(size):raise ValueError(f)
 sources.append(dict(url=url,fetched=date,bytes=int(size),sha256=digest(f),scope=scope))
ref('mixed.pdf','Kéri, mixed covering codes. All 260 intervals on pages 1 to 3, lower-bound key on page 4. The PDF reaches length 14 and radius 4 despite the narrower description on the index page.')
ref('6-21.pdf','Kéri, uniform codes. Eleven selected intervals for q between 7 and 16. Key m.')
ref('hh.pdf','Haas, Halupczok and Schlage-Puchta (2009), Tables 5 to 14. The eleven entries agree with both endpoints in the tables of Kéri.')
ref('van.pdf','J. H. van Lint Jr and G. J. M. van Wee, Generalized bounds on binary/ternary mixed packing and covering codes. Thesis reprint, Chapter 6, Theorem 5, equation (10), printed page 105. The numerical comparison is recalculated including the longer lengths.')
ref('ker','Kéri index on the institutional mirror. The requested www.sztaki.hu address redirected to an unavailable page.')
ref('cc','Leaps in Bounds, 211 uniform cells, q from 2 to 5. No result claimed in this range. Last improvement displayed 2026-12-26.')
for f in ['2','3','4-5','qtb']:
 ref(f+'.pdf','Kéri comparison table, outside the selected parameters.')
ref('mar.pdf','Marosi, arXiv:2608.19872v3, 2 September 2026. Checked Tables 1 and 2 and section 6.4. No strict improvement to a key m lower bound in Table 2.')
ref('gp.pdf','Gijswijt and Polak, arXiv:2504.01932v2, 19 June 2026. Tables 1 to 3 cover uniform alphabets up to five symbols.')
ref('hp.pdf','Hashimoto, December 2026. Checked the lower-bound lists and the improved upper bound at K9(10,5).')
ref('hash','Hashimoto software record, version 1.0.0.')
ref('kh','Hashimoto repository, results sections 2.1 and 2.2. The three reported improvements for q above 5 are for radius 2.')
ref('genesis.pdf','Patzdorf. A smaller upper bound for K7(9,4) and an explicit acknowledgement of the prior lower bound 264.')
ref('parts.pdf','Haas, Schlage-Puchta and Quistorff. Partition matrices and the radius n minus 2 problem.')
ref('ars.pdf','Applegate, Rains and Sloane, arXiv:math/0205303. Directed coverings have a different covering condition.')
ref('flor.pdf','Florath, arXiv:2606.09600. Formal treatment of uniform covering codes.')
ref('sur.pdf','Survey from the Kéri tables, including mixed classifications.')
ref('bib.pdf','Bibliography from the Kéri tables.')
ref('notes','Leaps in Bounds search notes. Checked the shell bounds and the citations to the December preprint.')
ref('libgit','Leaps in Bounds repository landing page.')
ref('coldcase','Marosi repository landing page.')
ref('githubflor','Florath repository landing page.')
ref('bertmeta','Bertolo, Östergård and Weakley (2004). Abstract and bibliographic record only. The mixed table covers lengths at most 13 and radii at most 3, with a general lower bound for radius 1.')
ref('ostmeta','Kéri and Östergård, Bounds for Covering Codes over Large Alphabets. Bibliographic record only.')
ref('jkmeta','Janssen and Kilakos, Bounded Stable Sets. The abstract concerns graph colouring. No relevant covering-code table by this author pair was identified.')
searches=['"mixed covering codes" "lower bounds" after:2011-01-01 ternary binary excess table Kéri','"binary/ternary" "covering codes" after:2020-01-01 bounds excess binary ternary mixed tables arxiv GitHub Hamming','site:github.com "mixed covering codes" "ternary" bounds football pool','"covering codes" "lower bounds" "Marosi" Haas 2026 alphabets arXiv n-4 n-5 Keri covering codes new','"q-ary" "covering codes" 2026 December exact lower bounds new papers covering codes large radius site:arxiv.org','"Janssen" "Kilakos" Hamming "codes" lower bound football pool Janssen-Kilakos']
limits={'screen':'Searches and downloaded records only. No claim of global priority, exhaustive bibliographic coverage, acceptance by a table editor or exact minima. Upper bounds are comparison data only.','index_attempt':'https://www.sztaki.hu/~keri/codes/','response':'404 after redirection. Used the old.sztaki.hu mirror.','publisher_pages_unavailable':['https://onlinelibrary.wiley.com/doi/abs/10.1002/jcd.20008','https://research.aalto.fi/en/publications/bounds-for-covering-codes-over-large-alphabets/','https://www.sciencedirect.com/science/article/pii/0097316591900115','https://epubs.siam.org/doi/abs/10.1137/S089548019630978X']}
(d/'sources.json').write_text(json.dumps(dict(fetched=date,limits=limits,queries=searches,records=sources),indent=2,ensure_ascii=False)+'\n')
exc=set(tuple(map(int,x.split())) for x in Path('exclude.tsv').read_text().splitlines()[1:])
keys=set(tuple(map(int,x.split()[:3])) for x in (d.parent/'data/uniform.tsv').read_text().splitlines()[1:])
if len(exc)!=116 or len(keys)!=11 or exc&keys:raise ValueError('parameters')
screen=[]
for a in BeautifulSoup(Path('cc').read_text(),'html.parser').select('a.cell-link'):
 key=tuple(map(int,a['href'].split('-')[-3:]))
 v=[int(x.strip('$').replace('{,}','').replace(',','')) for x in a.stripped_strings if '$' in x]
 if key in exc:continue
 if not 1<=len(v)<=2:raise ValueError(key)
 screen.append([*key,v[0],v[-1]])
if len(screen)!=210 or any(tuple(row[:3]) in keys for row in screen):raise ValueError('Leaps')
(d/'leaps.tsv').write_text('q\tn\tR\tlower\tupper\n'+''.join('\t'.join(map(str,x))+'\n' for x in screen))
notes={'excluded_uniform_triples':116,'exclusion_digest_sha256':digest('exclude.tsv'),'digest_format':'ASCII header q, n, R separated by tabs. Triples in increasing lexicographic order. LF after every row.','selected_uniform':len(keys),'shared_uniform':len(keys&exc),'selected_mixed':53,'mixed_domain':'Every mixed entry has at least one ternary and one binary coordinate. These are disjoint from all uniform entries.','leaps_table_cells':211,'leaps_omitted_by_exclusion':1,'leaps_stored_after_exclusion':210,'selected_from_leaps':0}
expected='q\tn\tR\n'+''.join('\t'.join(map(str,x))+'\n' for x in sorted(exc))
if expected!=Path('exclude.tsv').read_text():raise ValueError('digest format')
(d/'scope.json').write_text(json.dumps(notes,indent=2)+'\n')

