from stage import *
import re,hashlib
sources={}
def add(key,title,url,file=None):
 v=sources[key]=dict(title=title,url=url)
 if file:v['retrieved_sha256']=hashlib.sha256((Path('refs')/file).read_bytes()).hexdigest()
add('J','Shehadeh, Kingsford and Kschischang, Journal of Combinatorial Designs 34 (2026), Table 1','https://doi.org/10.1002/jcd.22009')
add('P','Preprint, Table I on page 3','https://arxiv.org/pdf/2502.19517v2','paper.pdf')
add('D','Ten upper bounds for difference triangle sets, Table 1 and Section 2','https://aixiv.online/pdf/2612.07819','dec.pdf')
add('V','BeatArXiv, Best Verified field for each difference triangle set entry','https://beatarxiv.org/','latest')
add('S','Shearer, Difference Triangle Set Constructions (2008), Tables 1, 2, 6, 7 and 8','https://web.archive.org/web/20240309100630id_/https://dominoweb.draco.res.ibm.com/reports/rc24623.pdf','rep1')
add('U','Shearer, upper bounds, Tables 1a and 1b, updated 2 July 2004','https://web.archive.org/web/20150905121606/http://www.research.ibm.com/people/s/shearer/dtsub.html','newer')
add('L','Shearer, lower bounds, Tables 1a and 1b, updated 17 May 2004','https://web.archive.org/web/20110629185858/http://www.research.ibm.com/people/s/shearer/dtslb.html','ibmt')
add('O','Shearer, known optima, including (2,9) and the nine-mark ruler','https://web.archive.org/web/20110629190047/http://www.research.ibm.com/people/s/shearer/dtsopt.html','ibmold')
add('K','Koubi and Shalaby (2008), Figure 1 and appendix','https://combinatorialpress.com/article/jcmcc/Volume%20066/vol-066-paper%2024.pdf','koubi.pdf')
add("A","Posted update for twelve eight-mark rulers","https://github.com/beatarxiv/beatarxiv/pull/194")
add('C','Chee and Colbourn, Constructions for Difference Triangle Sets, Table I','https://arxiv.org/pdf/0712.2553','chee.pdf')
add('T','Orden, A structured search for (n,4) difference triangle sets, discussion of table coverage','https://aixiv.online/pdf/2612.01072','orden.pdf')
def archived(f):
 a={}
 for t in Path('refs',f).read_text().split('<table>')[1:]:
  for line in t.split('</table>')[0].split('<tr>'):
   row=' '.join(re.sub('<[^>]*>','',line).split()).split()
   if row and row[0] in ['5','6','7','8','9']:
    k=int(row[0]);ns=[int(x)for x in row[1:]if x.isdigit()]
    if len(ns)not in [8,7]:raise ValueError(row)
    for n,m in enumerate(ns,1 if len(ns)==8 else 9):a[n,k]=m
 return a
def parse_live():
 vals={}
 for item in Path('refs/latest').read_text().split('<article')[1:]:
  t=re.search('id="paper-difference-triangle-set-n([0-9]+)-k([0-9]+)"',item)
  if t: vals[tuple(map(int,t.groups()))]=int(re.search(r'Best Verified\s+(\d+)',re.sub('<.*?>',' ',item.split('bound-strip')[1].split('\n')[0])).group(1))
 if live!=vals:raise ValueError(vals)
parse_live()
u=archived('newer');l=archived('ibmt')
ks={(10,5):165,(12,5):198,(9,6):225,(12,6):305,(5,8):244,(6,8):294,(5,9):319}
ks.update({(n,7):x for n,x in enumerate([251,287,323,363,400,435,474],7)})
s=report|{(6,5):95,(6,6):145,(6,7):210,(5,7):171,(8,5):129,(8,6):197,(8,7):282,(10,5):164,(10,6):248,(10,7):352,(9,5):146,(9,6):222,(9,7):318,(11,5):181,(13,5):214,(13,6):324,(13,7):464,(12,6):299,(12,7):431,(14,5):231,(14,6):352,(14,7):499,(15,5):250,(15,6):374,(12,5):197,(7,5):113,(7,6):171,(7,7):251}
def table(n,k):
 if k==8 and n in (11,12,13,14) or k==9 and n>=10:return 6
 if (n,k) in {(3,8),(3,9),(4,9),(6,6),(6,7),(5,7),(6,5)}:return 7
 return 8
cells=[]
for k,lo,hi in [(5,10,25),(6,6,20),(7,6,20),(8,3,15),(9,2,12)]:
 for n in range(lo,hi+1):
  key=(n,k)
  entries={name:t[key] for name,t in [('U',u),('K',ks),('S',s),('J',journal),('P',journal),('D',dec),('V',live)] if key in t}
  value=min(entries.values(),default=None)
  it=dict(n=n,k=k,upper=entries,best_located=value,earlier_local=sibling.get(key),archived_lower=l.get(key))
  if key in s:it['S_table']=table(n,k)
  cells.append(it)
families=json.loads(Path('results.json').read_text())
for r in families:
 n,k,m=[r[x]for x in ('n','k','scope')]
 cell=next(x for x in cells if (x['n'],x['k'])==(n,k))
 if r['source_bound']!=cell['best_located'] or (r['source_bound'] and m>=r['source_bound'])or(r['earlier_local'] and m>=r['earlier_local']):raise ValueError(r)
 r['length_2m_plus_1']=2*m+1
 r['comparison']='extension' if n>15 else 'improvement'
snap=dict(date='2026-12-27',verified_list_time_utc='21:55:00',notation='k counts gaps. Each row has k+1 marks. Missing keys supply no comparison. Earlier local values come from a separate unpublished enumeration.',coverage='Upper entries are selected reported bounds, not an exhaustive bibliography. The lower column is historical. The verified list covered 15 cells, four outside the requested ranges. No standalone live tables attributed to Koukouvinos, Kravitz or Ling were located.',sources=sources,verified=[dict(n=n,k=k,scope=v)for (n,k),v in sorted(live.items())],earlier_local=[dict(n=n,k=k,scope=v)for(n,k),v in sorted(sibling.items())],cells=cells,families=families)
Path('deliverable/sources.json').write_text(json.dumps(snap,indent=2)+'\n')
