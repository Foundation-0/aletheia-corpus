from inspect_tex import *
from extra import extra
output=Path('../deliverable/data/portal')
urls=json.loads(Path('allurls.json').read_text())
direct=links(s,base)
archive_links=links(shared,archive)
child=set(json.loads(Path('links2.json').read_text()))
citations=set(json.loads(Path('citations.json').read_text()))
with open(output/'links.jsonl','w') as f:
 for u in urls:
  r=parse(u)
  r['via']=[name for name,li in [('directory',direct),('reader',archive_links),('child',child),('tex',citations)] if u in li] or ['supporting']
  if r['final']==r['url']: del r['final']
  f.write(json.dumps(r,ensure_ascii=False,separators=(',',':'))+'\n')
titles=[html.unescape(x) for x in re.findall(r'<span class="entry-title">([^<]+)</span>',s)]
notes=Path('notes').read_text().splitlines()
public=set(urls)
def hashof(b):return hashlib.sha256(b).hexdigest()
def coordinate(S,start,end,kind,formulas):
 b=S[start:end]
 rec={'type':kind,'start':start,'end':end,'sha256':hashof(b),'expressions':[]}
 if formulas:
  text=re.sub(r'(?<!\\)%[^\n]*','',b.decode())
  for hit in re.finditer(r'(?<!\\)\$(.+?)(?<!\\)\$|\\\((.+?)\\\)|\\\[(.+?)\\\]|\\begin\{(align\*?|equation\*?|gather\*?)\}(.*?)\\end\{\4\}',text,re.S):
   expr=next(t for t in [hit[1],hit[2],hit[3],hit[5]] if t)
   expr=' '.join(re.sub(r'\\label\{[^}]*\}','',expr).split())
   # Retain symbolic strings. Text-heavy conditions stay in the exact source range.
   if len(expr)>1800 or re.search(r'(?:\w{2,}\s+){5}|https?://|/home/',expr): continue
   if expr and expr not in rec['expressions']:rec['expressions'].append(expr)
 return rec
def segments(raw,kind,key):
 if kind=='html':
  i=re.search(rb'<section[^>]*\bid="'+key.encode()+rb'"',raw).start()
  return [coordinate(raw,i,raw.index(b'</section>',i)+10,'reader section',False)]
 if kind=='pdf':
  matches=list(re.finditer(rb'^\s*(?:Theorem|Proposition|Corollary) [\d.]+(?: \([^\n]+?\))?:',raw,re.M))
  return [coordinate(raw,mt.start(),min(end for end in [raw.find(b'\nProof',mt.end()),raw.find(b'\n\n\n',mt.end()),len(raw)] if end>mt.end()),'PDF statement',False) for mt in matches] or [coordinate(raw,0,raw.find(b'\x0c') if b'\x0c' in raw else len(raw),'PDF opening',False)]
 begin=raw.index(b'\\begin{document}')
 block=re.compile(rb'\\begin\{(theorem|corollary|proposition)\}(.*?)\\end\{\1\}',re.S)
 spans=[coordinate(raw,a.start(),a.end(),a[1].decode(),True) for a in block.finditer(raw,begin)]
 if not spans:
  markers=list(re.finditer(rb'\\textbf\{(?:Theorem|Proposition)\b[^}]*\}',raw))
  for a in markers:
   end=re.search(rb'\n\s*\n|\\(?:hd|section|textbf|begin\{proof\})',raw[a.end():])
   if end and end.start()>0:spans.append(coordinate(raw,a.start(),a.end()+end.start(),'labelled statement',True))
  first=re.search(rb'\\begin\{abstract\}(.*?)\\end\{abstract\}',raw,re.S)
  if first:spans.insert(0,coordinate(raw,first.start(),first.end(),'abstract',True))
 if not spans:
  spans.append(coordinate(raw,begin,raw.index(b'\\end{document}'),'body',True))
 return spans
def lean_inventory(sourceurls):
 total=0
 for link in set(sourceurls):
  p=path(link)
  if p.exists() and is_zipfile(p):
   with ZipFile(p) as z:
    total+=sum(x.endswith('.lean') and '.lake/' not in x and not x.startswith('__MACOSX') for x in z.namelist())
  elif urlparse(link).path.endswith('.lean'):total+=1
 return total
with open(output/'catalog.jsonl','w') as f:
 for i,(sf,uri,desc,flags) in enumerate(m.rows,1):
  key=uri.strip('/').split('/')[-1]
  section=sec(key)
  attr=sect[key]
  route=clean(uri)
  paper,src=files(key)
  capsule=notes[i-1].split(' ',1)
  op,summary=capsule[1].split(' | ')
  all_links=links(section,archive)
  if key in docs:
   source,member=docs[key]
   kind='tex'
   raw=Path('tex',key+'.tex').read_bytes()
   all_links.update(clean(x.replace('\\_','_').replace('\\%','%').replace('\\&','&').replace('\\#','#')) for x in re.findall(r'\\(?:href|url)\{(https?://[^}]+)\}',raw.decode()))
  elif paper:
   source,member=paper[0],''
   kind='pdf'
   raw=Path(key+'.txt').read_bytes()
  else:
   source,member=archive,''
   kind='html'
   raw=shared.encode()
  assert source in public and route in public and len(paper)<=2 and all(u in public for u in paper)
  if not int(capsule[0])==i:raise ValueError(key)
  statements=segments(raw,kind,key)
  row=dict(index=i,key=key,field=sf,title=titles[i-1],route=route,operator=op,result=summary,
            portal_status=attr['lean-status'],directory_lean='data-lean' in flags,
            source_lean_files=lean_inventory(src),paper=paper,
            links=sorted(all_links & public),source=source,member=member,kind=kind,
            text_sha256=hashof(raw),text_size=len(raw),statements=statements)
  f.write(json.dumps(row,ensure_ascii=False,separators=(',',':'))+'\n')
