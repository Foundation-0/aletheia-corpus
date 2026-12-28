from meta import *
from zipfile import ZipFile,is_zipfile

def sec(k):
 i=re.search(r'<section[^>]*\bid="'+re.escape(k)+'"',shared).start()
 return shared[i:shared.index('</section>',i)+10]

def files(k):
 a=sect[k]
 s=sec(k)
 urls=links(s,archive)
 p=[clean(a['pdf'])] if 'pdf' in a else sorted(x for x in urls if x.startswith(root) and '.pdf' in x)
 src=[clean(a['source'])] if 'source' in a else sorted(x for x in urls if x.startswith(root) and any(t in x for t in ('.zip','.tex')))
 return p,src

def document(k):
 p,src=files(k)
 for u in src:
  t=path(u)
  if not t.exists():continue
  if is_zipfile(t):
   z=ZipFile(t)
   candidates=[x for x in z.namelist() if x.endswith('.tex') and not x.startswith('__MACOSX')]
   if candidates:
    name=max(candidates,key=lambda x:(b'\\begin{document}' in z.read(x), k in Path(x).name, z.getinfo(x).file_size))
    return u,name,z.read(name).decode(errors='replace')
  if u.endswith('.tex'):return u,'',t.read_text(errors='replace')
 try:
  z=ZipFile('sources.zip')
  candidates=[x for x in z.namelist() if x.startswith('papers/'+k+'/') and x.endswith('.tex')]
  if candidates:
    name=max(candidates,key=lambda x:z.getinfo(x).file_size)
    return root+'manuscripts/sources/reading-editions-2026-12-07.zip', name,z.read(name).decode(errors='replace')
 except: pass
 return None,None,None

if __name__=='__main__':
 srcs={}; references=set(); (Path('tex')).mkdir(exist_ok=True)
 for k in sect:
  u,name,content=document(k)
  if content:
   srcs[k]=[u,name]
   Path('tex',k+'.tex').write_text(content)
   references.update(u.replace('\\_','_').replace('\\%','%').replace('\\&','&').replace('\\#','#') for u in re.findall(r'\\(?:href|url)\{(https?://[^}]+)\}',content))
  else:print('missing',k,files(k))
 links2=set()
 for u in seed():
  data=parse(u)
  if data.get('mime')=='text/html' and u.startswith(root) and u not in [root,archive]:
   links2.update(links(path(u).read_text(errors='replace'),data['final']))
 links2-=seed()
 print('linked from child pages',len(links2),collections.Counter(urlparse(u).netloc for u in links2).most_common(20))
 print('sources',len(srcs),'cited',len(references),len({clean(u) for u in references}-seed()),collections.Counter(urlparse(u).netloc for u in references).most_common(20))
 Path('srcs.json').write_text(json.dumps(srcs))
 Path('citations.json').write_text(json.dumps(sorted({clean(u) for u in references}-seed())))
 Path('links2.json').write_text(json.dumps(sorted(links2)))
