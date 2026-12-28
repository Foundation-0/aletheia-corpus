from extra import *
import subprocess
known=seed()|extra
edges={}
def valid(u):
 return u.startswith(('https://','http://')) and not re.search(r'''[ <>"\\]|[?&](token|action|login|signout|session)=|/logout''',u)
def scan(u):
 d=parse(u)
 if d['status']!=200 or not u.startswith(root) or u in (root,root+'index.html'):return set()
 if d['mime']=='text/html':
  return links(path(u).read_text(errors='replace'),d['final'])
 if d['mime']=='application/pdf':
  out=subprocess.run(['pdfinfo','-url',str(path(u))],capture_output=True).stdout.decode(errors='replace')
  return {clean(x) for x in re.findall(r'https?://[^\s]+',out)}
 return set()
all_urls=set(known)
todo=set(known)
while todo:
 out=set()
 for u in sorted(todo):
  children=sorted(x for x in scan(u) if valid(x))
  if children:edges[u]=children
  out.update(children)
 todo=out-all_urls
 print('open',len(todo),sorted(todo)[:8],flush=True)
 if todo:
  todo=list(todo);random.Random(14).shuffle(todo)
  crawl(todo,4)
  all_urls.update(todo)
Path('allurls.json').write_text(json.dumps(sorted(all_urls)))
Path('edges.json').write_text(json.dumps(edges))
print('total',len(all_urls))
