import json,os,re,subprocess,hashlib,resource,socket,ipaddress
from pathlib import Path
from urllib.parse import urlsplit,urljoin,urldefrag,quote,unquote
from html.parser import HTMLParser
from collections import Counter
u=os.environ['U']; root=f'https://{u}.github.io/cortex-artificial-cognition/index.html'
repo=f'https://github.com/{u}/cortex-artificial-cognition'
c=Path(os.environ['C']); loc=c/'cortex-artificial-cognition'; store=c/'pages';store.mkdir(exist_ok=True)
todo={root:0}; nodes={};edges=[];extra=[];out=[]
class Links(HTMLParser):
 def __init__(self,article=False):
  super().__init__();self.article=article;self.active=False;self.links=[]
 def handle_starttag(self,t,attrs):
  if t=='article':self.active=True
  if self.article and not self.active:return
  for a,v in attrs:
   if a in ('href','src') and v and not v.startswith(('#','data:')):self.links.append((self.getpos()[0],v))
 def handle_endtag(self,t):
  if t=='article':self.active=False
def fetch(url,node,redir=0):
 x=urlsplit(url)
 if redir>4 or x.scheme!='https' or x.username or x.port not in (443,None) or not x.hostname or any(not ipaddress.ip_address(a[4][0]).is_global for a in socket.getaddrinfo(x.hostname,443)):raise ValueError('non-public or redirect limit')
 name=hashlib.sha256(url.encode()).hexdigest()
 tmp=store/name;meta=store/(name+'.meta')
 if not meta.exists():
  r=subprocess.run(['curl','-q','-sS','--max-filesize','7500000','--max-time','22','--retry','1','-o',str(tmp),'-w','%{http_code}\n%{content_type}\n%{redirect_url}',url],capture_output=True)
  if r.returncode:raise ValueError('curl '+str(r.returncode))
  meta.write_bytes(r.stdout)
 status,typ,to=meta.read_text().split('\n',2)
 if to:
  node.setdefault('redirects',[]).append(to);return fetch(to,node,redir+1)
 node.update(http=int(status),type=typ.split(';')[0])
 if status!='200':raise ValueError(status)
 return tmp.read_bytes()
def inspect(url,d,n):
 suffix=urlsplit(url).path.lower()
 links=[]
 if url==repo or url.startswith(repo+'/tree/main') or url.startswith(repo+'/blob/main/'):
  rel=unquote(url[len(repo):].removeprefix('/tree/main').removeprefix('/blob/main').strip('/'))
  f=(loc/rel).resolve()
  if not f.is_relative_to(loc):raise ValueError('path')
  n['via']='HTTPS git '+(loc/'.snapshot').read_text().strip()
  if f.is_dir():
   names={z.split('\t',1)[1].strip() for z in (loc/'.tree').read_text().splitlines() if '\t' in z}
   prefix=rel+'/' if rel else ''
   for sub in sorted({z[len(prefix):].split('/')[0] for z in names if z.startswith(prefix)}):
    filename=prefix+sub; kind='blob' if filename in names else 'tree'
    links.append((0,repo+'/'+kind+'/main/'+quote(filename)))
   n['type']='git tree';n['ok']=True;return links
  if f.is_file():b=f.read_bytes();n['type']='git blob'
  else: b=fetch(url,n)
 else:
  b=fetch(url,n)
  if url.startswith("https://github.com/") and "/blob/" in url and suffix.endswith((".md",".json",".js",".pdf")):
   raw=url.replace("github.com/","raw.githubusercontent.com/").replace("/blob/","/")
   n["via"]=raw
   b=fetch(raw,n)
  if url.startswith(root.rsplit('/',1)[0]+'/'):
   f=loc/'docs'/unquote(urlsplit(url).path.split('/cortex-artificial-cognition/')[-1])
   n['matches_clone']=f.is_file() and f.read_bytes()==b
 n.update(ok=True,bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
 if b.startswith(b'%PDF'):
  z=subprocess.run(['pdftotext','-layout','-','-'],input=b,capture_output=True)
  n['pdftotext_rc']=z.returncode;b=z.stdout;n['text_bytes']=len(b)
  (store/Path(suffix).with_suffix('.txt').name).write_bytes(b)
 s=b.decode('utf8','replace')
 html='html' in n['type'] or suffix.endswith(('.html','.htm'))
 if html:
  p=Links(urlsplit(url).hostname in ['github.com','huggingface.co','x.com']);p.feed(s);links=p.links
  if '<title>' in s:n['title']=s.split('<title>')[1].split('</title>')[0].strip()[:160]
  if 'just a moment...' in n.get('title','').lower():n.update(ok=False,error='challenge');return []
 if suffix.endswith('.json') and not html:
  try:
   data=json.loads(s);n['keys_or_length']=list(data)[:35] if isinstance(data,dict) else len(data)
  except Exception as e:n['error']=str(e)
 if (not html and not suffix.endswith(('.py','.toml','.txt'))) or url.startswith(root.rsplit('/',1)[0]):
  for i,line in enumerate(s.splitlines(),1):
   if suffix.endswith(".css") and "@import" in line:
    links.extend((i,v) for v in re.findall(r"""https://[^\s)'"]+""",line))
   for v in re.findall(r"""(?:url\(|@import\s+(?!url)|fetch\(|\]\(|(?:from|import)\s+)['"]?([^\s'")<>]+)|['"]([^\s'"]+\.(?:js|mjs|json|html|css|md|pdf))['"]""",line):
    k=v[0] or v[1]
    if suffix.endswith('.json') or (not (suffix.endswith(".css") and k.startswith("https://")) and not re.search(r'(?i)\.(?:html?|js|mjs|css|md|json|tex|pdf|py)(?:[?#]|$)',k)):continue
    if k.startswith(('data:', '#','//')):continue
    if url.endswith('/progress.html') and k.startswith('data/'):k=repo+'/blob/main/'+k
    links.append((i,k))
   if not html and not suffix.endswith('.css'):
    for v in re.findall(r"""https://[^\s<>()"'\\\]{}]+""",line):
     links.append((i,v.rstrip('.,;:')))
 return links
for d in range(4):
 for url in [v for v in todo if todo[v]==d]:
  n=nodes[url]=dict(depth=d,ok=False)
  try: links=inspect(url,d,n)
  except Exception as e:n['error']=str(e);continue
  seen=set()
  for line,v in links:
   if not v.strip() or v.startswith(('#','javascript:','data:','mailto:')):continue
   try:
    dest=urldefrag(urljoin(url,v.strip()))[0].removesuffix('.git')
    if dest==root.rsplit('/',1)[0]+'/':dest=root
    if dest in seen:continue
    seen.add(dest);x=urlsplit(dest)
    if x.scheme!='https' or not x.hostname or '.' not in x.hostname or 'format=jpg' in x.query or any(k in dest for k in ('{','}',' ','<','>','`')) or re.search(r'(?i)\.(png|jpe?g|svg|gif|mp[34]|web[mp]|ico|pt|ctx|safetensors|zip|ttf|woff2?|cmd|ps1|vbs|sh|lock)$',x.path) or (dest.startswith(repo+'/blob/') and not re.search(r'\.(?:html?|json|md|pdf|css|m?js|py|tex|toml|txt)$',x.path)):
     out.append([url,line,dest,'type/scheme']);continue
    if d==3 and dest not in todo:out.append([url,line,dest,'depth']);continue
    if dest not in todo:todo[dest]=d+1
    (edges if todo[dest]>d else extra).append([url,line,dest])
   except ValueError:pass
 print(d,len(nodes),len(todo),Counter(urlsplit(k).hostname for k in todo).most_common(10),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
 Path('LINK_DAG.json').write_text(json.dumps(dict(root=root,scope='BFS public HTTPS, project content links, progress data strings resolved from project root, article links on GitHub/HF/X (no platform chrome), git tree at source, static extraction, line 0 = tree entry; [from,line,to]; dedup per parent after fragment removal',nodes=nodes,edges=edges,cross_or_back=extra,boundary=out),indent=2)+'\n')
