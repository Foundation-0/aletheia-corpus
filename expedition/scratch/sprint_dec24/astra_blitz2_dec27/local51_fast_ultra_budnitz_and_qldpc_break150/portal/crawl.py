import json, re, concurrent.futures, time, requests, hashlib, collections, html, os,sys,threading,socket,ipaddress
from pathlib import Path
from urllib.parse import urlparse,urljoin,urldefrag
from html.parser import HTMLParser
root='https://jacobbudnitz.com/'
base=root+'mathematics'
archive=root+'math-proof.html'
cache=Path('cache')
cache.mkdir(exist_ok=True)
def fid(u):return hashlib.sha256(u.encode()).hexdigest()[:24]
def path(u):return cache/fid(u)
def stat(u):return cache/(fid(u)+'.json')
def parse(u):
 if stat(u).exists():return json.loads(stat(u).read_text())
 return {}
def clean(u,b=archive):
 u=urldefrag(urljoin(b,u.strip()))[0]
 if u.startswith(root+'mathematics') and '?' not in u and '.' not in u[len(root):]:u=u.rstrip('/')+'/'
 return u
def links(s,b):
 return {clean(html.unescape(x),b) for x in re.findall(r'(?:href|data-(?:pdf|source|lean-download))="([^"]+)"',s) if not x.startswith(('#','mailto:','tel:','javascript:'))}
def seed():
 return links(Path('main.html').read_text(),base)|links(Path('shared.html').read_text(),archive)|{base, archive,root+'math-proof-route.js?v=math-routes-2',root+'math-proof.js?v=8c2c0599a9a0'}
local=threading.local()
def save(u,c,status,final,ctype='text/html',error=None):
 if c:path(u).write_bytes(c)
 rec={'url':u,'final':final,'status':status,'mime':ctype.split(';')[0],'size':len(c),'sha256':hashlib.sha256(c).hexdigest() if c else ''}
 if error:rec['error']=error
 stat(u).write_text(json.dumps(rec,ensure_ascii=False))
 return status
def fetch(u):
 if stat(u).exists() and ('retry' not in sys.argv or parse(u)['status'] in [200,401,403,404,429]):return parse(u)['status']
 if not hasattr(local,'s'):
  local.s=requests.Session()
  local.s.headers['User-Agent']='MathArchiveReview/1.0 (reference verification; public files only)'
 try:
  t=u
  for i in range(6):
   d=urlparse(t)
   if d.scheme not in ['https','http'] or d.username or d.port not in (None,80,443):return save(u,b'',0,t,error='unsupported')
   if d.hostname!='jacobbudnitz.com':
    if any(not ipaddress.ip_address(x[4][0]).is_global for x in socket.getaddrinfo(d.hostname,None)):return save(u,b'',0,t,error='private host')
   with local.s.get(t,allow_redirects=False,timeout=(7,16),stream=True) as r:
    if r.is_redirect:
     t=urljoin(t,r.headers['location'])
     continue
    c=bytearray()
    for chunk in r.iter_content(1024*128):
     c.extend(chunk)
     if len(c)>120*1024*1024:return save(u,b'',0,t,error='oversize')
    return save(u,c,r.status_code,t,r.headers.get('Content-Type',''))
  return save(u,b'',0,t,error='redirect limit')
 except Exception as e:
  return save(u,b'',0,u,error=type(e).__name__)
def crawl(urls,n=6):
 print(len(urls),flush=True)
 counts=collections.Counter()
 with concurrent.futures.ThreadPoolExecutor(max_workers=n) as ex:
  for i,s in enumerate(concurrent.futures.as_completed([ex.submit(fetch,u) for u in urls])):
   counts[s.result()]+=1
   if i%100==99:print(i+1,counts,flush=True)
 print(counts,flush=True)
if __name__=='__main__':
 save(base,Path('main.html').read_bytes(),200,base+'/')
 save(archive,Path('shared.html').read_bytes(),200,archive)
 l=sorted(seed())
 if 'external' in sys.argv:
  import random
  random.Random(0).shuffle(l)
  crawl([u for u in l if not u.startswith(root)],4)
 else:crawl(sorted([u for u in l if u.startswith(root)],key=lambda x:('sources' not in x,'.pdf' not in x)))
