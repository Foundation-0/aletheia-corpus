import json,html.parser,urllib.parse as url,subprocess as sp,hashlib,re,concurrent.futures as futures,os,time
from pathlib import Path as P
root='https://www.tomdco.com/projects/openstriker'
class Page(html.parser.HTMLParser):
 def __init__(self,b,u):
  super().__init__(); self.block=0; self.links=[];self.txt=[];self.base=u
  self.feed(b.decode(errors='replace'));self.close()
 def handle_starttag(self,t,a):
  a=dict(a)
  if t in ['script','style']:self.block+=1
  if self.block:return
  if t in ['br','li','p','section','div','tr','h1','h2','h3','h4','td','article','figcaption']: self.txt.append('\n')
  if t in ['a','area','iframe','img','video','source']:
   v=a.get('href' if t in ['a','area'] else 'src','')
   if v:self.links.append([t,url.urldefrag(url.urljoin(self.base,v))[0],a.get('alt')])
 def handle_endtag(self,t):
  if t in ['script','style']:self.block-=1
 def handle_data(self,s):
  if not self.block:self.txt.append(s)
 def save(self,p):
  p.write_text('\n'.join(x.strip() for x in ''.join(self.txt).splitlines() if x.strip()))
def parse(b,u,p):
 h=Page(b,u);h.save(p);return h.links
def fetch(item):
 i,u,d=item; p=P('walk/%04d'%i);r=dict(id=i,depth=d,url=u)
 a=url.urlparse(u)
 if a.scheme not in ('https','http') or not a.hostname or '.' not in a.hostname or a.username or re.search(r'/(login|logout|signup|signin|register|auth|account|users/sign_in|session|join|oauth|sign-in)(/|\?|$)',u,re.I):return dict(r,status='non-public/action/scheme')
 try:
  if not p.with_suffix('.stat').exists():
   run=sp.run(['curl','-g','-SsL','--proto','=https,http','--max-redirs','4','--max-filesize','6000000','--connect-timeout','6','--max-time','18','-w','%{response_code}\t%{content_type}\t%{url_effective}','-o',str(p),'--',u],capture_output=True)
   if run.returncode:return dict(r,status='curl '+str(run.returncode),detail=run.stderr.decode()[:100])
   p.with_suffix('.stat').write_bytes(run.stdout)
  s,c,final=p.with_suffix('.stat').read_text().split('\t')
  b=p.read_bytes(); r.update(status=s,mime=c,final=final,bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
  if 'html' in c or b.lstrip()[:14].lower().startswith(b'<!doctype html'):
   if re.search(rb'<title[^>]*>\s*(?:Just a moment|captcha|Access denied|Sign In|Sign in to|Attention Required)',b,re.I):r['challenge']=True
   else:r['links']=parse(b,final,p.with_suffix('.txt'))
  elif 'pdf' in c:sp.run(['pdftotext','-layout',str(p),str(p.with_suffix('.txt'))],capture_output=True)
  elif not ('image' in c or 'text' in c or 'json' in c):p.unlink()
 except Exception as e:r['error']=str(e)
 return r
if __name__=='__main__':
 P('walk').mkdir(exist_ok=True)
 r=[dict(id=0,url=root,status='200',depth=0,links=parse(P('site.html').read_bytes(),root,P('site.txt')))]
 seen={root}
 for d in [1,2]:
  q=[]
  for row in r:
   if row['depth']!=d-1 or row['status']!='200':continue
   for t,u,alt in row.get('links',[]):
    if d>1 and t not in ['a','area','iframe']:continue
    if u in seen:continue
    seen.add(u);q.append((len(seen)-1,u,d))
  print(d,len(q),flush=True)
  with futures.ThreadPoolExecutor(6) as e:
   for a in e.map(fetch,q):
    r.append(a)
    if len(r)%25==0:print(len(r),flush=True)
  P('walk.json').write_text(json.dumps(r,indent=1,ensure_ascii=False))
