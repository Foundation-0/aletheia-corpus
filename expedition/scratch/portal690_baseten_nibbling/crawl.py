import requests,bs4,json,re,subprocess,concurrent.futures as cf
from urllib.parse import urljoin,urldefrag
roots=['https://labs.baseten.co/articles/nibbling-open-source-post-training','https://huggingface.co/baselabs/nibbling','https://huggingface.co/datasets/baselabs/nibbling-environments']
def get(u):
 try:
  if u in roots and __import__('os').path.exists('/tmp/p690'+['','nibbling','nibbling-environments'][roots.index(u)]+'.html'):b=open('/tmp/p690'+['','nibbling','nibbling-environments'][roots.index(u)]+'.html','rb').read();status=200;v=u
  else:
   r=requests.get(u,timeout=18);status=r.status_code;v=r.url;b=r.content
   if status!=200:return status,v,[]
  if b.startswith(b'%PDF'):
   links=re.findall(r'https?://[^\s]+',subprocess.run(['pdfinfo','-url','-'],input=b,capture_output=True).stdout.decode())
  elif b.startswith(b'\x89PNG'):links=[]
  else:
   s=bs4.BeautifulSoup(b,'html.parser')
   a=max(s.select('.model-card-content,.dataset-card-content,.hf-sanitized'),key=lambda t:len(t.text),default=None) if 'huggingface.co/' in u else None
   a=a or (s.article if u==roots[0] else s)
   links=[urljoin(v,x['href']) for x in a.select('a[href]') if not x['href'].startswith('#')]
   if u in roots[1:]:open('card'+str(roots.index(u))+'.txt','w').write(a.get_text(' ',strip=True))
  return status,v,sorted(set(x for x in links if x.startswith(('https://','http://'))))
 except Exception as e:return str(e),u,[]
nodes=dict.fromkeys(roots,0); edges=[];back=[];fetch={}
for i in range(2):
 urls=[u for u in nodes if nodes[u]==i]
 with cf.ThreadPoolExecutor(10) as ex:
  for u,(status,v,L) in zip(urls,ex.map(get,urls)):
   fetch[u]=[status,v,len(L)]
   for x in L:
    w=urldefrag(x)[0];nodes.setdefault(w,i+1)
    (edges if nodes[w]>i else back).append([u,w,x])
json.dump(dict(nodes=nodes,edges=edges,cross_or_back=back,fetch=fetch),open('link_dag.json','w'),indent=1)
