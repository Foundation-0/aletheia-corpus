import requests,json,collections,hashlib
p={}
for o in ['baselabs','baseten']:
 p[o]={}
 for t in ['models','datasets','spaces','collections']:
  u=f'https://huggingface.co/api/{t}?'+('owner' if t=='collections' else 'author')+'='+o
  l=p[o][t]=[]
  while u:
   r=requests.get(u);r.raise_for_status()
   l.extend(x.get('id',x.get('slug')) for x in r.json());u=r.links.get('next',{}).get('url')
  print(o,t,len(l),l[:4])
json.dump(p,open('portfolio.json','w'),indent=2)
d=json.load(open('nibbling-environments.json'))
a=[x['rfilename'] for x in d['siblings'] if x['rfilename'].endswith('.tar.gz')]
c=collections.Counter('/'.join(x.split('/')[:-2]) for x in a)
bad=[x for x in a if hashlib.sha256(x.split('/')[-1][:-7].encode()).hexdigest()[:2]!=x.split('/')[-2]]
print(c,len(bad),bad[:2])
r=requests.get('https://datasets-server.huggingface.co/splits?dataset=baselabs/nibbling-environments')
json.dump(dict(counts=c,distinct=len(set(a)),bucket_errors=len(bad),metadata_samples=[next(x for x in a if x.startswith(k+'/')) for k in c],splits=[r.status_code,r.text[:400]]),open('audit.json','w'),indent=2)
