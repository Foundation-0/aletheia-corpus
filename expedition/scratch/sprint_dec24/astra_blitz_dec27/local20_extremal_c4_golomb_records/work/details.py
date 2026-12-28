import json, urllib.request, re, sys
for num in sys.argv[1:]:
 try:
  f=json.load(urllib.request.urlopen('https://zenodo.org/api/records/'+num,timeout=40))
  d=re.sub('<[^>]+>', ' ', f['metadata']['description'])
  print(num,f['metadata']['title'], len(d),flush=True)
  print('\n'.join([d[max(0,m.start()-300):m.end()+420] for m in list(re.finditer('girth',d,re.I))[:5]]) or d[:500],flush=True)
  print([(x['key'],x['size']) for x in f['files']][:12],flush=True)
 except Exception as e:print(e,flush=True)
