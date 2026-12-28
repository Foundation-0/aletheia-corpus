import json,urllib.parse,urllib.request
for q in ['"girth 5"','"girth five"','"girth at least 5"','"extremal graphs" AND "girth"','"Goedgebeur" AND "Jooken" AND "Joret" AND "girth"']:
 u='https://zenodo.org/api/records?'+urllib.parse.urlencode(dict(q=q,size=50),quote_via=urllib.parse.quote)
 try:
  with urllib.request.urlopen(u,timeout=45) as r:
   t=json.load(r)['hits']
   print(q,t['total'],flush=True)
   for x in t['hits'][:30]: print(x['id'],x['metadata']['title'][:140],flush=True)
 except Exception as e:print(e,flush=True)
