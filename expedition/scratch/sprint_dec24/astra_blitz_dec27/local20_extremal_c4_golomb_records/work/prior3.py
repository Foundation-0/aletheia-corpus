import urllib.request,urllib.parse,json,urllib.error
for query in ['"girth 5"','"girth five"','"girth at least 5"','"girth-5"','"extremal graphs" AND "girth"','"Goedgebeur" AND "Jooken" AND "Joret" AND "girth"']:
 for page in range(1,6):
  url="https://zenodo.org/api/records?q="+urllib.parse.quote(query)+"&size=10"+("" if page==1 else "&page="+str(page))
  try:
   data=json.load(urllib.request.urlopen(url,timeout=30))['hits']
   print(query,page,data['total'],flush=True)
   for item in data['hits']:print(item["id"],item["metadata"]["title"][:150],flush=True)
   if page*10>=data['total']:break
  except urllib.error.HTTPError as e: print(e,e.read()[:200],flush=True);break
  except Exception as e:print(e,flush=True);break
