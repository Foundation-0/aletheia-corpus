import json, urllib.request,urllib.parse
for text in ['titles.title:"difference triangle set"','"difference triangle sets" AND created:[2026-12-10 TO 2026-12-28]','"difference triangle set" AND created:[2026-12-10 TO 2026-12-28]']:
 url='https://api.datacite.org/dois?query='+urllib.parse.quote(text)+'&page%5Bsize%5D=100&sort=-created'
 try:
  result=json.load(urllib.request.urlopen(url,timeout=15))
  print(url,result['meta']['total'])
  subset=[(i['attributes']['created'][:10],i['id'],i['attributes']['titles'][0]['title'],i['attributes']['descriptions']) for i in result['data']]
  json.dump([url,subset],open('extended'+str(len(text))+'.json','w'))
  print(*[s[:3] for s in subset if '2026' in s[0] and ('triangle set upper' in s[2].lower() or '2026-12-22'<=s[0])],sep='\n')
 except Exception as e:print(e)
