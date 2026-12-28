import json,urllib.request,urllib.parse
terms='"difference triangle sets"'
for tag,url in [
 ('datacite','https://api.datacite.org/dois?query='+urllib.parse.quote('titles.title:'+terms)+'&page%5Bsize%5D=100&sort=-created'),
 ('openalex','https://api.openalex.org/works?filter=title.search:difference%20triangle%20sets&sort=publication_date:desc&per_page=80'),
 ('crossref','https://api.crossref.org/works?query.title=difference%20triangle%20sets&filter=from-pub-date:2025-01-01&rows=50'),
 ('zenodo','https://zenodo.org/api/records?q='+urllib.parse.quote(terms)+'&size=70')]:
 try:
  data=json.load(urllib.request.urlopen(url,timeout=12))
  if tag=='datacite':
   subset=[(i['attributes']['created'][:10],i['id'],i['attributes']['titles'][0]['title']) for i in data['data']]
  if tag=='openalex':
   subset=[(i['publication_date'],i['doi'],i['title']) for i in data['results']]
  if tag=='crossref':
   subset=[(i['published']['date-parts'],i['DOI'],i.get('title',[''])[0]) for i in data['message']['items']]
  if tag=='zenodo':
   subset=[(i['created'][:10],i['id'],i['metadata']['title']) for i in data['hits']['hits']]
  print(tag,len(subset))
  print(*[s for s in subset if 'difference triangle' in str(s).lower() and '2026' in str(s)][:32],sep='\n')
  json.dump([url,subset],open('research/'+tag+'.json','w'))
 except Exception as e:print(tag,e)
