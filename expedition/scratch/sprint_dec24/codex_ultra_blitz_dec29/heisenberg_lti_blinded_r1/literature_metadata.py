"""Read only public citation metadata. Separate from all proof scripts."""
from urllib.request import urlopen
from urllib.parse import urlencode
import json, re, html

def record(url):
    with urlopen(url,timeout=20) as f:
        return json.load(f,parse_float=str)['data']

for token in ('25721159','25025685','25262294','25526038','25643657','25586773','24872071','24618645'):
    try:
        data = record('https://api.datacite.org/dois/10.5281/zenodo.'+token)['attributes']
        desc = html.unescape(re.sub('<.*?>','',data['descriptions'][0]['description']))
        print(token,data['published'] if 'published' in data else data['created'],data['titles'][0]['title'])
        print("numeric strings in description",re.findall(r'[-−]?0[.]\d{3,}',desc)[:16])
    except Exception as e:
        print(token,str(e))
for query in ('titles.title:(Heisenberg AND square AND (frustrated OR J2 OR J1 OR "J1-J2"))',
              'titles.title:(Heisenberg AND "lower bound")'):
    url = 'https://api.datacite.org/dois?' + urlencode({'query':query,'page[size]':100,'sort':'-created'})
    try:
        for item in record(url):
            meta = item['attributes']
            title = meta['titles'][0]['title']
            if re.search('square|J1|J2|frustrat',title,re.I):
                print(item['id'],title)
    except Exception as e:
        print(url,str(e))
