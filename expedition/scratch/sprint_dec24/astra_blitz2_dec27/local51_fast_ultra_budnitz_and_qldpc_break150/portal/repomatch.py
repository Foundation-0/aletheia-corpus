from crawl import *
out=Path('../deliverable/data/portal')
tree=json.loads(Path('repository.json').read_text())
links=[json.loads(x) for x in (out/'links.jsonl').read_text().splitlines()]
blob={r['sha'] for r in tree['tree'] if r['type']=='blob'}
index={}
for r in links:
 u=r['url']
 if r['status']==200 and u.startswith(root) and path(u).exists():
  b=path(u).read_bytes()
  oid=hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
  if oid in blob:index[oid]=u
records=[[r['path'],r['sha'],r['size'],index.get(r['sha'])] for r in tree['tree'] if r['type']=='blob']
print(len(records),len(index),len([r for r in records if r[3]]));print([r for r in records if r[3] and ('covering-arrays-cliff' in r[0] or 'degree-diameter' in r[0] or 'ramsey-44' in r[0] or 'ramsey-seven' in r[0] or 'homometry-and' in r[0])])
(out/'repository.json').write_text(json.dumps(dict(tree=tree['sha'], truncated=tree['truncated'], api=tree['url']+'?recursive=1', response_sha256=hashlib.sha256(Path('repository.json').read_bytes()).hexdigest(), columns=['path','blob','bytes','matching_url'], files=records), separators=(',',':'))+'\n')
