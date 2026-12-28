from meta import *
import zipfile, csv, io
dest=Path('../deliverable/data/portal')
def getarchive(slug): return zipfile.ZipFile(path(clean(sect[slug]['source'])))
gz=getarchive('degree-diameter-nonabelian-cayley')
graphs=[]
for r in csv.DictReader(io.StringIO(gz.read('data/cayley_records.csv').decode())):
 graphs.append({**{k:int(r[k]) for k in ['d','k','N','a','r','b','girth']},'S':list(map(int,r['S_encoded'].split()))})
print(graphs)
(dest/'cayley.json').write_text(json.dumps(graphs,indent=1)+'\n')
rz=getarchive('ramsey-seven-examples')
rm=json.loads(rz.read('manifest.json'))['larger']
(dest/'ramsey.g6').write_text('\n'.join(rm['21']['hits']+rm['22']['hits'])+'\n')
cz=getarchive('covering-arrays-cliff-extensions')
A=[]
for entry in cz.namelist():
 if Path(entry).name.startswith('CA_') and entry.endswith('.txt'):
  N,t,k,v=map(int,Path(entry).stem.split('_')[1:])
  data=cz.read(entry).decode().split()
  assert len(data)==N*k and all(0<=int(x)<v<10 for x in data)
  A.append([N,t,k,v,''.join(data)])
(dest/'arrays.json').write_text(json.dumps(sorted(A),separators=(',',':'))+'\n')
