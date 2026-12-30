import json,hashlib,glob,collections,pathlib
tree=json.load(open('.work/tree.json'))['tree']
orig={t['path'].split('/')[1]:t['sha'] for t in tree if t['path'].startswith('codes/')}
old=pathlib.Path(glob.glob('../door57*/.work/main/codes')[0])
found=[];missing=[]
for name,sha in orig.items():
 if not name.endswith('.json'):continue
 n,k,d=map(int,__import__('re').findall('[0-9]+',name)[:3])
 if n>180:continue
 path=old/name
 def check(path):
  if not path.exists():return False
  b=path.read_bytes()
  return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==sha
 if not check(path):
  path=pathlib.Path('.work/new')/name
  if not check(path):missing.append(name);continue
 obj=json.loads(path.read_text());c=obj['checks']
 if obj['code_type']!='CSS':continue
 r=c['X']+c['Z'];w=max(map(len,r));q=max(collections.Counter(x for row in r for x in row).values())
 if max(w,q)<=6 and ((d>=10 and k>=10) or (d>=9 and k>=4 and max(w,q)<=5)):found.append((name,w,q,len(r),obj.get('provenance',{}).get('construction','')[:80]))
print(*found,sep='\n');print('missing',len(missing),missing[:15])
pathlib.Path('.work/missing').write_text('\n'.join(missing))
