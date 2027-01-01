import json,gzip,glob,sys,collections
def read(f):return [list(map(int,l.split())) for l in open(f).readlines()[1:]]
def emit(t,c,d=(5,5,5),mode=0,i=-1,a=-1):
 print(*d,len(t),len(c),mode,i,a,*(x for row in t for x in row),*c)
def log(*a):print(*a,file=sys.stderr)
for f in sorted(glob.glob('proofs/*.json')):
 x=json.load(open(f));t=read(x['input']);assert x['terms_bitmasks']==t
 emit(t,x['cells'],x['shape']);log(f,len(t),len(x['cells']))
for f in glob.glob('drop/sym/*support.json'):
 x=json.load(open(f));emit(read('drop/'+x['source']),x['cells'],mode=1)
x=json.load(open('inputs/flip_445_r63_integer_escape.json'))
emit(read('rect/445z.in'),x['flipped_sign_cert_cells'],(4,4,5),1)
x=json.load(open('inputs/flip_555_r95_f2_drop.json'));emit(x['terms_bitmasks'],x['full_cert_cells'])
for f in sorted(glob.glob('guided/*.gz')):
 cnt=collections.Counter()
 for h,l in enumerate(gzip.open(f)):
  x=json.loads(l);assert x['round']==h and len(x['terms_bitmasks'])==x['rank']
  emit(x['terms_bitmasks'],x['cells']);cnt[x['rank']]+=1
 assert h==1799;log(f,cnt)
for f in sorted(glob.glob('slabs/*.jsonl')):
 special='special' in f
 t=read('inputs/'+('drop_168067816_146105' if special else f[6:-6])+'.in')
 for h,l in enumerate(open(f)):
  x=json.loads(l)
  if special:
   assert x['basis']==[1<<i for i in range(25)]
   emit(t,x['cells'],i=30,a=x['axis'])
  else:
   assert x['term']==h
   emit(t,x['cells'],mode=2,i=h,a=x.get('split_axis',-1))
 assert h+1==(1 if special else len(t));log(f,h+1)
for x in map(json.loads,open('four/families.jsonl')):
 if 'rank' in x:
  if x['rank']==49:continue
  base=x['terms_bitmasks']
 emit(base,x['circuit'],(4,4,4),i=x.get('term',-1),a=x.get('mode',-1))
for x in map(json.loads,open('four/vertices.jsonl')):
 emit(x['terms_bitmasks'],x['circuit'],(4,4,4))
