from pathlib import Path
import sys,json,collections

def small(rows):
 b={}
 for r in rows:
  x=sum(1<<i for i in r)
  while x and x.bit_length() in b:x^=b[x.bit_length()]
  if x:b[x.bit_length()]=x
 generators=list(b.values())
 x=0
 yield 0
 for i in range(1,1<<len(generators)):
  x^=generators[(i&-i).bit_length()-1]
  if x.bit_count()<=10:yield x
def counted(src):
 a=json.loads(Path(src).read_text());c=a.get('checks',a)
 X=list(small(c['X']))
 Z=list(small(c['Z']))
 return sorted(collections.Counter((x|z).bit_count() for x in X for z in Z if (x|z).bit_count()<=10).items())
if __name__=='__main__':
 for p in sys.argv[1:]:print(Path(p).name,counted(p),flush=True)
