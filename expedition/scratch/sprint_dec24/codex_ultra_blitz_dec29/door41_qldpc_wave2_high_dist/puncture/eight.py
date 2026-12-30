from search import *
lib8=CDLL('./count8.so')
def weighteight(opp,n):
 a=(c_uint64*(2*len(opp)))(*(w for v in opp for w in (v,v>>64)))
 cap=100000;out=(c_uint*(2*cap))()
 c=lib8.eight(n,a,len(opp),out,cap)
 if c<0:raise ValueError(c)
 candidates=[mask((v>>s)&255 for v in out[2*i:2*i+2] for s in (0,8,16,24)) for i in range(c)]
 return [v for v in candidates if all((v&x).bit_count()%2==0 for x in opp)]
def all8(own,opp,n):
 b=basis(own)
 return [v for v in weighteight(opp,n) if red(b,v)]
def missing(own,opp,n):
 logs=all8(own,opp,n);covered=0
 for v in logs:covered|=v
 return len(logs),list(bits(((1<<n)-1)^covered))
if __name__=='__main__':
 for slug in '40-2-8 48-4-8 48-4-8-b 56-6-8 60-4-8 60-8-8-d 70-10-8 84-14-8-b 96-16-8-b 100-20-8-b 112-6-8 112-28-8 120-24-8-b'.split():
  x,z=load(slug);n=int(slug.split('-')[0])
  print(slug,missing(x,z,n),missing(z,x,n),flush=True)
