import struct,sys,collections,glob
from check import read
def records(path):
 with open(path,'rb') as f:
  while b:=f.read(32):
   if len(b)<32:return
   h=struct.unpack('8i',b);raw=f.read(12*h[1])
   if len(raw)!=12*h[1]:return
   yield h,tuple(sorted(struct.iter_unpack('3I',raw)))
if __name__=='__main__':
 data=collections.defaultdict(dict)
 for p in sorted(glob.glob(sys.argv[1])):
  A=collections.defaultdict(list)
  for h,F in records(p):
   step,r,rk,gap,m,hi,v,br=h
   A[r].append(h);data[r][F]=h
   if gap==0:print('CONSISTENT',p,h)
  for r,H in A.items():
   print(p,r,len(H),[(min(t),max(t)) for t in zip(*H)],flush=True)
 for r,T in data.items():print('unique',r,len(T))
