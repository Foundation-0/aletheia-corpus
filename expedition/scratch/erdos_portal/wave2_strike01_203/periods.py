import json,sys
from array import array
D=int(sys.argv[1])
s=array('I',[0])*(D+1)
for n,p in json.load(open("distortion/data20000.json")):
 for i in range(n,D+1,n):s[i]+=(100000+n-1)//n
for n in range(20001,D+1):
 z=100000//((n+1).bit_length()-1)+1
 for i in range(n,D+1,n):s[i]+=z
for t in (100000,125000,145000,160000):
 b=[i for i,v in enumerate(s) if v>=t]
 print(t,len(b),b[:20],sum(i*i for i in b)//10**12)
