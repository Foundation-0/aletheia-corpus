from b import *
import json
L=dict((p,d) for f in ['distortion/upto1000000.json','selected.json','distortion/data20000.json'] for d,p in json.load(open(f)) if d!=1441440)
def smooth(d):
 while d%2==0:d//=2
 while d%3==0:d//=3
 return d==1
A=sorted(congr(p) for p in L if smooth(L[p]))
print(A)
for n in [3,4,5,6,7]:
 filt(None,A[:n],A[n:])
