from ast import literal_eval
from math import prod,factorial
from collections import Counter
def val(x,p):
 if not x:return 9999
 s=0
 while x%p==0:s+=1;x//=p
 return s
from sys import argv
for file in argv[1:]:
 A=literal_eval(open(file).read())
 print(file,len(A))
 for p in (2,3,5,7,11,13,17,19):
  v=Counter(val(x*prod(map(factorial,t)),p) for t,x in A.items())
  print(p,sorted(v.items())[:4])
