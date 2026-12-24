from collections import Counter
def indices(b):
 top=b*15625//729
 v=bytearray(top+1)
 for p in range(5,top+1,2):
  if p%3 and not v[p]:
   for i in range(p,top+1,p):v[i]+=1
 return [n for n in range(1,top+1) if b*5**v[n] > n*3**v[n]]
if __name__=="__main__":
 for n in [5000,6000,8000,10000,12000,15000,20000]:
  l=indices(n)
  print(n,len(l),max(l),sum(i**2 for i in l)*3//20000**3, Counter(i//10000 for i in l))
