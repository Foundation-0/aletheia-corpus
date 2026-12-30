import re,math
def baseline():
 for l in open('sources/mixed.txt'):
  x=re.match(r'^\s*(\d+)\s+(\d+)\s+',l)
  if not x:continue
  t,b=map(int,x.groups())
  for r,match in enumerate(re.finditer(r'(\d+)[–-](\d+)',l),1):
   if match.start()<23:s=1
   elif match.start()<38:s=2
   elif match.start()<51:s=3
   else:s=4
   yield t,b,s,*map(int,match.groups())
def vol(t,b,r):
 return sum(math.comb(t,i)*math.comb(b,j)*2**i for i in range(r+1) for j in range(r+1-i))
if __name__=='__main__':
 arr=[]
 for t,b,r,lo,hi in baseline():
  V=vol(t,b,r);N=3**t*2**b
  arr.append((hi*V*100//N,t,b,r,lo,hi,V,N))
 print(*sorted(arr,reverse=True)[:40],sep='\n')
