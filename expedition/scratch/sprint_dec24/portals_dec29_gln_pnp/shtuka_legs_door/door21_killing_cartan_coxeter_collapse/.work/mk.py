p=open('inv6.py').read().replace('if sum(sh)<33:continue','if sum(sh)<34:continue').replace('h=solve(g)','g.sort(key=key)\n  h=solve(g)').replace('h[:2]','h')
p=p.replace('def groups(cap):','''def key(t):
 d=Counter(t)
 l=sum(x-x.bit_count() for x in d.values())+int(any(i%2 and x%2 for i,x in d.items()))
 return -l,-max(d.values()),-prod(factorial(x) for x in d.values()),-sum(x.bit_count() for x in t)
from math import factorial,prod
def groups(cap):''')
open('inv7.py','w').write(p)
