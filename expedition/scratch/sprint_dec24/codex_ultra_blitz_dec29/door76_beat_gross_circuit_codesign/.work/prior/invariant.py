from iso import *
from collections import Counter
def signature(rr):
 edges=[[int(i in row) for i in range(180)] for row in rr]
 D=[[sum(1 for i in row if i in r) for row in rr] for r in rr]
 aa=[{j:u for j,u in enumerate(row) if u} for row in D]
 lengths=[];diag=[list(row)for row in D]
 for _ in range(8):
  lengths.append(sum(diag[i][i] for i in range(len(D))))
  diag=[[sum(r[j]*u for j,u in a.items())for a in aa]for r in diag]
 return lengths
def allcodes():
 for r,t,h in [(4,[0,16,62],[0,2,61]),(11,[0,1,38],[0,19,48])]:
    yield 'r'+str(r),perms(candidate(r),t,h)
 for i,u,v in [(5,[6,13],[11,62]),(6,[6,38],[23,72]),(7,[2,24],[27,40])]:
   q=json.loads(Path(f'group{i}.txt').read_text())
   b=perms(q,[0]+[j-1 for j in u],[0]+[j-1 for j in v])
   yield 'g'+str(i),dual(b)[::-1]
if __name__=='__main__':
 for label,actions in allcodes():
   print(label,signature(rows(actions)),signature(rows(dual(actions))),flush=True)
