from verify_braid_b_exact import *
from time import time
start=time()
m=Model()
print(time()-start)
for d,f in [(Q(3197,10000),Q(28,425)),(Q(5,16),Q(241,3696))]:
 master,z,floor,a,nodes=generate(m,d,f,True)
 print(len(z),sorted(z),len(a),a,nodes,time()-start)
 print(sorted(i for i in master.basic if i<m.n and i not in z))
 print([i for i in range(m.n) if not master.obj[i] and i not in z])
