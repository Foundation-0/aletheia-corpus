from cuts import *
for q,n,d,b in [(4,6,3,176),(3,9,3,937),(3,14,8,237)]:
 print(q,n,d,b,solve(qlp(n,d,q)))
 print(list(qcuts(n,d,q,b)))
