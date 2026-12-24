import sys; sys.path.insert(0,'.')
import verify_posdiff as v
rl={k:v.rays(k) for k in range(1,6)}
C={n:v.Checker(n,rl) for n in (4,5,6)}
for f,n,l in (('t45',4,2),('t45',5,5),('t6a',6,2),('t6b',6,2)):
    try: print(f,n,C[n].check(open('work/r2/%s.txt'%f).read().splitlines()[l]))
    except RuntimeError as e: print(f,n,e)
