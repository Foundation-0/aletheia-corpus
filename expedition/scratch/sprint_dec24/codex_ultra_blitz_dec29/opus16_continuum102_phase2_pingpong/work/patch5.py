s=open('kn.py').read()
if 'b.G=' not in s:
    s=s.replace("        b.F={t:","        low=np.exp(-(x/.45)**12); b.G={t:b.B[t]@(low[:,None]*b.I[t]) for t in b.B}      # smooth part, for the error estimate\n        b.F={t:")
    open('kn.py','w').write(s)
s=open('evo.py').read()
s=s.replace("er=h/10*(k4-k5)\n","er=h/10*(k4-k5); er=np.array([I.B.G[PAR[k]]@er[j] for j,k in enumerate(FIELDS)])\n")
open('evo.py','w').write(s)
