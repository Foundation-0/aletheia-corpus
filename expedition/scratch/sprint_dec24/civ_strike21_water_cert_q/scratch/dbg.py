import sys,json; sys.path.insert(0,'.')
import verify_water_certs as V
from fractions import Fraction as Q
import water_engine as E
c=V.load('certs/cert3_booster_box.json'); w=V.check_partition(c['claims']['cells'],V.BOX,c['grid'])
n=0
for a in w[::1]:
    m=V.check_cell(a)
    if m:
        cell,r=a; C0,S=Q(r['C0']),Q(r['S'])
        _,phi,j=V.near_nodes(cell,C0); e=V.pipe_end("E",V.lift(j,S),cell,V.age_span("E",cell[2],Q(0),Q(24)))
        ph=1-Q(e[1][1],V.U1); b=E.boosted_cell(cell,C0,S)
        print(r['i'],m,float(ph*V.tthm_per_fraction(cell[0][1],cell[1][1])),float(b[1]),r['H_max'],float(Q(r['H_max']))); n+=1
        if n>6: break
print(n)
