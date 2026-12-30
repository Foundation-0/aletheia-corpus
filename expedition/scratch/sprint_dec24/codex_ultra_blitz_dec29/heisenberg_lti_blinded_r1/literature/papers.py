from fetch import *
from urllib.parse import quote
pairs=[(i+'.pdf','https://arxiv.org/pdf/'+i) for i in ('2611.03241','2507.03137','2609.08768','2612.41417','2607.14755','2512.20326','2601.20189')]
pairs+=[('mg.pdf','https://www.itp.uni-hannover.de/fileadmin/itp/emeritus/mikeska/springer040608.pdf'),('chain.html','https://alps.comp-phys.org/tutorials/dmrg/dmrg02/'),('1990.html','https://journals.aps.org/prb/abstract/10.1103/PhysRevB.41.9611'),('1990.pdf','https://journals.aps.org/prb/pdf/10.1103/PhysRevB.41.9611'),('1990.json','https://api.crossref.org/works/10.1103/PhysRevB.41.9611')]
for name,q in [('sdp','Heisenberg AND semidefinite'),('sos','Heisenberg AND "sum of squares"'),('t','Heisenberg AND "thermodynamic limit" AND square'),('j1','Heisenberg AND J2 AND square'),('c','Heisenberg AND "certified" AND square'),('n','Heisenberg AND "lower bounds" AND kagome')]:
    for pref in ['10.48550','10.5281']: pairs.append((name+pref[3:]+'.json',dc(q+' AND prefix:'+pref,35)))
for name,q in [('l','title:Heisenberg AND "lower bound"'),('t','title:Heisenberg AND triangular'),('s','title:Heisenberg AND square'),('a','title:Heisenberg AND antiferromagnet AND certified'),('2','title:Heisenberg AND "J1-J2"')]:
 pairs.append(('zs'+name+'.json','https://zenodo.org/api/records?q='+quote(q)+'&size=20'))
batch(pairs,4)
