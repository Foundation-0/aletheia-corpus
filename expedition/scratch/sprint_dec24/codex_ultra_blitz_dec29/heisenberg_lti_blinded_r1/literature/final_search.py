from fetch import *
from urllib.parse import quote
pairs=[('prx2024.pdf','https://journals.aps.org/prx/pdf/10.1103/PhysRevX.14.031006'),('prxalt.pdf','https://harvest.aps.org/v2/journals/articles/10.1103/PhysRevX.14.031006/fulltext'),('prx2024.html','https://journals.aps.org/prx/abstract/10.1103/PhysRevX.14.031006'),('prx2024.json','https://api.crossref.org/works/10.1103/PhysRevX.14.031006'),('prx14.pdf','https://wangjie212.github.io/jiewang/research/ManyBodySOS.pdf')]
for name,q in [('a','Heisenberg AND "J1-J2" AND square AND energy'),('b','Heisenberg AND square AND "lower bound"'),('c','Heisenberg AND square AND "lower bounds"'),('d','Heisenberg AND "thermodynamic limit" AND "lower bound"'),('e','Heisenberg AND "cluster" AND "lower bound"')]:
    pairs.append(('sel'+name+'.json',dc(q+' AND publicationYear:[2024 TO 2026]',40)))
for i in ('2605.06784','2605.17420','1311.5962','1806.07031','2012.05847'):
    pairs.append((i+'.pdf','https://arxiv.org/pdf/'+i))
batch(pairs,3)
for name,q in [('sqj','all:"J1-J2" AND all:square AND all:bound'),('therm','all:Heisenberg AND all:"lower bounds" AND all:"thermodynamic limit"'),('t2','all:Heisenberg AND all:frustrated AND all:"lower bounds"'),('kag2','all:kagome AND all:"lower bound"'),('s3','all:Heisenberg AND all:square AND all:certification')]:
    fetch(('a'+name+'.xml',ax(q)))
    time.sleep(4)
