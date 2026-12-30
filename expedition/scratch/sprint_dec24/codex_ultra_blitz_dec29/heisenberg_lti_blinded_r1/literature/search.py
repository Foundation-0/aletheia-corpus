from fetch import *
from urllib.parse import quote
pairs=[]
for i in '25750641 25027064 25645573 25646585 24723156 25214331 25445809 24872070'.split():
    pairs += [('z'+i+'.json','https://zenodo.org/api/records/'+i),(i+'.json','https://api.datacite.org/dois/10.5281/zenodo.'+i)]
for name,q in [('sq','Heisenberg AND square'),('low','Heisenberg AND "lower bound"'),('j2','Heisenberg AND "J1-J2"'),('tri','Heisenberg AND triangular'),('kag','Heisenberg AND kagome'),('fr','Heisenberg AND frustrated')]:
    pairs.append(('ze'+name+'.json','https://zenodo.org/api/records?q='+quote(q)+'&size=10'))
for name,q in [('lower','Heisenberg AND "lower bound"'),('sq','Heisenberg AND square'),('tri','Heisenberg AND triangular'),('fr','Heisenberg AND frustrated'),('sd','Heisenberg AND semidefinite'),('j2','"J1-J2" AND "lower bound"'),('sos','Heisenberg AND "sum of squares"'),('tl','"thermodynamic limit" AND Heisenberg AND energy')]:
    pairs.append(('dc'+name+'.json',dc(q+' AND publicationYear:[2024 TO 2026] AND prefix:10.5281',550)))
    if name in ['sd','j2','sos','tl']:pairs.append(('ax'+name+'.json',dc(q+' AND publicationYear:[2024 TO 2026] AND prefix:10.48550',350)))
for q in ('J1-J2','triangular-heisenberg','square-lattice-heisenberg','kagome-heisenberg'):
    pairs.append((q+'.json','https://api.github.com/search/issues?'+urlencode({'q':'repo:lefttosolve2/open-math-agents is:pr '+q+' in:title','sort':'created','per_page':15})))
for i in ('382472','380058','382474','411108','344543','344906'):
    pairs.append(('pr'+i+'.json','https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/'+i+'/files'))
batch(pairs,4)
for name,q in [('sq','all:Heisenberg AND all:"lower bound" AND all:square'),('j2','all:"J1-J2" AND all:"lower bound"'),('sdp','all:Heisenberg AND all:semidefinite'),('tri','all:Heisenberg AND all:triangular AND all:"lower bound"')]:
    fetch(('a'+name+'.xml',ax(q)))
    time.sleep(4)
