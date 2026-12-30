from fetch import *
from urllib.parse import quote
pairs=[('z25023397.json','https://zenodo.org/api/records/25023397'),('25023397.json','https://api.datacite.org/dois/10.5281/zenodo.25023397'),('nomura.pdf','https://journals.aps.org/prx/pdf/10.1103/PhysRevX.11.031034'),('2406.18474.pdf','https://arxiv.org/pdf/2406.18474'),('25563872.json','https://api.datacite.org/dois/10.5281/zenodo.25563872'),('2605.30663.pdf','https://arxiv.org/pdf/2605.30663')]
batch(pairs)
obj=json.load(open('z25023397.json'))
print(obj['metadata']['description'][:1300])
for f in obj['files']:
 if f['key'].endswith('.pdf'):fetch(('z25023397.pdf',f['links']['self']))
for i,q in enumerate(['title:Heisenberg AND energy','"J1-J2" AND "ground-state energy"','"lower bounds" AND Heisenberg AND square','"thermodynamic" AND Heisenberg AND frustrated','title:Heisenberg AND "J2"','Heisenberg AND "lower bounds" AND triangular','Heisenberg AND "lower bounds" AND kagome']):
 fetch(('zen'+str(i)+'.json','https://zenodo.org/api/records?q='+quote(q)+'&size=20'))
