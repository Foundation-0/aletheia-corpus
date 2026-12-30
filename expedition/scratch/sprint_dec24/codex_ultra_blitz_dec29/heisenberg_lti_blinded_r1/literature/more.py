from fetch import *
import glob
pairs=[]
for k in glob.glob('z2*.json'):
 z=json.load(open(k))
 for f in z['files']:
    if f['key'].endswith('.pdf') or z['id']==25721159:
        pairs.append((k[:-5]+'.'+f['key'].split('.')[-1],f['links']['self']))
for i in '382472 380058 411108 406080 344543 382474 359114 344906 408042 402886'.split():
    pairs.append(('p'+i+'.json','https://api.github.com/repos/lefttosolve2/open-math-agents/issues/'+i))
pairs.append(('tri.md','https://raw.githubusercontent.com/ronak14p/triangular-lattice-heisenberg-ground-state-energy/main/README.md'))
for key,q in [('tri','Heisenberg AND triangular'),('square','Heisenberg AND square'),('kag','Heisenberg AND kagome'),('low','Heisenberg AND "lower bound"'),('j2','Heisenberg AND "J1-J2"')]:
    pairs.append(('z'+key+'.json',ze(q).split('&sort')[0]))
    pairs.append(('d'+key+'.json',dc(q+' AND publicationYear:[2024 TO 2026] AND prefix:10.5281',65)))
pairs+=[('arxiv.html','https://arxiv.org/search/?'+urlencode({'query':'Heisenberg "lower bound" square','searchtype':'all','order':'-announced_date_first','size':'50'})),('alow.xml',ax('ti:Heisenberg AND ti:bound')),('dax.json',dc('Heisenberg AND "lower bound" AND publicationYear:[2024 TO 2026] AND prefix:10.48550',100))]
batch(pairs)
