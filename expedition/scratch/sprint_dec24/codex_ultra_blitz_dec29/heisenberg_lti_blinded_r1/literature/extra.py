from fetch import *
pairs=[]
for i in '25750641 25027064 25645573 25646585 25214331 25586773'.split():
 for f in json.load(open('z'+i+'.json'))['files']:
    if f['key'].endswith('.pdf') and '_zh' not in f['key'] or i=='25586773' and f['key'].endswith('.zip'):
        print(i,f['key'],f['size'])
        if f['size']<30000000:pairs.append(('z'+i+'.'+f['key'].split('.')[-1],f['links']['self']))
for i in ('1106.4966','cond-mat/0407277','2601.07800'):
 pairs.append((i.split('/')[-1]+'.pdf','https://arxiv.org/pdf/'+i))
for name in ['ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet','square-lattice-heisenberg-ground-state-energy','kagome-heisenberg-ground-state-energy']:
 pairs.append((name+'.html','https://lefttosolve.com/physics/p/'+name))
for name,q in [('sq','Heisenberg AND "lower bound" AND square'),('j2','"J1-J2" AND "lower bound"'),('tl','"thermodynamic limit" AND Heisenberg AND "lower bound"'),('sdp','Heisenberg AND semidefinite'),('heis','title:Heisenberg AND title:bound')]:
 pairs.append(('ze2'+name+'.json','https://zenodo.org/api/records?q='+__import__('urllib.parse').parse.quote(q)+'&size=20'))
batch(pairs)
