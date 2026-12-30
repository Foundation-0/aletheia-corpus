from fetch import *
from urllib.parse import quote
pairs=[]
for i,q in enumerate(['"J1-J2" AND Heisenberg AND "Anderson"','"J1-J2" AND Heisenberg AND "thermodynamic"','Heisenberg AND "sign problem" AND "lower bounds"','Heisenberg AND "Anderson" AND square','"energy" AND Heisenberg AND "lower bound" AND frustrated','"Heisenberg" AND "0.55" AND "lower"','"Heisenberg" AND "0.25" AND "lower"','"J2" AND "Heisenberg" AND "certified"']):
 pairs.append(('focus'+str(i)+'.json','https://zenodo.org/api/records?q='+quote(q)+'&size=20'))
for i in ['2612.07367v1','2612.01807v1']:pairs.append(('hx'+i+'.pdf','https://hexagonmath.org/pdf/'+i))
for i in ['25563872','25586773','25023397','25027064','25643657','25721159']:
 pairs.append(('latest'+i+'.json','https://zenodo.org/api/records/'+i+'/versions/latest'))
for i,q in enumerate(['Heisenberg AND "lower bounds" AND "J1-J2"','Heisenberg AND "J1-J2" AND "thermodynamic"','Heisenberg AND "Anderson" AND square','Heisenberg AND "lower bound" AND frustrated','titles.title:Heisenberg AND "lower bounds"','titles.title:Heisenberg AND "lower bound"']):
 pairs.append(('focusd'+str(i)+'.json',dc(q+' AND publicationYear:2026',35)))
batch(pairs)
