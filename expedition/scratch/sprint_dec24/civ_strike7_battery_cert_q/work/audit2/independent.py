import json, runpy
from fractions import Fraction as F
from pathlib import Path
m=runpy.run_path("deliverable/arithmetic_tests.py")
exp=m["exponential"]; require=m['require']
C=F(5400); R=F(8314462618,10**9); rad=F(5670374419,500*10**17)
rx=[(1667*10**12,135080/R,61000),(25*10**12,135080/R,2030000),(2667*10**9,139600/R,950000),(514*10**23,274000/R,163000)]
def rates(t,upper=True):
 return [A/exp(E/t)[int(not upper)] for A,E,H in rx]
def chem(t,z=(0,)*4,up=True):
 return sum(H*k*(1-w) for k,(_,_,H),w in zip(rates(t,up),rx,z))
def shown(x,up=False):
 n=10**8
 k=-((-x*n)//1) if up else x*n//1
 return str(k//n)+'.'+str(k%n).zfill(8)
def cooling(t,cap,z,g,a,p):
 require(t<=cap and all(e>=2*cap for A,e,H in rx),'convexity')
 return max(chem(b,z)+p-g*(b-a)-rad*(cap**4+4*cap**3*(b-cap)-a**4) for b in [t,cap])
for file in sorted(Path('deliverable/certificates').glob('*.json')):
 doc=json.loads(file.read_bytes());p=doc['proof'];s=doc['statement']; c=s['claims'];k=file.stem
 print(k)
 if k=='safe_basin':
  v=-cooling(F(7063,20),F(7863,20),[0]*4,6,F(6263,20),200)/C
  print('safe basin rate',shown(v)); require(v>=F(72,10000) and 40/v<=5556,'basin')
  continue
 if k=='pack_firewall':
  for (l,r),case,caps in zip([(F(3,20),F(1,5)),(0,F(27,100))],p['cases'],c['cases']):
   w=list(map(F,case['steady_rise_K']));yy=[list(map(F,a)) for a in case['impulse_nodes_K']]
   require(min(w)>=10 and yy[0][0]>=3600000/C and min(map(min,yy))>=0,'starts')
   ct=list(map(F,caps['cell_ceilings_K']))
   def drive(y,j):
    near=[a for i,a in enumerate(y) if abs(j-i)==1]
    return r*sum(near)-(2+len(near)*l)*y[j]
   for j in range(4):
    require(drive(w,j)+20+(chem(ct[j-1]) if j else 0)<=0 and drive(yy[-1],j)<=0,'steady')
    for a,b in zip(yy,yy[1:]):
     for y in [a,b]:require(C*(b[j]-a[j])>=F(case['h'])*drive(y,j),'segment')
    if j:
     bound=F(6163,20)+w[j]+max(y[j] for y in yy)
     require(bound<ct[j-1],'ceiling')
     print(j+1,shown(bound,True),'slack',shown(ct[j-1]-bound))
  continue
 a=F(5863,20) if k=='pack_baseline' else F(6163,20)
 onset=F(7263,20);run=F(10463,20)
 if k=='linear_blindness':
  slope=-F(1,5)-4*rad*a**3+sum(H*q*e/a**2 for q,(_,e,H) in zip(rates(a),rx))
  peak=a+(11+chem(a))/-slope
  print('linear peak',shown(peak,True));require(slope<0 and peak<F(359817,1000),'peak')
 t=F(0); crossed=None; hot=F(0); offset=int(k=='pack_baseline');worst=F(-1000);peak=F(0)
 for row in p['tube']:
  B=row['enclosure'];nxt=row['next']; hi=F(B[offset][1])
  require(hi<(430 if k=='linear_blindness' else run),'tube')
  if k=='outage_bracket':
   if t<4741:hot=max(hot,hi)
   if t<F(14881,2):
    peak=max(peak,hi);rest=F(6463,20)
    if hi>rest:worst=max(worst,cooling(rest,hi,[F(b[0]) for b in B[1:]],8,a,60))
  t+=F(row['h'])
  if F(nxt[offset][0])>onset and crossed is None:crossed=t
 print('onset by', crossed)
 require(crossed<={'linear_blindness':67455,'outage_bracket':4742,'pack_baseline':115}[k],'onset')
 if k=='outage_bracket':
  print('onset prefix',shown(hot,True),'recoverable peak',shown(peak,True),'net max',shown(worst,True))
  require(hot<onset and peak<F(21043,50) and worst<0 and t==F(14891,2) and cooling(rest,rest,[0]*4,8,a,60)<0,'recovery')
 path=[(F(node['T']),list(map(F,node['z']))) for node in p['corridor']]
 require(F(nxt[offset][0])>=path[0][0] and all(F(b[1])<=z for b,z in zip(nxt[4 if offset else 1:],path[0][1])),'entry')
 total=F(0);speed=[];point=F(c['no_return_from_K'])
 require(point in dict(path) and path[-1][0]==run,'end')
 for (u,x),(v,y) in zip(path,path[1:]):
  g,power={'linear_blindness':(F(1,5),11) if u<430 else (8,0),'pack_baseline':(F(91,5),0),'outage_bracket':(8,60)}[k]
  net=chem(u,y,False)+power-g*(v-a)-rad*(v**4-a**4)
  require(net>0 and v>u,'heating')
  for f,b,d in zip(rates(v),x,y):require(0<=b<=d<=1 and C*f*(1-b)*(v-u)<=(d-b)*net,'face')
  if u>=point:speed.append(net/C)
  total+=F(-((-C*(v-u)*10**12)//net),10**12)
 print('corridor time',shown(total,True),'min',shown(min(speed)),'last',shown(speed[-1]),'by',shown(t+total,True))
 require(min(speed)>=F(c['escape_rate_at_least_K_per_s']) and speed[-1]>=F(c['rate_at_runaway_at_least_K_per_s']),'rates')
 require(t+total<={'linear_blindness':103491,'outage_bracket':F(14891,2)+647,'pack_baseline':332}[k],'time')
