import sys,json
sys.path.insert(0,'.')
import check_fusion_certificate as C
from fractions import Fraction as Q
d=C.CONTRACT['linear_blindness']
gain=C.vector(d['gain'])
plant=(Q(8),Q(3,20),Q(1))
T=C.Tube(*plant,Q(0),gain,Q(3,2))
s=T.start(Q(1,25),Q(1,25));now=Q(0)
r=C.unstable_row(*plant);print('row',r)
def bounds(s,r):
 l,h=s.bounds(r)
 return (l*1000000).__floor__(),(h*1000000).__ceil__()
for i,(m,e) in enumerate(C.schedule(json.loads(open("certificates/linear_blindness.json").read())['proof']['saturated_steps'])):
 s,top=T.step(s,m,e)
 now+=Q(1,2**e)
 if i in (59,69,79,89,99,119,139,148,149): print(i+1,now,bounds(s,r),bounds(s,[1,0,0]))
for kind in C.KINDS:
 d=C.CONTRACT[kind];pr=json.loads(open('certificates/'+kind+'.json').read())['proof']
 if kind.startswith('bracket'):
  g,w,c,p=C.numbers(d['plant'],'growth_per_s','wall_time_s','coil_time_s','disturbance_m_per_s')
  rule=C.Tube(g,w,c,p,gain,Q(3,2));r=C.unstable_row(g,w,c)
  start=Q(d['claims']['escape_m'])
  s=rule.start(start,start)
  for m,e in C.schedule(pr['escape_cover'][0]['steps']):s,_=rule.step(s,m,e)
  print(kind,bounds(s,r),C.voltage_ceiling(g,w,c,Q(3,2),p),C.voltage_ceiling(g,w,c,Q(3,2),-p))
 if kind in ('baseline_basin','recovery_upgrade'):
  shape=C.symmetric(d.get('basin_shape',d.get('capture_shape')))
  helper=C.vector(pr.get('outer',pr)['helper_gain'])
  print(kind,'headroom',Q(9,4)-C.reach_squared(shape,helper),'axis',1-shape[0][0]*Q(327,25000)**2,'gap',Q(3,10)-Q(d['claims']['peak_displacement_m']))
print('decay',Q(107,10000)-Q(1,100)-C.decay_factor(8-Q(9,32))*Q(99,100))
