from poly import *
v=[(0,[0,0,0,0]),(0,[-2,2,1,-2]),(1,[1,-2,-1,2]),(1,[0,-2,0,1]),(1,[2,-5,-1,4]),(2,[1,-2,0,1]),(4,[-3,5,0,-3]),(4,[-1,2,0,-1]),(4,[-1,2,1,-2]),(5,[0,0,0,0]),(5,[1,-3,0,2]),(6,[-2,2,1,-2]),(6,[0,-1,0,1]),(8,[-1,1,0,0]),(8,[-1,1,1,-1]),(9,[-1,1,0,0]),(9,[1,-2,0,2])]
probe=json.loads(Path('probe.json').read_text())
def array(l):
 return [[j,*v] for j,v in l]
d={'seven_x':array(v),'five_z':array(z),'five_x':array((j,[-x for x in b])for j,b in probe)}
Path('../deliverable/data/operators.json').write_text(json.dumps(d,indent=1).replace('\n   ',' ').replace('\n  ]',' ]')+'\n')
