from pathlib import Path
p=Path("Covering.lean")
s=p.read_text().split("    all_goals")[0]
out=''
for n in (1,2):
 for match in (True,False):
  for rev in range(1 if match or n==1 else 2):
   name='layerStep'+str(n)+('eq' if match else 'ne')+str(rev)
   z=('B+' if match else 'C+')+'z' if n==1 else 'B+(B+z)' if match else 'A+(C+z)' if rev else 'C+(A+z)'
   d='d' if match else '(d+1)'
   i='i' if match or n==1 else '(i+1)'
   out+=f'''private theorem {name} (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    {z} + ({d}+{i})*B = (D+{'1' if n==1 else '1+1'})*B+{i}*A+{d}*C := by
  apply bridge h
  arrange

'''
s=s.replace('private theorem radial',out+'private theorem radial')
s+='''    all_goals
      first
      | exact layerStep1eq0 _ _ _ _ _ _ _ e
      | exact layerStep1ne0 _ _ _ _ _ _ _ m
      | exact layerStep2eq0 _ _ _ _ _ _ _ e
      | exact layerStep2ne0 _ _ _ _ _ _ _ m
      | exact layerStep2ne1 _ _ _ _ _ _ _ m
#print axioms radial
'''
p.write_text(s)
