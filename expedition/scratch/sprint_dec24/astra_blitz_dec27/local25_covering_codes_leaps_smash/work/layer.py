from pathlib import Path
p=Path('Covering.lean')
s=p.read_text().split('#print')[0]
for tag,head in [('two',['false','true']),('three',['a','b','c'])]:
 t=''
 for i,u in enumerate(head):
  f=f'{tag} {u}'
  rhs=f'total (points s) (fun x => f ({u},x) * total (near s x) (fun y => g ({u},y)))'
  for v in reversed(head[i+1:]+head[:i]):
   rhs=f'total (points s) (fun x => f ({u},x) * g ({v},x)) + ({rhs})'
  t+=f'''private theorem layer{u} (s : Shape) (f g : Word ({tag} s) → Nat) :
    total (points s) (fun x => f ({u},x) * total (near ({tag} s) ({u},x)) g) =
    {rhs} := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add,Bool.not_false,Bool.not_true]
  rfl

'''
 s=s.replace('private theorem handshake',t+'private theorem handshake')
 s=s.replace('''    simp only [-eq_self,Word,points,appendSum,mapSum,near,total,Bool.not_false,Bool.not_true]
    simp only [-eq_self,Word,mapSum,Nat.mul_add,addSum]''','    simp only [-eq_self,points,appendSum,mapSum,'+','.join('layer'+u for u in head)+']',1)
p.write_text(s)
