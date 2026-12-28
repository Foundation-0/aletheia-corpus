from pathlib import Path
p=Path("Covering.lean")
s=p.read_text().split('private theorem handshake')[0]
for d in ['dist','ternary']:
 s=s.replace('endPt, _, _ => 0','endPt => fun _ _ => 0')
 for shape,diff in [('two','diff2'),('three','diff3')]:
  s=s.replace(f'{shape} s, (i,x), (j,y) => {d} s x y + {diff} i j',f'{shape} s => fun x y => {d} s x.2 y.2 + {diff} x.1 y.1')
s=s.replace('two s, (_,x), (_,y) => ternary s x y','two s => fun x y => ternary s x.2 y.2')
s=s.replace('private theorem pointCount','''private theorem lenMap (xs : List α) (g : α → β) : (xs.map g).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.length_cons,ih]; rfl

private theorem lenApp (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => rw [List.nil_append,Nat.zero_add]
  | cons x xs ih => rw [List.cons_append,List.length_cons,ih,List.length_cons,Nat.succ_add]

private theorem pointCount''').replace('List.length_map','lenMap').replace('List.length_append','lenApp')
s+='''
private theorem rot (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x * g x) = total xs (fun x => g x * f x) :=
  same xs (fun _ => Nat.mul_comm _ _)

private theorem trans2 (u v w x : Nat) : (u+v)+(w+x)=(w+v)+(u+x) := by arrange
private theorem trans3 (i j k l m n o p q : Nat) :
    i+(j+k)+(l+(m+n))+(o+(p+q)) = m+(o+k)+(p+(i+n))+(j+(l+q)) := by arrange

private theorem handshake (s : Shape) (f g : Word s → Nat) :
    total (points s) (fun x => f x * total (near s x) g) =
    total (points s) (fun x => g x * total (near s x) f) := by
  induction s with
  | endPt => rfl
'''
for tag,head in [('two',['false','true']),('three',['a','b','c'])]:
 s+=f'''  | {tag} s ih =>
    simp only [-eq_self,Word,points,appendSum,mapSum,near,total,Bool.not_false,Bool.not_true]
    simp only [-eq_self,Word,mapSum,Nat.mul_add,addSum]
'''
 for i in head:
  s+=f'    rw [ih (fun x => f ({i},x)) (fun x => g ({i},x))]\n'
  for j in head:
   if j!=i:s+=f'    rw [rot (points s) (fun x => f ({i},x)) (fun x => g ({j},x))]\n'
 s+=f'    exact trans{len(head)} '+' '.join(['_']*(len(head)**2))+'\n'
s+='\n'.join('#print axioms '+name for name in 'pointCount degree handshake dist ternary'.split())
p.write_text(s)
