from pathlib import Path
h=Path('deliverable/double.txt').read_text().replace('\n','')
with open('deliverable/lean/Ramsey.lean','a') as f:
 def w(x): print(x,file=f)
 w('''
namespace Four
def one4 (x y z t : Bool) := (one x y z && !t) || (!x && !y && !z && t)
def part (n a b c d : Nat) :=
  all (fun i => all (fun j => Nat.beq i j ||
    one4 (adj n a i j) (adj n b i j) (adj n c i j) (adj n d i j))
    (vertices n)) (vertices n)
def Paint4 (n : Nat) (a b c d : Graph) :=
  Simple n a ∧ Simple n b ∧ Simple n c ∧ Simple n d ∧
  ∀ i j, i < n → j < n → i ≠ j → one4 (a i j) (b i j) (c i j) (d i j) = true

theorem painted4 {n a b c d : Nat} (h : part n a b c d = true)
    (r : reflected n a = true) (s : reflected n b = true)
    (t : reflected n c = true) (u : reflected n d = true) :
    Paint4 n (adj n a) (adj n b) (adj n c) (adj n d) := by
  refine ⟨simple r, simple s, simple t, simple u, ?_⟩
  intro i j hi hj ne
  exact dropEq ne (every (every h i (below hi)) j (below hj))
''')
 for c in '0123':
  w(f'def double{c} : Nat := {sum(1<<i for i,x in enumerate(h) if x==c)}')
  w(f'def gr{c} := adj 87 double{c}')
 w('''theorem colour : Paint4 87 gr0 gr1 gr2 gr3 :=
  painted4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
''')
 for i in range(2):
  for j in range(87):w(f'private theorem u{i}_{j} : all (fun y => Nat.beq {j} y || short (keep (gr{i} y) (keep (gr{i} {j}) (vertices 87)))) (vertices 87) = true := by decide +kernel')
  w(f'theorem c{i} : Square 87 gr{i} := squareOK (')
  for j in reversed(range(87)):w(f'  join u{i}_{j} (')
  w('  rfl'+')'*88)
 for i in (2,3):
  for j in range(87):w(f'private theorem u{i}_{j} : row gr{i} false 0 3 87 {j} = true := by decide +kernel')
  w(f'theorem c{i} : Complete gr{i} 4 87 := assemble (d := 3) (noCut _) (')
  for j in reversed(range(87)):w(f'  addRow u{i}_{j} (')
  w('  rfl'+')'*88)
 w('''end Four

theorem ramsey_C4_C4_K4_K4 : ∃ a b c d, Four.Paint4 87 a b c d ∧
    Square 87 a ∧ Square 87 b ∧ Complete c 4 87 ∧ Complete d 4 87 :=
  ⟨_, _, _, _, Four.colour, Four.c0, Four.c1, Four.c2, Four.c3⟩

#print axioms ramsey_C4_C4_K4_K4''')
