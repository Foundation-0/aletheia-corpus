from pathlib import Path
with open('deliverable/lean/Ramsey.lean','w') as out:
 def w(s):print(s,file=out)
 w('''import Three
open Check Three
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem ramsey_J5_J8 : JJ 5 8 66 :=
  ⟨J58.red, simple J58.valid, J58.left, J58.right⟩
theorem ramsey_J6_J7 : JJ 6 7 66 :=
  ⟨J67.red, simple J67.valid, J67.left, J67.right⟩
theorem ramsey_J5_K8 : JK 5 8 70 :=
  ⟨K8.red, simple K8.valid, K8.left, K8.right⟩
theorem ramsey_J5_J9 : JJ 5 9 70 :=
  ⟨K8.red, simple K8.valid, K8.left, weaken K8.valid (d := 7) K8.right⟩
theorem ramsey_J5_K9 : JK 5 9 75 :=
  ⟨K9.red, simple K9.valid, K9.left, K9.right⟩

namespace Data''')
 for f,n in [('square',52),('pair',19),('triple',31)]:
  w(Path(f+'.inc').read_text())
  for i in range(3):
   w(f'def {f}G{i} := adj {n} {f}{i}')
  w(f'theorem {f}Paint : Paint {n} {f}G0 {f}G1 {f}G2 :=\n  painted (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)')
  if f=='square':
   for i in [0,1]:
    w(f'theorem sq{i} : Complete squareG{i} 4 52 := assemble (d := 3) (noCut _) (by decide +kernel)')
   w('theorem sq2 : Square 52 squareG2 := squareOK (by decide +kernel)')
  if f=='pair':
   for i in range(3):
    w(f'theorem pa{i} : Pair 19 pairG{i} := pairOK (by decide +kernel)')
  if f=='triple':
   for i in range(3):
    for j in range(31):w(f'private theorem t{i}_{j} : tripRow 31 tripleG{i} {j} = true := by decide +kernel')
    w(f'theorem tr{i} : Triple 31 tripleG{i} := tripOK (')
    for j in reversed(range(31)):w(f'  join t{i}_{j} (')
    w('  rfl'+')'*32)
 w('''end Data
open Data

theorem ramsey_C4_K4_K4 : ∃ a b c, Paint 52 a b c ∧ Complete a 4 52 ∧
    Complete b 4 52 ∧ Square 52 c :=
  ⟨_, _, _, squarePaint, sq0, sq1, sq2⟩

theorem ramsey_three_K23 : ∃ a b c, Paint 19 a b c ∧ Pair 19 a ∧ Pair 19 b ∧ Pair 19 c :=
  ⟨_, _, _, pairPaint, pa0, pa1, pa2⟩

theorem ramsey_three_K33 : ∃ a b c, Paint 31 a b c ∧ Triple 31 a ∧ Triple 31 b ∧ Triple 31 c :=
  ⟨_, _, _, triplePaint, tr0, tr1, tr2⟩
''')
 for name in ['J5_J8','J6_J7','J5_K8','J5_J9','J5_K9','C4_K4_K4','three_K23','three_K33']:
  w('#print axioms ramsey_'+name)
