from pathlib import Path
import re
mod='EvenRowBipartiteRamsey.lean'
old=(Path('base')/mod).read_text()
ft=Path('Fourteen.lean').read_text()
pre=old[:old.index('namespace EvenRows.Ten')].replace('''* EvenRows.Ten.exactTenAll handles every width.
* EvenRows.Twelve.exactTwelve handles widths at least twelve.
* Ten.optimal_iff and Twelve.optimal_iff classify rectangle minimizers
  in the respective long-width ranges.''','''* EvenRows.residueBound proves the explicit correction for n ≡ 4j+1.
* EvenRows.boundaryObstruction proves strictness at width 2k−1 for k ≥ 4.
* EvenRows.extendLaw propagates sharpness by any uniform period block.
* Ten.exactTenAll handles every width, Twelve.exactTwelve handles n ≥ 12,
  and Fourteen.exactFourteen handles n ≥ 14 except n = 17.
* Each optimal_iff characterizes rectangle minimizers in the stated range.''')
for name in ['Algebra','Transpose','Shift']:
    pre+=Path(name+'.lean').read_text().split('\n',1)[1]+'\n'
pre=pre.replace('theorem residueMass','''/-- The ordinary convexity bound, valid also on uncorrected residues. -/
theorem plainBound (k t : Nat) (x : Grid) :
    let q := x.length * massK k / slots k
    slots k * B q (t+2) + (x.length * massK k - slots k * q) * B q (t+1) ≤
      copies k t x := by
  have h := (universal k x.length _ 0 t (Nat.mul_div_le _ _) (.inl rfl) x rfl).1
  simpa only [value, Nat.zero_mul, Nat.add_zero] using h

theorem residueMass''')
def make(k,name):
    p=4*k-2
    d=k-1
    a=2*k
    b=a+p
    orig=(ft if k==7 else old).split('namespace EvenRows.'+name+'\n',1)[1]
    seed=orig[orig.index('def seed'):orig.index('theorem starts')]
    width=''
    index=f'(i.val+{a})'
    basecase=f'''have z := starts ⟨n-{a}, by omega⟩
      simpa [Nat.sub_add_cancel h] using z'''
    if k==7:
        width=orig[orig.index('/-- The entry'):orig.index('def seed')]
        index='(width i.val)'
        basecase=orig.split('    · have z := starts ')[1].split('\n    · have z := extend')[0]
        basecase='have z := starts '+basecase
    condition=orig.split('def build (n : Nat) : Grid :=\n  ')[1].split('\n')[0]
    ne=' (hne : n ≠ 17)' if k==7 else ''
    exc=' hne' if k==7 else ''
    rec=' (by omega)' if k==7 else ''
    return f'''namespace EvenRows.{name}
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

{width}{seed}theorem starts : ∀ i : Fin {p}, lawProfile {k} {index} (seed {index}) := by
  decide +kernel

def build (n : Nat) : Grid :=
  {condition}

theorem good (n : Nat) (h : {a} ≤ n){ne} : lawProfile {k} n (build n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · {basecase}
    · have z := extendLaw (d := {d}) (y := seed {p})
        (ih (n-{p}) (by omega) (by omega){rec}) (by decide) (by decide +kernel)
      change lawProfile {k} ({p}+(n-{p})) (seed {p} ++ build (n-{p})) at z
      rwa [Nat.add_sub_of_le (show {p} ≤ n by omega)] at z

/-- One colouring simultaneously minimizes every target size t+2 in this range. -/
theorem exact{name} (n t : Nat) (h : {a} ≤ n){ne} :
    (build n).length = n ∧ copies {k} t (build n) = formula {k} n t ∧
    ∀ x : Grid, x.length = n → formula {k} n t ≤ copies {k} t x := by
  have p := good n h{exc}
  have l := p
  simp only [lawProfile, profile, Bool.and_eq_true, beq_iff_eq] at l
  exact ⟨l.1.1.1, (formulaBound {k} n t _ l.1.1.1).2 p, fun x hx => (formulaBound {k} n t x hx).1⟩

theorem optimal_iff (n : Nat) (h : {a} ≤ n){ne} (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies {k} 0 x ≤ copies {k} 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies {k} t x ≤ copies {k} t y) := by
  obtain ⟨l,e,_⟩ := exact{name} n 0 h{exc}
  have hp : 0 < anchor {k} n := by
    unfold anchor
    rw [show slots {k} = {k*p} by decide, show massK {k} = {k*d} by decide]
    dsimp only
    split <;> omega
  exact optimal_of_sharp hp l e x hx

end EvenRows.{name}

'''
s=old[old.index('namespace EvenRows\nset_option maxHeartbeats 5000000'):old.index('namespace EvenRows.Twelve\n')]
s=s[:s.index('theorem tiny')]+'''theorem tiny (x : Grid) : rectangles x.length ≤ copies 5 0 x := by
  have u := transposeBound 5 x.length 1 x rfl
  have v := transposeBound 5 x.length 2 x rfl
  rw [show B (1+1) 2 = 1 by decide, show 5+5 = (10 : Nat) by rfl] at u
  rw [show B (2+1) 2 = 3 by decide, show 5+5 = (10 : Nat) by rfl] at v
  unfold rectangles
  omega

'''+s[s.index('def short'):]
s=s.replace('else score n t','else formula 5 n t').replace('tiny x (by omega)','tiny x')
result=pre+make(5,'Ten')+s+make(6,'Twelve')+make(7,'Fourteen')
heads=['formulaBound','residueBound','oddBound','all_iff_rectangles','boundaryObstruction','extendLaw','nextBound','Ten.exactTenAll','Twelve.exactTwelve','Fourteen.exactFourteen','Ten.optimal_iff','Twelve.optimal_iff','Fourteen.optimal_iff']
result+=''.join('#print axioms EvenRows.'+h+'\n' for h in heads)
(Path('dev')/mod).write_text(result)
stub=re.sub(r'(theorem starts : .*? := by\n)  decide \+kernel',r'\1  sorry',result)
Path('Stub.lean').write_text(stub)
