s=open('PosDiffBounds.lean').read()
t="/-- The exponent 1/2 is optimal."
if s.count(t)!=1: raise RuntimeError
s=s.replace(t,"""/-- Dimension one, upper bound: an `m`-element set with `|D_+| <= m`. -/
theorem dim_one_upper (m : Nat) : ∃ A B : List (V 0), A.Nodup ∧ Covers 0 A B ∧
    A.length = m ∧ B.length = m :=
  ⟨S m 0, D m 0, nodup_S m 0, covers_SD m 0, (List.length_map _).trans List.length_range,
    (List.length_map _).trans List.length_range⟩

"""+t)
s=s.replace("#print axioms upper_bound","#print axioms dim_one_upper\n#print axioms upper_bound")
open('PosDiffBounds.lean','w').write(s)
