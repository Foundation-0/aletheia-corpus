module
public import FoldFinish

@[expose] public section
/-! Unconditional specialization at the chart budget. The length restrictions
belong to the original finite statements. No chart or certificate premise remains. -/
open FoldChart FoldScale IntervalCut

theorem familyJ : FoldEnvelope.Family FoldChart.J_budget :=
  FamilyJ.family_of_rows FoldFinish.rows

theorem everyLength (N : Nat) (hn : 0<N) :
    ∃ (t : Nat) (G : Nat → Nat), 0<t ∧ N≤FoldEnvelope.cap t ∧
      (t=1 ∨ FoldEnvelope.cap (t-1)<N) ∧ IsIndicator G ∧ Supported N G ∧ APFree G ∧
      N ≤ 204*J_budget*t*2^(80*s*t)*total G N :=
  FoldEnvelope.everyLength J_budget_pos familyJ N hn

theorem eventual (N : Nat) (large : FoldEnvelope.cap (FoldBinary.cutoff J_budget)<N) :
    ∃ (E U : Nat) (G : Nat → Nat), 2^E<N ∧ 10000^2*U^2 < 25049^2*E ∧
      IsIndicator G ∧ Supported N G ∧ APFree G ∧ N ≤ 2^U * total G N :=
  FoldBinary.eventual J_budget_pos familyJ N large

#check familyJ
#check everyLength
#check eventual
#print axioms familyJ
#print axioms everyLength
#print axioms eventual