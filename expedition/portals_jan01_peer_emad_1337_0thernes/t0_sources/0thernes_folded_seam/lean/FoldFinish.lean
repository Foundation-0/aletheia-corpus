module
public import FoldIntegral
public import FoldShort

@[expose] public section
namespace FoldFinish
open FoldChart FoldTableBridge FoldSpline FoldMass FoldRows FoldBranch FoldBand FoldPayCheck FoldShort FoldSmall FoldCurve FoldCharges FoldFunding FoldScale FoldAngle FoldRat
set_option maxHeartbeats 800000

theorem select_bucket {ks : List Nat} {i j k : Nat} (h : Buckets i ks) (hk : ks[j]? = some k) :
    Bucket (i+j) k := by
  induction ks generalizing i j with
  | nil => simp at hk
  | cons x xs ih =>
    rw [Buckets] at h
    cases j with
    | zero => simp at hk; subst k; exact h.1
    | succ j =>
      rw [show i+(j+1)=(i+1)+j by omega]
      exact ih h.2 (by simpa using hk)

def reward (q : Rat) := bands width amounts (486/1000) q

theorem end_short : 486/1000+(amounts.length:Rat)*width = 522/1000 := by decide +kernel
theorem reward_zero {q : Rat} (h : ¬ (486/1000+eta < q ∧ q < 522/1000-eta)) : reward q = 0 :=
  outside _ _ _ _ (by unfold width; grind) (by rw [end_short]; exact h)

theorem angular_paid : FoldLocal.Seam reward := by
  intro q hq
  by_cases hz : reward q = 0
  · rw [hz]
    intro c hc z
    have h0 (i : Nat) (_ : i < B) : (0:Rat) ≤ angular D q (grid c z i) := by
      rw [sheet_formula]
      unfold sheetValue
      split <;> exact FoldRect.sheet_nn hq _ _
    have h1 := rtotal_mono (fun _ => 0) _ _ h0
    rw [rtotal_const,Rat.mul_zero] at h1
    rw [Rat.mul_zero]; exact h1
  · obtain ⟨j,k,hj,h1,h2,h3⟩ := FoldFinite.inside amounts (486/1000) q (d:=width)
      (by decide +kernel) hz
    have hu : j < amounts.length := by
      apply Classical.byContradiction; intro hn
      rw [List.getElem?_eq_none (by omega)] at hj; contradiction
    rw [show amounts.length = 16 by decide +kernel] at hu
    have hj' : (j:Rat) ≤ 15 := by exact_mod_cast (show j ≤ 15 by omega)
    have hn : 0 ≤ (j:Rat) := Rat.natCast_nonneg
    have hb := select_bucket checked hj
    rw [Nat.zero_add] at hb
    unfold reward; rw [h3]
    apply FoldIntegral.angular_row hq
    apply between (FoldPieces.valid hq) _ _ _ _ hb.1 hb.2
    all_goals
      simp only [FoldCharges.Valid,rj,width,eta] at h1 h2 ⊢
      push_cast
      grind

theorem split_large (y : Rat) :
    paidPiece P_rat ZL (-d1) (-d1) (486/1000) y +
    paidPiece P_rat ZH (-d1) (522/1000) (736/1000) y +
    T (liftFrom (-d1) y) + reward (liftFrom (-d1) y) = enlarged P_rat T reward y := by
  simp only [paidPiece,piece,enlarged,decide_eq_true_eq]
  have he : 0 < eta := by unfold eta; grind
  have hs := @reward_zero (liftFrom (-d1) y)
  have ht := @T_zero (liftFrom (-d1) y)
  grind

theorem outer : Row (enlarged P_rat T reward) 1 := by
  have hl := direct (lo := -d1) (a := -d1) (b := 486/1000) (by decide +kernel)
    Rat.le_refl (by decide +kernel) (by decide +kernel)
  have hh := reflected (lo := -d1) (a := 522/1000) (b := 736/1000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ht := band_lower (d:=dh) (by decide +kernel) FoldWitness.restricted (-d1) (736/1000)
    (by decide +kernel) (by rw [endT]; decide +kernel)
  have hs := band_lower (d:=width) (by decide +kernel) amounts (-d1) (486/1000)
    (by decide +kernel) (by rw [end_short]; decide +kernel)
  have h1 := hl.weaken direct_pay (g:=paidPiece P_rat ZL (-d1) (-d1) (486/1000)) (fun _ => Rat.le_refl)
  have h2 := hh.weaken high_pay (g:=paidPiece P_rat ZH (-d1) (522/1000) (736/1000)) (fun _ => Rat.le_refl)
  have h := ((h1.add h2).add ht).add hs
  apply (h.weaken Rat.le_refl _).row budget
  intro y
  rw [← split_large]
  exact Rat.le_refl

theorem rows : Rows P_rat D T reward :=
  ⟨fun _ h => (P_rat_bounds h.1).2, P_rat_one_of_ge_p_star (by decide +kernel),
   FoldLocal.ordinary_row, forced, FoldOuter.restricted_row, angular_paid, outer⟩

end FoldFinish

#print axioms FoldFinish.angular_paid
#print axioms FoldFinish.outer
#print axioms FoldFinish.rows
