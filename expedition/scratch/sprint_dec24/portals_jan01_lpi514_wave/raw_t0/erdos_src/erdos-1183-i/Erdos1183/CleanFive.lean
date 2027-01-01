import Erdos1183.CleanFinite

/-!
Five arbitrary observed sites suffice to count full words and activity
classes even when the step varies. The exponent below is intentionally
coarse and uniform in both moduli.
-/
namespace Erdos1183.Fast
open Finset

variable {P Q M s d e n m : ℕ} {S : Finset ℕ} {t : Fin 5 → Fin s}

def fullCoeffs (P Q n d : ℕ) : Fin 5 → ZMod Q :=
  ![coeff P Q d n 0, coeff P Q d n 1, coeff P Q d n 2,
    coeff P Q d n 3, (d : ZMod Q)^4]

def binCoeffs (Q M n d : ℕ) : Fin 5 → ZMod M :=
  ![stepBin Q M n, stepBin Q M d, 0, 0, 0]

theorem row_full (hp : 0 < P) (Q M n d : ℕ) (i : Fin s) :
    (row P Q M s n d i).1 = (phaseCarry P Q s n d i : ZMod Q) +
      poly (fullCoeffs P Q n d) i.val := by
  rw [row_first hp, poly_four, poly, Fin.sum_univ_five]
  change _ = _ + ((i.val : ZMod Q)^0 * coeff P Q d n 0 +
    (i.val : ZMod Q)^1 * coeff P Q d n 1 + (i.val : ZMod Q)^2 * coeff P Q d n 2 +
    (i.val : ZMod Q)^3 * coeff P Q d n 3 + (i.val : ZMod Q)^4 * (d : ZMod Q)^4)
  rw [pow_zero, one_mul, pow_one, add_assoc]

theorem row_aux (hq : 0 < Q) (P M n d : ℕ) (i : Fin s) :
    (row P Q M s n d i).2 = (binCarry Q M s n d i : ZMod M) +
      poly (binCoeffs Q M n d) i.val := by
  rw [row_second hq, poly, Fin.sum_univ_five]
  change _ = _ + ((i.val : ZMod M)^0 * stepBin Q M n + (i.val : ZMod M)^1 * stepBin Q M d +
    (i.val : ZMod M)^2 * 0 + (i.val : ZMod M)^3 * 0 + (i.val : ZMod M)^4 * 0)
  simp [add_assoc]

abbrev InterpLabel (t : Fin 5 → Fin s) := Fin 5 → Fin (spacing (site t))

abbrev FiveLabel (t : Fin 5 → Fin s) :=
  CarryLabel s 4 × CarryLabel s 2 × InterpLabel t × InterpLabel t × Fin 3

def fiveTag (P Q M : ℕ) [NeZero Q] [NeZero M] (ht : StrictMono t)
    (x : ℕ × ℕ) : FiveLabel t :=
  (phaseTag P Q s x.1 x.2, binTag Q M s x.1 x.2,
    vectorTag (site_mono ht) (fullCoeffs P Q x.1 x.2),
    vectorTag (site_mono ht) (binCoeffs Q M x.1 x.2),
    ⟨level P x.2 - 1, by have := mem_Icc.mp (level_range P x.2); omega⟩)

def fiveBudget (s : ℕ) := anchorBudget s * interpBudget s 5 ^ 2 * 3

theorem fiveTag_card (ht : StrictMono t) :
    Fintype.card (FiveLabel t) ≤ fiveBudget s := by
  have h := interp_card ht (Nat.zero_lt_of_lt (t 0).isLt)
  unfold FiveLabel CarryLabel InterpLabel fiveBudget anchorBudget
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, momentTag_card, momentTag_card, sq]
  simp only [mul_assoc]
  gcongr

theorem five_recover [NeZero Q] [NeZero M] (hp : 0 < P) (ht : StrictMono t)
    (hw : ∀ i, row P Q M s n d (t i) = row P Q M s m e (t i))
    (hc : fiveTag P Q M ht (n,d) = fiveTag P Q M ht (m,e)) :
    row P Q M s n d = row P Q M s m e ∧ d^4 ≡ e^4 [MOD Q] ∧ level P d = level P e := by
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj hc
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h₁
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₃
  have hq := NeZero.pos Q
  have he : fullCoeffs P Q n d = fullCoeffs P Q m e := by
    apply observe_inj (site_mono ht) _ h₂
    funext i
    rw [observe_eq_sum, observe_eq_sum]
    have h := congrArg Prod.fst (hw i)
    rw [row_full hp, row_full hp, phaseCarry_eq h₀] at h
    exact add_left_cancel h
  have hz : binCoeffs Q M n d = binCoeffs Q M m e := by
    apply observe_inj (site_mono ht) _ h₃
    funext i
    rw [observe_eq_sum, observe_eq_sum]
    have h := congrArg Prod.snd (hw i)
    rw [row_aux hq, row_aux hq, binCarry_eq h₁] at h
    exact add_left_cancel h
  refine ⟨?_,?_,?_⟩
  · funext i
    apply Prod.ext
    · rw [row_full hp, row_full hp, phaseCarry_eq h₀, he]
    · rw [row_aux hq, row_aux hq, binCarry_eq h₁, hz]
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, Nat.cast_pow]
    exact congrFun he 4
  · have he' : level P d - 1 = level P e - 1 := congrArg Fin.val h₄
    have hd := mem_Icc.mp (level_range P d)
    have he'' := mem_Icc.mp (level_range P e)
    omega

def classified (P : ℕ) (S : Finset ℕ) (s : ℕ) (x : ℕ × ℕ) :=
  (code P S s x.1 x.2, active S x.2, level P x.2)

theorem five_count (hp : 0 < P) (hs : ∀ p ∈ S, p.Prime) (ht : StrictMono t)
    (T : Finset (ℕ × ℕ))
    (hw : ∀ x ∈ T, ∀ y ∈ T, ∀ i,
      code P S s x.1 x.2 (t i) = code P S s y.1 y.2 (t i)) :
    (T.image (classified P S s)).card ≤ fiveBudget s := by
  let _ : NeZero (modulus S) := ⟨(mod_pos hs).ne'⟩
  let _ : NeZero (phaseBins S) := ⟨by unfold phaseBins; positivity⟩
  refine le_trans ?_ (fiveTag_card ht)
  rw [← card_univ]
  apply card_image_by_tag T _ _ (fiveTag P (modulus S) (phaseBins S) ht)
    (fun _ _ => mem_univ _)
  intro x hx y hy he
  obtain ⟨ha,hb,hc⟩ := five_recover hp ht (hw x hx y hy) he
  exact Prod.ext ha (Prod.ext (fourth_activity hs hb) hc)

end Erdos1183.Fast
