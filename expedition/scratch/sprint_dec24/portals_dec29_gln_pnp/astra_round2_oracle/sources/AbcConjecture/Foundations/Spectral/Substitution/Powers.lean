module

public import AbcConjecture.Foundations.Spectral.Substitution.Approximants

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace Subst

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem abs_tensorPow_le {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ) (z : ∀ v, Fin n → X v) :
    |(pw n x z : ℝ)| ≤ M ^ n := by
  rw [pw, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exists_abs_le_exp (x : (∀ v, X v) → ℚ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  have := single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|)]

omit [DecidableEq V] in
theorem prod_card_le_exp {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  refine le_trans ?_ (Real.exp_le_exp.2 hX)
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun v _ => Real.le_exp_log _

theorem card_pi_fin_prod_le_exp {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, mul_comm _ (l : ℝ), Real.exp_nat_mul, two_mul, Real.exp_add]
  gcongr
  exacts [prod_card_le_exp hX, prod_card_le_exp hY]

omit [DecidableEq V] in
theorem sum_log_card_fin_fun_le {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hN l.cast_nonneg

end Subst

namespace PFun.Near

variable {F : PFun P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem near_tensorPow_kronecker {l : ℕ} (H : F.Near (pw l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b) {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.Near (pw l (AbcFoundations.kr x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (at' b y)) := by
  rw [← F.pow]
  exact (H.kr (hb.pw l) (Subst.abs_tensorPow_le hβ l)).sub (fun _ w => (fun i => (w i).1, fun i => (w i).2))
    fun _ => prod_mul_distrib

theorem pad {m r l ϱ : ℕ} (H : F.Near (pw m x) y θ δ h s) (hx : Integral x) {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) : F.Near (pw l (pw ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (at' x y)) := by
  let e : Fin m ⊕ Fin r ≃ Fin l × Fin ϱ := Fintype.equivOfCardEq (by simpa using hm)
  rw [← F.pow]
  refine (H.kr (hx.pw r) (Subst.abs_tensorPow_le hM r)).sub
    (fun _ w => (fun i => w (e (.inl i)).1 (e (.inl i)).2, fun i => w (e (.inr i)).1 (e (.inr i)).2)) fun z => ?_
  simp only [pw, AbcFoundations.kr]
  rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]

theorem of_approxMod1 {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : ApproxMod1 θ acc J S x)
    (H : ∀ θ', F.Near x y θ' δ h s) : F.Near S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, hA⟩ := hS
  simpa only [Fintype.card_fin] using sum (fun j => (H (2 ^ k j)⁻¹).signImage (A j)) (H 0).nonneg (Z₀ := Z)
    fun z => by simpa only [div_eq_inv_mul] using hA z

end PFun.Near

end AbcFoundations
