import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P.LocalBranches

open Filter Topology Polynomial

noncomputable section

theorem fn_of_germ (f : O) (g : ℂ → ℂ) (h : ((g : ℂ → ℂ) : G0) = (f : G0)) :
    fn f =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (by rw [fn_germ, h])

theorem fn_add' (f g : O) : fn (f + g) =ᶠ[𝓝 0] fn f + fn g :=
  fn_of_germ _ _ (by rw [Germ.coe_add, fn_germ, fn_germ]; rfl)

theorem fn_mul' (f g : O) : fn (f * g) =ᶠ[𝓝 0] fn f * fn g :=
  fn_of_germ _ _ (by rw [Germ.coe_mul, fn_germ, fn_germ]; rfl)

theorem fn_pow' (f : O) (k : ℕ) : fn (f ^ k) =ᶠ[𝓝 0] fn f ^ k :=
  fn_of_germ _ _ (by rw [Germ.coe_pow, fn_germ]; exact (SubmonoidClass.coe_pow f k).symm)

theorem fn_const' (c : ℂ) : fn (O.const c) =ᶠ[𝓝 0] fun _ => c := fn_of_germ _ _ rfl

theorem fn_zero' : fn (0 : O) =ᶠ[𝓝 0] 0 := fn_of_germ _ _ rfl

theorem fn_sum' {ι : Type*} (s : Finset ι) (f : ι → O) :
    fn (∑ i ∈ s, f i) =ᶠ[𝓝 0] ∑ i ∈ s, fn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fn_zero'
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (fn_add' _ _).trans (EventuallyEq.add EventuallyEq.rfl ih)

def hdeg (G : Polynomial (Polynomial ℂ)) : ℕ :=
  ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).natDegree

theorem natDegree_coeff_le_homogDegree (G : Polynomial (Polynomial ℂ)) (j : ℕ) :
    (G.coeff j).natDegree ≤ hdeg G := by
  by_cases hj : j ≤ G.natDegree
  · exact Finset.single_le_sum (f := fun j => (G.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

def hc (p : Polynomial ℂ) (D : ℕ) (a b : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (D + 1), p.coeff l * a ^ l * b ^ (D - l)

theorem hc_eq (p : Polynomial ℂ) (D : ℕ) (hp : p.natDegree ≤ D) (a b : ℂ) (hb : b ≠ 0) :
    hc p D a b = b ^ D * p.eval (a / b) := by
  rw [hc, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← pow_sub_mul_pow b hl', div_pow]
  field_simp

def hcG (p : Polynomial ℂ) (D : ℕ) (A B : O) : O :=
  ∑ l ∈ Finset.range (D + 1), O.const (p.coeff l) * A ^ l * B ^ (D - l)

theorem fn_hcG (p : Polynomial ℂ) (D : ℕ) (A B : O) :
    fn (hcG p D A B) =ᶠ[𝓝 0] fun t => hc p D (fn A t) (fn B t) := by
  have hterm : ∀ l ∈ Finset.range (D + 1),
      ∀ᶠ t in 𝓝 (0 : ℂ), fn (O.const (p.coeff l) * A ^ l * B ^ (D - l)) t =
        p.coeff l * fn A t ^ l * fn B t ^ (D - l) := by
    intro l _
    filter_upwards [fn_mul' (O.const (p.coeff l) * A ^ l) (B ^ (D - l)),
      fn_mul' (O.const (p.coeff l)) (A ^ l), fn_const' (p.coeff l), fn_pow' A l,
      fn_pow' B (D - l)] with t h1 h2 h3 h4 h5
    simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2 h4 h5
    rw [h1, h2, h3, h4, h5]
  filter_upwards [fn_sum' (Finset.range (D + 1))
      (fun l => O.const (p.coeff l) * A ^ l * B ^ (D - l)),
    (Filter.eventually_all_finset _).2 hterm] with t h1 h2
  rw [hcG, h1, Finset.sum_apply, hc]
  exact Finset.sum_congr rfl h2

def homogenisedPolynomial (G : Polynomial (Polynomial ℂ)) (A B : O) : Polynomial O :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.C (hcG (G.coeff j) (hdeg G) A B) * X ^ j

theorem homogenisedPolynomial_coeff (G : Polynomial (Polynomial ℂ)) (A B : O) (j : ℕ) :
    (homogenisedPolynomial G A B).coeff j = if j ≤ G.natDegree then hcG (G.coeff j) (hdeg G) A B else 0 := by
  simp only [homogenisedPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem natDegree_homogenisedPolynomial_le (G : Polynomial (Polynomial ℂ)) (A B : O) :
    (homogenisedPolynomial G A B).natDegree ≤ G.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [homogenisedPolynomial_coeff, if_neg (not_le.mpr hN)]

def IsNondegenerateQuotient (A B : O) : Prop :=
  ∀ p : Polynomial ℂ, p ≠ 0 → ∃ᶠ t in 𝓝 (0 : ℂ), fn B t ≠ 0 ∧ p.eval (fn A t / fn B t) ≠ 0

theorem hcG_ne_zero {A B : O} (hND : IsNondegenerateQuotient A B) {p : Polynomial ℂ} (hp : p ≠ 0) {D : ℕ}
    (hD : p.natDegree ≤ D) : hcG p D A B ≠ 0 := by
  intro h0
  have h1 := fn_hcG p D A B
  rw [h0] at h1
  obtain ⟨t, ⟨hb, hev⟩, h2⟩ := ((hND p hp).and_eventually (h1.symm.trans fn_zero')).exists
  simp only [Pi.zero_apply] at h2
  rw [hc_eq p D hD _ _ hb] at h2
  exact mul_ne_zero (pow_ne_zero D hb) hev h2

theorem homogenisedPolynomial_ne_zero {A B : O} (hND : IsNondegenerateQuotient A B) {G : Polynomial (Polynomial ℂ)} (hG : G ≠ 0) :
    homogenisedPolynomial G A B ≠ 0 := by
  intro h
  have h1 := congrArg (fun F => Polynomial.coeff F G.natDegree) h
  simp only [homogenisedPolynomial_coeff, le_refl, if_true, coeff_zero] at h1
  exact hcG_ne_zero hND (leadingCoeff_ne_zero.mpr hG) (natDegree_coeff_le_homogDegree G _) h1

theorem isRoot_pev_homogenisedPolynomial (G : Polynomial (Polynomial ℂ)) (A B : O) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x y : ℂ, fn B t ≠ 0 → x = fn A t / fn B t → evalEval x y G = 0 →
      (evaluationAux (homogenisedPolynomial G A B) t).IsRoot y := by
  have hj : ∀ j ∈ Finset.range (G.natDegree + 1), ∀ᶠ t in 𝓝 (0 : ℂ),
      fn ((homogenisedPolynomial G A B).coeff j) t = hc (G.coeff j) (hdeg G) (fn A t) (fn B t) := by
    intro j hj
    rw [homogenisedPolynomial_coeff, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    exact fn_hcG _ _ _ _
  filter_upwards [(Filter.eventually_all_finset _).2 hj, fn_zero'] with t h1 h0 x y hb hx hG
  have hdF := natDegree_homogenisedPolynomial_le G A B
  have e1 : (evaluationAux (homogenisedPolynomial G A B) t).eval y =
      ∑ j ∈ Finset.range (G.natDegree + 1), fn ((homogenisedPolynomial G A B).coeff j) t * y ^ j := by
    rw [evaluationAux, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdF)) ?_
    intro j _ hj
    have : (homogenisedPolynomial G A B).natDegree < j := by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [coeff_eq_zero_of_natDegree_lt this, h0, Pi.zero_apply, zero_mul]
  have e2 : evalEval x y G =
      ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).eval x * y ^ j := by
    rw [evalEval, eval_eq_sum_range (p := G), eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow]
  show (evaluationAux (homogenisedPolynomial G A B) t).eval y = 0
  rw [e1, Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
  have e3 : ∑ j ∈ Finset.range (G.natDegree + 1),
      hc (G.coeff j) (hdeg G) (fn A t) (fn B t) * y ^ j = fn B t ^ hdeg G * evalEval x y G := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc_eq _ _ (natDegree_coeff_le_homogDegree G j) _ _ hb, hx]
    ring
  rw [e3, hG, mul_zero]

end

end ZilberPinkModularCurves.P.LocalBranches
