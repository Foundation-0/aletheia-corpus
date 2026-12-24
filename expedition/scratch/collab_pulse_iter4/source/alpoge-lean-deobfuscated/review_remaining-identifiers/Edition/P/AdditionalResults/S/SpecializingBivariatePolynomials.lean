/- Reading edition
Defines germ homogenization of a bivariate polynomial along germ pairs A, B, proves
representative arithmetic, and shows the specialized polynomial is nonzero for generic
pairs and vanishes at related roots.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P.SectorCovers

open Filter Topology Polynomial

noncomputable section

theorem rep_eventuallyEq_of_coe (f : analyticGerms) (g : ℂ → ℂ) (h : ((g : ℂ → ℂ) : ComplexGerm) = (f : ComplexGerm)) :
    germRepresentative f =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (by rw [germ_out_eq, h])

theorem rep_add (f g : analyticGerms) : germRepresentative (f + g) =ᶠ[𝓝 0] germRepresentative f + germRepresentative g :=
  rep_eventuallyEq_of_coe _ _ (by rw [Germ.coe_add, germ_out_eq, germ_out_eq]; rfl)

theorem rep_mul (f g : analyticGerms) : germRepresentative (f * g) =ᶠ[𝓝 0] germRepresentative f * germRepresentative g :=
  rep_eventuallyEq_of_coe _ _ (by rw [Germ.coe_mul, germ_out_eq, germ_out_eq]; rfl)

theorem rep_pow (f : analyticGerms) (k : ℕ) : germRepresentative (f ^ k) =ᶠ[𝓝 0] germRepresentative f ^ k :=
  rep_eventuallyEq_of_coe _ _ (by rw [Germ.coe_pow, germ_out_eq]; exact (SubmonoidClass.coe_pow f k).symm)

theorem rep_const (c : ℂ) : germRepresentative (analyticGerms.const c) =ᶠ[𝓝 0] fun _ => c := rep_eventuallyEq_of_coe _ _ rfl

theorem rep_zero : germRepresentative (0 : analyticGerms) =ᶠ[𝓝 0] 0 := rep_eventuallyEq_of_coe _ _ rfl

theorem rep_sum {ι : Type*} (s : Finset ι) (f : ι → analyticGerms) :
    germRepresentative (∑ i ∈ s, f i) =ᶠ[𝓝 0] ∑ i ∈ s, germRepresentative (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rep_add _ _).trans (EventuallyEq.add EventuallyEq.rfl ih)

def hdeg (G : Polynomial (Polynomial ℂ)) : ℕ :=
  ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).natDegree

theorem coeff_natDegree_le_totalDeg (G : Polynomial (Polynomial ℂ)) (j : ℕ) :
    (G.coeff j).natDegree ≤ hdeg G := by
  by_cases hj : j ≤ G.natDegree
  · exact Finset.single_le_sum (f := fun j => (G.coeff j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

def homogenizeEval (p : Polynomial ℂ) (D : ℕ) (a b : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (D + 1), p.coeff l * a ^ l * b ^ (D - l)

theorem scaling_eq_pow_mul_eval (p : Polynomial ℂ) (D : ℕ) (hp : p.natDegree ≤ D) (a b : ℂ) (hb : b ≠ 0) :
    homogenizeEval p D a b = b ^ D * p.eval (a / b) := by
  rw [homogenizeEval, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [← pow_sub_mul_pow b hl', div_pow]
  field_simp

def hMonoEq (p : Polynomial ℂ) (D : ℕ) (A B : analyticGerms) : analyticGerms :=
  ∑ l ∈ Finset.range (D + 1), analyticGerms.const (p.coeff l) * A ^ l * B ^ (D - l)

theorem rep_germHomogenize (p : Polynomial ℂ) (D : ℕ) (A B : analyticGerms) :
    germRepresentative (hMonoEq p D A B) =ᶠ[𝓝 0] fun t => homogenizeEval p D (germRepresentative A t) (germRepresentative B t) := by
  have hEventuallyTermEq : ∀ l ∈ Finset.range (D + 1),
      ∀ᶠ t in 𝓝 (0 : ℂ), germRepresentative (analyticGerms.const (p.coeff l) * A ^ l * B ^ (D - l)) t =
        p.coeff l * germRepresentative A t ^ l * germRepresentative B t ^ (D - l) := by
    intro l _
    filter_upwards [rep_mul (analyticGerms.const (p.coeff l) * A ^ l) (B ^ (D - l)),
      rep_mul (analyticGerms.const (p.coeff l)) (A ^ l), rep_const (p.coeff l), rep_pow A l,
      rep_pow B (D - l)] with t h1 h2 h3 h4 h5
    simp only [Pi.mul_apply, Pi.pow_apply] at h1 h2 h4 h5
    rw [h1, h2, h3, h4, h5]
  filter_upwards [rep_sum (Finset.range (D + 1))
      (fun l => analyticGerms.const (p.coeff l) * A ^ l * B ^ (D - l)),
    (Filter.eventually_all_finset _).2 hEventuallyTermEq] with t h1 h2
  rw [hMonoEq, h1, Finset.sum_apply, homogenizeEval]
  exact Finset.sum_congr rfl h2

def homogenizeCoefficients (G : Polynomial (Polynomial ℂ)) (A B : analyticGerms) : Polynomial analyticGerms :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.C (hMonoEq (G.coeff j) (hdeg G) A B) * X ^ j

theorem specializePoly_coeff (G : Polynomial (Polynomial ℂ)) (A B : analyticGerms) (j : ℕ) :
    (homogenizeCoefficients G A B).coeff j = if j ≤ G.natDegree then hMonoEq (G.coeff j) (hdeg G) A B else 0 := by
  simp only [homogenizeCoefficients, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem specializePoly_natDegree_le (G : Polynomial (Polynomial ℂ)) (A B : analyticGerms) :
    (homogenizeCoefficients G A B).natDegree ≤ G.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [specializePoly_coeff, if_neg (not_le.mpr hN)]

def IsGenericPair (A B : analyticGerms) : Prop :=
  ∀ p : Polynomial ℂ, p ≠ 0 → ∃ᶠ t in 𝓝 (0 : ℂ), germRepresentative B t ≠ 0 ∧ p.eval (germRepresentative A t / germRepresentative B t) ≠ 0

theorem germHomogenize_ne_zero {A B : analyticGerms} (hGenericPair : IsGenericPair A B) {p : Polynomial ℂ} (hp : p ≠ 0) {D : ℕ}
    (hD : p.natDegree ≤ D) : hMonoEq p D A B ≠ 0 := by
  intro h0
  have h1 := rep_germHomogenize p D A B
  rw [h0] at h1
  obtain ⟨t, ⟨hb, htCond⟩, h2⟩ := ((hGenericPair p hp).and_eventually (h1.symm.trans rep_zero)).exists
  simp only [Pi.zero_apply] at h2
  rw [scaling_eq_pow_mul_eval p D hD _ _ hb] at h2
  exact mul_ne_zero (pow_ne_zero D hb) htCond h2

theorem specializePoly_ne_zero {A B : analyticGerms} (hGenericPair : IsGenericPair A B) {G : Polynomial (Polynomial ℂ)} (hG : G ≠ 0) :
    homogenizeCoefficients G A B ≠ 0 := by
  intro h
  have h1 := congrArg (fun F => Polynomial.coeff F G.natDegree) h
  simp only [specializePoly_coeff, le_refl, if_true, coeff_zero] at h1
  exact germHomogenize_ne_zero hGenericPair (leadingCoeff_ne_zero.mpr hG) (coeff_natDegree_le_totalDeg G _) h1

theorem specializePoly_root_of_eval (G : Polynomial (Polynomial ℂ)) (A B : analyticGerms) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x y : ℂ, germRepresentative B t ≠ 0 → x = germRepresentative A t / germRepresentative B t → evalEval x y G = 0 →
      (specializeCoefficients (homogenizeCoefficients G A B) t).IsRoot y := by
  have hj : ∀ j ∈ Finset.range (G.natDegree + 1), ∀ᶠ t in 𝓝 (0 : ℂ),
      germRepresentative ((homogenizeCoefficients G A B).coeff j) t = homogenizeEval (G.coeff j) (hdeg G) (germRepresentative A t) (germRepresentative B t) := by
    intro j hj
    rw [specializePoly_coeff, if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    exact rep_germHomogenize _ _ _ _
  filter_upwards [(Filter.eventually_all_finset _).2 hj, rep_zero] with t h1 h0 x y hb hx hG
  have hSubstFormula := specializePoly_natDegree_le G A B
  have e1 : (specializeCoefficients (homogenizeCoefficients G A B) t).eval y =
      ∑ j ∈ Finset.range (G.natDegree + 1), germRepresentative ((homogenizeCoefficients G A B).coeff j) t * y ^ j := by
    rw [specializeCoefficients, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hSubstFormula)) ?_
    intro j _ hj
    have : (homogenizeCoefficients G A B).natDegree < j := by
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [coeff_eq_zero_of_natDegree_lt this, h0, Pi.zero_apply, zero_mul]
  have e2 : evalEval x y G =
      ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).eval x * y ^ j := by
    rw [evalEval, eval_eq_sum_range (p := G), eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow]
  show (specializeCoefficients (homogenizeCoefficients G A B) t).eval y = 0
  rw [e1, Finset.sum_congr rfl (fun j hj => by rw [h1 j hj])]
  have hSumEqScaledEval : ∑ j ∈ Finset.range (G.natDegree + 1),
      homogenizeEval (G.coeff j) (hdeg G) (germRepresentative A t) (germRepresentative B t) * y ^ j = germRepresentative B t ^ hdeg G * evalEval x y G := by
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [scaling_eq_pow_mul_eval _ _ (coeff_natDegree_le_totalDeg G j) _ _ hb, hx]
    ring
  rw [hSumEqScaledEval, hG, mul_zero]

end

end ModularUnlikelyIntersections.P.SectorCovers
