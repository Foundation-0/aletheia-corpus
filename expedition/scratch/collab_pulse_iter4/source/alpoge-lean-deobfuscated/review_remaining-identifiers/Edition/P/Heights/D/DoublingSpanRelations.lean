/- Reading edition
Relates spans of coordinate functions and their powers to images of homogeneous
polynomials. A homogeneous ideal containment then yields a doubling relation among spans,
iterated to powers of two with explicit degree bounds.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.ThreeTermBound
open MvPolynomial Submodule Matrix Pointwise
open Set (range)
theorem scale2 {S : Type} [CommMonoid S] {w v : S} {t d : ℕ} (h : w * v ^ t = v ^ (t + d)) (a : ℕ) {b : ℕ} (hb : t ≤ b) : w ^ a * v ^ b = v ^ (a * d + b) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, ih, show a * d + (t + e) = t + (a * d + e) by ring, pow_add, ← mul_assoc, h, ← pow_add]
    congr 1; ring
theorem le_tower_factorial_of_le_add {n R t : ℕ} (a1 : R + 65536 ≤ n) (ht : t ≤ n + R) : t ≤ (n ^ n ^ n ^ n ^ n).factorial := by
  have n0 : 0 < n := by omega
  have a3 : n ^ 2 ≤ n ^ n ^ n ^ n ^ n := Nat.pow_le_pow_right n0 (le_trans (by omega) (Nat.le_self_pow (Nat.pow_pos n0).ne' n))
  exact (le_trans (by nlinarith) a3).trans (Nat.self_le_factorial _)
variable {ι T : Type}
def hGramIntegral2 (y : T → ι → Q) : Submodule Q (T → Q) := span Q (range fun i z => y z i)
theorem span_monomials_eq_coordinateSpan_pow (e : ℕ) (y : T → ι → Q) : span Q (range fun w z => tensorPower e (y z) w) = hGramIntegral2 y ^ e := by
  rw [hGramIntegral2, span_pow]
  congr 1
  ext a
  rw [Set.mem_pow]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fun s => ⟨_, w s, rfl⟩, by rw [List.prod_ofFn]; exact funext fun z => Finset.prod_apply _ _ _⟩
  · rintro ⟨f, rfl⟩
    choose w hw using fun s => (f s).2
    refine ⟨w, ?_⟩
    rw [List.prod_ofFn]
    exact funext fun z => ((Finset.prod_apply _ _ _).trans (Finset.prod_congr rfl fun s _ => (congrFun (hw s) z).symm)).symm
def ev (y : T → ι → Q) : MvPolynomial ι Q →ₐ[Q] T → Q := aeval fun i z => y z i
theorem ev_apply (y : T → ι → Q) (P : MvPolynomial ι Q) (z : T) : ev y P z = eval (y z) P := by
  rw [← aeval_eq_eval]
  exact AlgHom.congr_fun (algHom_ext (f := (Pi.evalAlgHom Q (fun _ => Q) z).comp (ev y)) fun i => by simp [ev]) P
theorem map_homogeneous_eq_coordinateSpan_pow (y : T → ι → Q) (n : ℕ) : (homogeneousSubmodule ι Q n).map (ev y).toLinearMap = hGramIntegral2 y ^ n := by
  rw [← homogeneousSubmodule_one_pow, Submodule.map_pow, homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp, hGramIntegral2]
  congr 3
  exact funext fun i => aeval_X _ _
theorem hom (y : T → ι → Q) (N : Submodule Q (T → Q)) (D : ℕ) (S : Set (MvPolynomial ι Q)) (h : ∀ s ∈ S, ∃ i e, D = i + e ∧ s.IsHomogeneous e ∧ ∀ A : MvPolynomial ι Q, A.IsHomogeneous i → ev y (A * s) ∈ N)
    {P : MvPolynomial ι Q} (hP : P ∈ Ideal.span S) (hD : P.IsHomogeneous D) : ev y P ∈ N := by
  let _i := MvPolynomial.gradedAlgebra (σ := ι) (R := Q)
  have : ∀ A, ev y (DirectSum.decompose (homogeneousSubmodule ι Q) (A * P) D) ∈ N := by
    clear hD
    induction hP using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨i, e, rfl, he, hA⟩ := h s hs
      intro A
      rw [DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule ι Q) he]
      exact hA _ (DirectSum.decompose (homogeneousSubmodule ι Q) A i).2
    | zero => intro A; simp
    | add P P' _ _ a b =>
      intro A
      rw [mul_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add]
      exact add_mem (a A) (b A)
    | smul B P _ a => intro A; rw [smul_eq_mul, ← mul_assoc]; exact a _
  have := this 1
  rwa [one_mul, DirectSum.decompose_of_mem_same (homogeneousSubmodule ι Q) hD] at this
theorem isHomogeneous_prod_X {e : ℕ} (w : Fin e → ι) : (∏ s, X (w s) : MvPolynomial ι Q).IsHomogeneous e := by
  simpa using IsHomogeneous.prod Finset.univ (fun s => (X (w s) : MvPolynomial ι Q)) (fun _ => 1) fun s _ => isHomogeneous_X Q (w s)
variable [Fintype ι]
theorem exists_quartic_of_addition_law (L : BiquadraticMatrix ι) (j : ι × ι) : ∃ F : MvPolynomial ι Q, F.IsHomogeneous 4 ∧ ∀ (r : Q) y, eval (r • y) F = r ^ 4 * extendedGroupLaw L y y j := by
  refine ⟨∑ w : (Fin 2 → ι) × (Fin 2 → ι), C (L j w) * ((∏ s, X (w.1 s)) * ∏ s, X (w.2 s)), IsHomogeneous.sum _ _ _ fun w _ => ((isHomogeneous_prod_X w.1).mul (isHomogeneous_prod_X w.2)).C_mul _, fun r y => ?_⟩
  simp only [extendedGroupLaw, mulVec, dotProduct, toTensor2, tensorPower, map_sum, map_mul, eval_C, eval_X, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring
theorem exists_homogeneous_eval_eq_dotProduct {e : ℕ} (p : HomogeneousFormCoeffs e ι) : ∃ F : MvPolynomial ι Q, F.IsHomogeneous e ∧ ∀ y, eval y F = p ⬝ᵥ tensorPower e y :=
  ⟨∑ w, C (p w) * ∏ s, X (w s), IsHomogeneous.sum _ _ _ fun w _ => (isHomogeneous_prod_X w).C_mul _, fun y => by simp [dotProduct, tensorPower]⟩
variable [AddCommGroup T]
theorem exists_scaled_duplication_span_eq {n R β : ℕ} (finite_span_of_slot_degree_bounds : ∀ S : Set (MvPolynomial ι Q), (∀ P ∈ S, ∃ e ≤ R, P.IsHomogeneous e) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y = 0) →
    ∃ t ≤ n, ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span S) {x : T → ι → Q} {L : BiquadraticMatrix ι} (hAssignment2 : ProjectiveAdditionLaw x L) (hCutOut2 : CutOutByHomogeneousRelations β x) (le : β + 5 ≤ R) :
    ∃ t ≤ n + R, ∃ u : T → Q, (∀ z, u z ≠ 0) ∧ span Q {u} * hGramIntegral2 (fun z => x (2 • z)) * hGramIntegral2 x ^ t = hGramIntegral2 x ^ (t + 4) := by
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (hAssignment2.ne 0)
  choose c c0 hc using fun z => hAssignment2.add z z
  choose F hF heDoublePrimeEq using fun i => exists_quartic_of_addition_law L (i, o)
  have hEvalSmul : ∀ i (r : Q) z, eval (r • x z) (F i) = r ^ 4 * (c z * x 0 o * x (2 • z) i) := fun i r z => by
    rw [heDoublePrimeEq, hc z, sub_self, ← two_nsmul]
    simp only [Pi.smul_apply, smul_eq_mul, toTensor2]
    ring
  have hEvFun : ∀ i, ev x (F i) = (fun z => c z * x 0 o) * fun z => x (2 • z) i := fun i => funext fun z => by
    have := hEvalSmul i 1 z
    rw [one_smul, one_pow, one_mul] at this
    exact (ev_apply _ _ _).trans this
  obtain ⟨t, ht, hI⟩ := finite_span_of_slot_degree_bounds (range F ∪ {P | P.IsHomogeneous β ∧ ev x P = 0}) (by
    rintro _ (⟨i, rfl⟩ | h)
    exacts [⟨4, by omega, hF i⟩, ⟨β, by omega, h.1⟩]) fun y hy => by_contra fun hyNotMem => by
    obtain ⟨z, r, hrMem, rfl⟩ := hCutOut2 y hyNotMem fun p hp => by
      obtain ⟨G, hG, e⟩ := exists_homogeneous_eval_eq_dotProduct p
      exact (e y).symm.trans (hy _ (.inr ⟨hG, funext fun z => (ev_apply _ _ _).trans ((e _).trans (hp z))⟩))
    exact hAssignment2.ne (2 • z) (funext fun i => (mul_eq_zero.1 ((mul_eq_zero.1 ((hEvalSmul i r z).symm.trans (hy _ (.inl ⟨i, rfl⟩)))).resolve_left (pow_ne_zero _ hrMem))).resolve_left (mul_ne_zero (c0 z) ho))
  refine ⟨t + β, by omega, fun z => c z * x 0 o, fun z => mul_ne_zero (c0 z) ho, le_antisymm ?_ ?_⟩
  · rw [add_comm _ 4, pow_add (hGramIntegral2 x) 4]
    refine mul_le_mul' ?_ le_rfl
    rw [hGramIntegral2, span_mul_span, ← map_homogeneous_eq_coordinateSpan_pow]
    refine span_le.2 ?_
    rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact ⟨F i, hF i, hEvFun i⟩
  · rw [← map_homogeneous_eq_coordinateSpan_pow x (t + β + 4)]
    rintro _ ⟨P, hP, rfl⟩
    refine hom x _ (t + β + 4) _ ?_ (show P ∈ Ideal.span (range F ∪ {P | P.IsHomogeneous β ∧ ev x P = 0}) from ?_) hP
    · rintro _ (⟨i, rfl⟩ | h)
      · refine ⟨t + β, 4, rfl, hF i, fun A hA => ?_⟩
        rw [map_mul, hEvFun, mul_comm (ev x A)]
        exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (subset_span rfl) (subset_span ⟨i, rfl⟩)) ((map_homogeneous_eq_coordinateSpan_pow x _).le ⟨A, hA, rfl⟩)
      · exact ⟨t + 4, β, by ring, h.1, fun A _ => by rw [map_mul, h.2, mul_zero]; exact zero_mem _⟩
    · have hP : P ∈ homogeneousSubmodule ι Q (t + β + 4) := hP
      rw [← homogeneousSubmodule_one_pow, add_assoc, pow_add, homogeneousSubmodule_one_pow] at hP
      exact Submodule.mul_induction_on hP (fun m hm n _ => Ideal.mul_mem_right _ _ (hI m hm)) fun _ _ => add_mem
omit [Fintype ι] in
theorem iterate_doubling_span_relation {x : T → ι → Q} {t : ℕ} {u : T → Q} (u0 : ∀ z, u z ≠ 0) (h : span Q {u} * hGramIntegral2 (fun z => x (2 • z)) * hGramIntegral2 x ^ t = hGramIntegral2 x ^ (t + 4)) (ν : ℕ) :
    ∃ s, s + t ≤ t * 4 ^ ν ∧ ∃ c : T → Q, (∀ z, c z ≠ 0) ∧ span Q {c} * hGramIntegral2 (fun z => x (2 ^ ν • z)) * hGramIntegral2 x ^ s = hGramIntegral2 x ^ (s + 4 ^ ν) := by
  induction ν with
  | zero => exact ⟨0, by simp, 1, fun _ => one_ne_zero, by simp [← one_eq_span]⟩
  | succ ν ih =>
    obtain ⟨s, hs, c, c0, e⟩ := ih
    let φ : (T → Q) →ₐ[Q] T → Q := AlgHom.pi fun z => Pi.evalAlgHom Q (fun _ => Q) (2 • z)
    have mv : ∀ y : T → ι → Q, (hGramIntegral2 y).map φ.toLinearMap = hGramIntegral2 fun z => y (2 • z) := fun y => by
      rw [hGramIntegral2, Submodule.map_span, ← Set.range_comp]; rfl
    have e' := congrArg (Submodule.map φ.toLinearMap) e
    rw [Submodule.map_mul, Submodule.map_mul, Submodule.map_pow, Submodule.map_pow, mv, mv, Submodule.map_span, Set.image_singleton] at e'
    simp only [smul_smul, ← pow_succ] at e'
    refine ⟨s * 4 + t, by rw [pow_succ, ← mul_assoc]; omega, u ^ 4 ^ ν * φ c, fun z => mul_ne_zero (pow_ne_zero _ (u0 z)) (c0 _), ?_⟩
    rw [← Set.singleton_mul_singleton, ← span_mul_span, ← Set.singleton_pow, ← span_pow, show s * 4 + t + 4 ^ (ν + 1) = (s + 4 ^ ν) * 4 + t by ring, ← scale2 h s le_rfl, ← scale2 h _ le_rfl,
      mul_pow, mul_pow, ← e', pow_add (span Q {u})]
    exact (show ∀ a b c d e f : Submodule Q (T → Q), a * b * c * (d * e * f) = d * a * (b * c * e) * f from fun _ _ _ _ _ _ => by ring) _ _ _ _ _ _
theorem exists_scaling_tensor_span_eq (slot_degree_growth_bounds : TowerGrowthBounds) (finite_span_of_slot_degree_bounds : EffectiveHomogeneousNullstellensatz) {R β : ℕ} {x : T → ι → Q} {L : BiquadraticMatrix ι} (hAssignment2 : ProjectiveAdditionLaw x L) (hCutOut2 : CutOutByHomogeneousRelations β x) (le : Fintype.card ι + β + 5 ≤ R) (ν a b : ℕ) (hb : slotDegree 2 R * 4 ^ ν ≤ b) :
    ∃ c : T → Q, (∀ z, c z ≠ 0) ∧ span Q (range fun J z => c z * toTensor2 (tensorPower a (x (2 ^ ν • z))) (tensorPower b (x z)) J) = span Q (range fun w z => tensorPower (a * 4 ^ ν + b) (x z) w) := by
  obtain ⟨t, ht, u, u0, h⟩ := exists_scaled_duplication_span_eq (fun S => finite_span_of_slot_degree_bounds ι R S (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans le)) hAssignment2 hCutOut2 ((Nat.add_le_add_right (Nat.le_add_left _ _) 5).trans le)
  obtain ⟨s, hs, c, c0, e⟩ := iterate_doubling_span_relation u0 h ν
  have htLeSlot : t ≤ slotDegree 2 R := (le_tower_factorial_of_le_add (slot_degree_growth_bounds.2.1 1 R) ht).trans (slot_degree_growth_bounds.2.2.1 1 R _ le_rfl)
  refine ⟨c ^ a, fun z => pow_ne_zero _ (c0 z), ?_⟩
  rw [span_monomials_eq_coordinateSpan_pow, ← scale2 e a (((Nat.le_add_right s t).trans hs).trans ((Nat.mul_le_mul_right _ htLeSlot).trans hb)), mul_pow, ← span_monomials_eq_coordinateSpan_pow a, ← span_monomials_eq_coordinateSpan_pow b, span_pow, Set.singleton_pow, mul_assoc, span_mul_span, span_mul_span]
  congr 1
  ext f
  constructor
  · rintro ⟨J, rfl⟩
    exact ⟨_, rfl, _, ⟨_, ⟨J.1, rfl⟩, _, ⟨J.2, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, rfl, _, ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩, rfl⟩
    exact ⟨(w, w'), rfl⟩
end CanonicalHeights2.P.ThreeTermBound
