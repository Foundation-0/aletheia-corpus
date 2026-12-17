/- Reading edition
Transports homogeneous polynomial conditions through linear coordinate changes and
characterizes canonical height bounds by the growth of iterated quartic duplication maps.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.H.HomogeneousMonomialCoordinates
set_option autoImplicit false

namespace CanonicalHeights2.P.HomogeneousCoordinateChanges
open MvPolynomial Matrix Filter
variable {ι σ T : Type} [Fintype ι]

theorem sub2 (A : (ι → Q) →ₗ[Q] σ → Q) : ∃ S : MvPolynomial σ Q →ₐ[Q] MvPolynomial ι Q, (∀ P v, eval v (S P) = eval (A v) P) ∧ ∀ P n, P.IsHomogeneous n → (S P).IsHomogeneous n := by
  classical
  refine ⟨bind₁ fun j => ∑ i, C (A (fun k => if i = k then 1 else 0) j) * X i, fun P v => ?_, fun P n h => ?_⟩
  · refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (_root_.funext fun j => ?_))
    rw [A.pi_apply_eq_sum_univ v]
    simp [Finset.sum_apply, mul_comm]
  · have := h.aeval (fun j => ∑ i, (C (A (fun k => if i = k then 1 else 0) j) * X i : MvPolynomial ι Q)) fun j => IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X _ _).C_mul _
    rwa [one_mul] at this
theorem exists_homogeneous_polynomial_reindex (ε : ι ≃ σ) {e : ℕ} (p : HomogeneousFormCoeffs e ι) : ∃ P : MvPolynomial σ Q, P.IsHomogeneous e ∧ ∀ y, aeval (y ∘ ε.symm) P = p ⬝ᵥ tensorPower e y := by
  obtain ⟨P, a, b⟩ := ThetaLevelComparison.exists_homogeneous_linear_combination (ThetaLevelComparison.wordMonomial Q ε) (ThetaLevelComparison.monomialProd_isHomogeneous ε) p fun a => ⟨p a, rfl⟩
  exact ⟨P, a, fun y => (b _).trans (congrArg (p ⬝ᵥ ·) (_root_.funext fun w => ThetaLevelComparison.aeval_monomialProd ε w y))⟩
omit [Fintype ι] in
theorem monomials_smul (e : ℕ) (c : Q) (y : ι → Q) : tensorPower e (c • y) = c ^ e • tensorPower e y := by
  ext w
  simp [tensorPower, Finset.prod_mul_distrib]
theorem withTensor (hk : ProjectiveHeightLaws) [Fintype σ] (ε : σ ≃ ι) (v : ι → Q) : ht (v ∘ ε) = ht v :=
  le_antisymm ((hk ι σ v _).2.2.2.2.2.1 fun j => .inr ⟨ε j, 1, .one, (one_mul _).symm⟩) ((hk σ ι _ v).2.2.2.2.2.1 fun j => .inr ⟨ε.symm j, 1, .one, by simp⟩)
theorem ratio_scalar_descends (hk : ProjectiveHeightLaws) [Fintype σ] (A : (ι → Q) →ₗ[Q] σ → Q) : ∃ C, ∀ v, ht (A v) ≤ ht v + C := by
  classical
  refine ⟨ht (fun p : σ × ι => LinearMap.toMatrix' A p.1 p.2) + Real.log (Fintype.card ι), fun v => ?_⟩
  have := (hk ι σ v 0).2.2.2.2.2.2.2 (LinearMap.toMatrix' A)
  rw [LinearMap.toMatrix'_mulVec] at this
  linarith

variable [Fintype σ] (A : (ι → Q) ≃ₗ[Q] σ → Q) {x : T → ι → Q}
theorem right_base_of_compatible_forms (h : PrimeVanishingIdeal x) : PrimeVanishingIdeal (A ∘ x) := by
  obtain ⟨S, s1, s2⟩ := sub2 A.toLinearMap
  obtain ⟨S', t1, t2⟩ := sub2 A.symm.toLinearMap
  have v : ∀ P, VanishesToOrder (A ∘ x) P ↔ VanishesToOrder x (S P) := fun P => forall₂_congr fun a c => by rw [s1, map_smul]; rfl
  refine ⟨fun P P' o => ?_, fun P o o' => MvPolynomial.funext fun z => ?_, fun P P' n c hOneLeIOne hThreeLePow hOneLeCo => ?_⟩
  · simp only [v, map_mul] at o ⊢
    exact h.exists_torsion_mul_eval_ne_zero _ _ o
  · have := s1 P (A.symm z)
    rw [h.lin _ ((v P).1 o) (s2 _ _ o'), map_zero] at this
    rw [map_zero, this]
    exact congrArg (eval · P) (A.apply_symm_apply z).symm
  · simp only [v, map_add, map_pow, map_sum, map_mul] at hOneLeIOne hOneLeCo
    obtain ⟨L, a, b⟩ := h.homogDescent _ _ n (fun i => S (c i)) hOneLeIOne (fun i => s2 _ _ (hThreeLePow i)) hOneLeCo
    refine ⟨S' L, t2 _ _ a, (v _).2 fun z c => ?_⟩
    have e : eval (c • x z) (S (S' L)) = eval (c • x z) L := (s1 _ _).trans ((t1 _ _).trans (congrArg (eval · L) (A.symm_apply_apply _)))
    have := b z c
    simp only [map_sub, map_mul, e] at this ⊢
    exact this
theorem cut2 {β : ℕ} (h : CutOutByHomogeneousRelations β x) (o : T) (z : σ → Q) (hz : ∀ P, VanishesToOrder (A ∘ x) P → P.IsHomogeneous β → eval z P = 0) : ∃ a, ∃ c : Q, z = c • A (x a) := by
  by_cases z0 : z = 0
  · exact ⟨o, 0, z0.trans (zero_smul _ _).symm⟩
  obtain ⟨S, s1, s2⟩ := sub2 A.symm.toLinearMap
  obtain ⟨a, c, -, e⟩ := h (A.symm z) (A.symm.map_ne_zero_iff.2 z0) fun p hp => by
    obtain ⟨P, a, b⟩ := exists_homogeneous_polynomial_reindex (.refl ι) p
    refine (b _).symm.trans ((s1 P z).symm.trans (hz _ (fun t c => (s1 _ _).trans ((b _).trans ?_)) (s2 _ _ a)))
    rw [map_smul, monomials_smul, dotProduct_smul]
    exact smul_eq_zero_of_right _ ((congrArg (p ⬝ᵥ tensorPower β ·) (A.symm_apply_apply _)).trans (hp t))
  exact ⟨a, c, by rw [← map_smul, ← e, A.apply_symm_apply]⟩
omit [Fintype σ] in
theorem den (ne : ∀ a, x a ≠ 0) {G e : ℕ} {S : Set T} (h : ∀ b, b ∈ degreeClosure G x S) {H : MvPolynomial σ Q} (he : e ≤ G) (hH : H.IsHomogeneous e) (v : ∀ a ∈ S, eval (A (x a)) H = 0) (b : T) :
    eval (A (x b)) H = 0 := by
  obtain ⟨W, s1, s2⟩ := sub2 A.toLinearMap
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne b)
  have : Nonempty ι := ⟨i⟩
  have ho := (s2 _ _ hH).mul (isHomogeneous_X_pow i (G - e))
  rw [Nat.add_sub_cancel' he] at ho
  obtain ⟨p, -, hp⟩ := ThetaLevelComparison.exists_coeffVector_of_homogeneous Q (.refl ι) ho
  have k : ∀ a, p ⬝ᵥ tensorPower G (x a) = eval (A (x a)) H * x a i ^ (G - e) := fun a => (hp (x a)).symm.trans (by
    show eval (x a) _ = _
    rw [map_mul, s1, map_pow, eval_X]
    rfl)
  exact (mul_eq_zero.1 ((k b).symm.trans (h b p fun a o => by rw [k, v a o, zero_mul]))).resolve_right (pow_ne_zero _ hi)

variable [AddCommGroup T]
omit [Fintype σ] in
theorem chartData2 (ε : ι ≃ σ) {y : T → ι → Q} {k : GroundField} {F : Matrix ι (Fin 4 → ι) Q} (hSupported15 : ∀ i, Support2 k (F i)) (hF : ∀ a, NonzeroScalarProportional (F *ᵥ tensorPower 4 (y a)) (y (2 • a))) :
    ∃ F' : σ → MvPolynomial σ Q, (∀ j, (F' j).IsHomogeneous 4) ∧ (∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, (fun j => aeval (c • y a ∘ ε.symm) (F' j)) = (c ^ 4 * c') • y (2 • a) ∘ ε.symm) ∧
      ∀ z, Support2 k z → Support2 k fun j => aeval z (F' j) := by
  choose F' h1 h2 using fun j => exists_homogeneous_polynomial_reindex ε (F (ε.symm j))
  refine ⟨F', h1, fun a => (hF a).imp fun c' o => ⟨o.1, fun c => _root_.funext fun j => (h2 j (c • y a)).trans ?_⟩, fun z hz j => ?_⟩
  · rw [monomials_smul, dotProduct_smul, mul_smul]
    exact congrArg (c ^ 4 • ·) (congrFun o.2 (ε.symm j))
  · have := h2 j (z ∘ ε)
    rw [Function.comp_assoc, ε.self_comp_symm, Function.comp_id] at this
    show aeval z (F' j) ∈ k
    rw [this]
    exact sum_mem fun w _ => mul_mem (hSupported15 _ w) (prod_mem fun s _ => hz _)

theorem certificateBoxes (hk : ProjectiveHeightLaws) (ql : QuadraticHeightLaws) (hHeightGrowth : HasCanonicalHeight (ht ∘ x)) {U : ℝ} (up : ∀ a, ht (x a) ≤ canonicalHeight3 (ht ∘ x) a + U) {f : (σ → Q) → σ → Q}
    (hf : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, f (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a))) (a : T) {c : Q} (c0 : c ≠ 0) (l : ℕ) (ω : ℝ) :
    (∃ C : ℝ, ∀ n, l * ht (f^[n] (c • A (x a))) ≤ ω * (4 : ℕ) ^ n + C) ↔ l * canonicalHeight3 (ht ∘ x) a ≤ ω := by
  have it : ∀ n, NonzeroScalarProportional (f^[n] (c • A (x a))) (A (x (2 ^ n • a))) := fun n => by
    induction n with
    | zero => exact ⟨c, c0, by simp⟩
    | succ n ih =>
      obtain ⟨d, d0, e⟩ := ih
      obtain ⟨c', c1, e'⟩ := hf (2 ^ n • a)
      exact ⟨_, mul_ne_zero (pow_ne_zero 4 d0) c1, by rw [Function.iterate_succ_apply', e, e', pow_succ' 2 n, mul_smul 2]⟩
  have e : ∀ n, ht (f^[n] (c • A (x a))) = ht (A (x (2 ^ n • a))) := fun n => (hk σ σ _ 0).2.1 _ (it n)
  obtain ⟨C, hC⟩ := ratio_scalar_descends hk A.toLinearMap
  obtain ⟨C', hC'⟩ := ratio_scalar_descends hk A.symm.toLinearMap
  have hlNonneg : (0 : ℝ) ≤ l := l.cast_nonneg
  have p : ∀ n : ℕ, ((2 ^ n : ℕ) : ℝ) ^ 2 = ((4 : ℕ) : ℝ) ^ n := fun n => by
    rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [e]
  refine ⟨fun ⟨B, h⟩ => ?_, fun h => ⟨l * (U + C), fun n => ?_⟩⟩
  · have t := (tendsto_const_nhds (x := B + l * C')).div_atTop (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < (4 : ℕ) by norm_num))
    refine (le_of_tendsto_of_tendsto' (((hHeightGrowth.1 a).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul (l : ℝ)) (t.const_add ω) fun n => ?_).trans_eq (add_zero ω)
    have u : ht (x (2 ^ n • a)) ≤ ht (A (x (2 ^ n • a))) + C' := (congrArg ht (A.symm_apply_apply _)).symm.trans_le (hC' _)
    show l * (ht (x (2 ^ n • a)) / ((2 ^ n : ℕ) : ℝ) ^ 2) ≤ _
    rw [p, ← mul_div_assoc, add_div' _ _ _ (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith [h n, mul_le_mul_of_nonneg_left u hlNonneg]) (by positivity)
  · have q := (ql T _ hHeightGrowth.2).1 (2 ^ n : ℕ) a
    rw [natCast_zsmul, Int.cast_natCast, p] at q
    have u : ht (A (x (2 ^ n • a))) ≤ ((4 : ℕ) : ℝ) ^ n * canonicalHeight3 (ht ∘ x) a + U + C := (hC _).trans (add_le_add ((up _).trans_eq (by rw [q])) le_rfl)
    linarith [mul_le_mul_of_nonneg_left u hlNonneg, mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ ((4 : ℕ) : ℝ) ^ n by positivity)]

omit [AddCommGroup T] in
theorem eq_of_comp_equiv_symm_eq (hk : ProjectiveHeightLaws) [DecidableEq σ] (ε : ι ≃ σ) {u : Matrix σ σ Q} (h : u.det ≠ 0) : ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q, ∀ v (c : Q), c ≠ 0 → ht (g' v) = ht (u *ᵥ (c • A v)) :=
  ⟨A.trans ((Matrix.toLinearEquiv' u (invertibleOfIsUnitDet u h.isUnit)).trans (LinearEquiv.funCongrLeft Q Q ε)), fun v c c0 =>
    (withTensor hk ε (u *ᵥ A v)).trans ((hk σ σ _ 0).2.1 _ ⟨c, c0, mulVec_smul _ _ _⟩).symm⟩
theorem one2 (K : Type) [Field K] [NumberField K] {ω : ℝ} (h : Module.finrank ℚ K + Real.log |(NumberField.discr K : ℝ)| ≤ ω) : 1 ≤ ω := by
  have a : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have b : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  linarith

end CanonicalHeights2.P.HomogeneousCoordinateChanges
