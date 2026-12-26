/- Reading edition
Bounds homogeneous polynomials and their derivatives on the unit ball, studies orthogonal
projection against a point, and combines these to bound the Fubini–Study form of second
derivatives.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework

noncomputable section

open MvPolynomial Filter Topology
open Matrix hiding vec
open SmoothHypersurfaces2

namespace ProjectiveVarieties2.OperatorModel
namespace ProjectiveCurvatureBounds

variable {n N d c : ℕ} {J : Type} {R : ℝ} {F : ComplexPolynomial N}

theorem eval_smul_of_homogeneous31 (h : F.IsHomogeneous d) (s : ℂ) (z : E N) : eval (s • z) F = s ^ d * eval z F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e : ∑ i, m i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem norm_eval_le_card_mul (h : F.IsHomogeneous d) (hRNonneg3 : 0 ≤ R) (b : ∀ α, ‖F.coeff α‖ ≤ R) {z : E N} (hz : ‖z‖ ≤ 1) :
    ‖eval z F‖ ≤ ((Finset.univ : Finset (Fin N)).finsuppAntidiag d).card * R := by
  rw [eval_eq']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ R fun m _ => ?_).trans ?_)
  · rw [norm_mul, norm_prod]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ =>
      (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z i).trans hz)))).trans (b m)
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun m hm => Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩)) hRNonneg3
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact h (mem_support_iff.1 hm)

theorem coeff_pderiv_norm_le (h : F.IsHomogeneous d) (hRNonneg3 : 0 ≤ R) (b : ∀ α, ‖F.coeff α‖ ≤ R) (i : Fin N) (α : Fin N →₀ ℕ) : ‖(pderiv i F).coeff α‖ ≤ d * R := by
  rw [coeff_pderiv]
  by_cases z : F.coeff (α + Finsupp.single i 1) = 0
  · rw [z, zero_mul, norm_zero]
    positivity
  have e : α i + 1 ≤ d := by
    have := Finsupp.le_degree i (α + Finsupp.single i 1)
    rw [Finsupp.degree_eq_weight_one] at this
    simpa using this.trans_eq (h z)
  rw [norm_mul, mul_comm, ← Nat.cast_add_one, Complex.norm_natCast]
  exact mul_le_mul (Nat.cast_le.2 e) (b _) (norm_nonneg _) (Nat.cast_nonneg _)

theorem exists_homogeneous_eval_deriv_bound (N d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : ComplexPolynomial N) (R : ℝ) (z : E N), F.IsHomogeneous d → 0 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → ‖z‖ ≤ 1 →
    ‖eval z F‖ ≤ C * R ∧ ∀ i, ‖eval z (pderiv i F)‖ ≤ C * R ∧ ∀ k, ‖eval z (pderiv k (pderiv i F))‖ ≤ C * R := by
  obtain ⟨M, M0, hM⟩ : ∃ M : ℕ → ℝ, (∀ e, 0 ≤ M e) ∧ ∀ {e} {F : ComplexPolynomial N} {R : ℝ} {z : E N}, F.IsHomogeneous e → 0 ≤ R → (∀ α, ‖F.coeff α‖ ≤ R) → ‖z‖ ≤ 1 →
    ‖eval z F‖ ≤ M e * R := ⟨_, fun _ => Nat.cast_nonneg _, fun h a b c => norm_eval_le_card_mul h a b c⟩
  have a := M0 d
  have b : 0 ≤ M (d - 1) * d := mul_nonneg (M0 _) (Nat.cast_nonneg _)
  have c : 0 ≤ M (d - 1 - 1) * (d - 1 : ℕ) * d := mul_nonneg (mul_nonneg (M0 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨1 + M d + M (d - 1) * d + M (d - 1 - 1) * (d - 1 : ℕ) * d, by linarith, fun F R z h hRNonneg3 l hz => ⟨?_, fun i => ⟨?_, fun k => ?_⟩⟩⟩
  · exact (hM h hRNonneg3 l hz).trans (mul_le_mul_of_nonneg_right (by linarith) hRNonneg3)
  · refine (hM h.pderiv (by positivity) (coeff_pderiv_norm_le h hRNonneg3 l i) hz).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hRNonneg3
  · refine (hM h.pderiv.pderiv (by positivity) (coeff_pderiv_norm_le h.pderiv (by positivity) (coeff_pderiv_norm_le h hRNonneg3 l i) k) hz).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hRNonneg3

theorem hasDerivAt_eval_comp {q : ℂ → E N} {a : E N} {t : ℂ} (h : HasDerivAt q a t) (F : ComplexPolynomial N) :
    HasDerivAt (fun s => eval (q s) F) (∑ k, eval (q t) (pderiv k F) * a k) t := by
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const t r
  | add F G a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X F i b =>
    have e : ∀ k, eval (q t) (pderiv k (F * X i)) * a k = eval (q t) (pderiv k F) * a k * q t i + if i = k then eval (q t) F * a k else 0 := fun k => by
      rw [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, map_mul, eval_X]
      split_ifs
      · rw [map_one]; ring
      · rw [map_zero]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, map_mul, eval_X]
    exact b.fun_mul (hasDerivAt_pi.1 h i)

theorem fderiv_tangency_identity {p V : E n → E N} {y : E n} (hp : DifferentiableAt ℂ p y) (hV : DifferentiableAt ℂ V y) (h : ∀ᶠ z in 𝓝 y, ∑ i, eval (p z) (pderiv i F) * V z i = 0) (w : E n) :
    ∑ i, eval (p y) (pderiv i F) * fderiv ℂ V y w i = -∑ i, (∑ k, eval (p y) (pderiv k (pderiv i F)) * fderiv ℂ p y w k) * V y i := by
  have l : HasDerivAt (fun t : ℂ => y + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add y
  have e : y = y + (0 : ℂ) • w := by simp
  have ev := (l.continuousAt.tendsto.mono_right (congrArg 𝓝 e).ge).eventually h
  have a := hp.hasFDerivAt.comp_hasDerivAt_of_eq 0 l e
  have b := hV.hasFDerivAt.comp_hasDerivAt_of_eq 0 l e
  have := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hasDerivAt_eval_comp a (pderiv i F)).fun_mul (hasDerivAt_pi.1 b i)).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ev)
  simp only [Function.comp_apply, ← e, Finset.sum_add_distrib] at this
  exact eq_neg_of_add_eq_zero_right this

theorem norm_sum_mul_le {m : ℕ} {f g : Fin m → ℂ} {a b : ℝ} (hf : ∀ i, ‖f i‖ ≤ a) (hg : ∀ i, ‖g i‖ ≤ b) : ‖∑ i, f i * g i‖ ≤ m * (a * b) := by
  have := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f i * g i‖) (a * b) fun i _ =>
    (norm_mul _ _).trans_le (mul_le_mul (hf i) (hg i) (norm_nonneg _) ((norm_nonneg _).trans (hf i))))
  rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem norm_gram_le_of_minor_bound (Φ : Matrix (Fin c) (Fin N) ℂ) (κ : Fin c → Fin N) {D ρ : ℝ} (D1 : 1 ≤ D) (hRhoPos18 : 0 < ρ) (hD : ∀ i k, ‖Φ i k‖ ≤ D) (hρ : ρ ≤ ‖(Φ.submatrix id κ).det‖)
    (T : ℂ × E n →ₗ[ℂ] E N) (i : Function.Injective T) (k : ∀ u, Φ *ᵥ T u = 0) (l : N ≤ c + (n + 1)) {ν : E N} (o : ∀ u, pairing2 (T u) ν = 0) (H : E N) {η : ℝ}
    (hη : ∀ i, ‖(Φ *ᵥ H) i‖ ≤ η) : ‖pairing2 H ν‖ ≤ c * (ρ⁻¹ * (c * (c.factorial * D ^ c * η)) * ‖ν‖) := by
  set A := Φ.submatrix id κ
  have d0 : A.det ≠ 0 := norm_pos_iff.1 (hRhoPos18.trans_le hρ)
  have ad : ∀ i j, ‖A.adjugate i j‖ ≤ c.factorial * D ^ c := fun i j => by
    have := Matrix.det_le (A := A.updateRow j (Pi.single i 1)) (abv := NormedField.toAbsoluteValue ℂ) (x := D) fun a b => by
      show ‖A.updateRow j (Pi.single i 1) a b‖ ≤ D
      rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [norm_one.trans_le D1, norm_zero.trans_le (by linarith), hD _ _]
    rwa [Fintype.card_fin, nsmul_eq_mul, ← adjugate_apply] at this
  have hRightInv : ∀ v : E c, Φ *ᵥ (∑ j, Pi.single (κ j) (A.det⁻¹ * (A.adjugate *ᵥ v) j)) = v := fun v => by
    have : Φ *ᵥ (∑ j, Pi.single (κ j) (A.det⁻¹ * (A.adjugate *ᵥ v) j)) = A *ᵥ (A.det⁻¹ • A.adjugate *ᵥ v) := funext fun a =>
      (dotProduct_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => dotProduct_single _ _ _)
    rw [this, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, inv_smul_smul₀ d0]
  have hRangeEq : LinearMap.range T = LinearMap.ker Φ.mulVecLin := Submodule.eq_of_le_of_finrank_le (fun _ ⟨u, e⟩ => e ▸ k u) (by
    have := Φ.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun v => ⟨_, hRightInv v⟩, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at this
    rw [LinearMap.finrank_range_of_inj i, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
    exact Nat.le_of_add_le_add_left (this.le.trans (show N ≤ c + (1 + n) by omega)))
  obtain ⟨u, e⟩ := hRangeEq.ge (show Φ *ᵥ (H - ∑ j, Pi.single (κ j) (A.det⁻¹ * (A.adjugate *ᵥ Φ *ᵥ H) j)) = 0 by rw [mulVec_sub, hRightInv, sub_self])
  have z := o u
  rw [e, pairing2, star_sub, sub_dotProduct, sub_eq_zero, star_sum, sum_dotProduct] at z
  simp only [← Pi.single_star, single_dotProduct] at z
  rw [pairing2, z]
  refine norm_sum_mul_le (fun j => ?_) fun j => norm_le_pi_norm ν _
  rw [norm_star, norm_mul, norm_inv]
  exact mul_le_mul (inv_anti₀ hRhoPos18 hρ) (norm_sum_mul_le (ad j) hη) (norm_nonneg _) (inv_pos.2 hRhoPos18).le

def pp (P u : E N) : E N := u - (pairing2 P u / pairing2 P P) • P
theorem gram_self_eq_sum_norm_sq2 (a : E N) : pairing2 a a = (∑ i, ‖a i‖ ^ 2 : ℝ) := by
  push_cast
  exact (Finset.sum_congr rfl fun i _ => Complex.conj_mul' (a i) : ∑ i, starRingEnd ℂ (a i) * a i = _)
theorem norm_sq_le_sum_norm_sq11 (a : E N) : ‖a‖ ^ 2 ≤ ∑ i, ‖a i‖ ^ 2 :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).1 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))
theorem gram_proj_right (P u u' : E N) : pairing2 u' (pp P u) = pairing2 u' u - pairing2 P u / pairing2 P P * pairing2 u' P := by
  rw [pp, pairing2, dotProduct_sub, dotProduct_smul]
  rfl
theorem gram_smul_add_left (a : ℂ) (P t ν : E N) : pairing2 (a • P + t) ν = star a * pairing2 P ν + pairing2 t ν := by
  rw [pairing2, star_add, star_smul, add_dotProduct, smul_dotProduct]
  rfl
theorem fubini_study_eq_gram_proj (P u u' : E N) : fubiniStudyForm P u u' = pairing2 u' (pp P u) / pairing2 P P := by
  rw [gram_proj_right, fubiniStudyForm]
  ring
theorem gram_proj_orthogonal {P : E N} (h : pairing2 P P ≠ 0) (u : E N) : pairing2 P (pp P u) = 0 := by rw [gram_proj_right, div_mul_cancel₀ _ h, sub_self]
theorem gram_proj_eq_sum_norm_sq {P : E N} (h : pairing2 P P ≠ 0) (u : E N) : pairing2 u (pp P u) = (∑ i, ‖pp P u i‖ ^ 2 : ℝ) := by
  have := gram_smul_add_left (pairing2 P u / pairing2 P P) P (pp P u) (pp P u)
  rw [gram_proj_orthogonal h, mul_zero, zero_add, gram_self_eq_sum_norm_sq2 (pp P u)] at this
  exact (congrArg (pairing2 · (pp P u)) (add_sub_cancel _ _).symm).trans this

theorem orthogonal_smul {M : Type} [TopologicalSpace M] {G : J → ComplexPolynomial N} {ε : M → SquareMatrix N} {c : ComplexChart n M} {p : E n → E N} {x : M} (hG : ∀ j, (G j).IsHomogeneous d)
    (h : IsRegularProjectiveLiftAt G ε c p x) {s : ℂ} (s0 : s ≠ 0) : IsRegularProjectiveLiftAt G ε c (s • p) x := by
  refine ⟨h.1, h.2.mono fun y ⟨i, m, e, t⟩ => ?_⟩
  have f : ∀ w, fderiv ℂ (s • p) y w = fderiv ℂ p y (s • w) := fun w => by
    rw [fderiv_const_smul i.1.differentiableAt, map_smul]
    rfl
  refine ⟨⟨i.1.const_smul, fun a w z => ?_⟩, ⟨smul_ne_zero s0 m.1, fun j => (eval_smul_of_homogeneous31 (hG j) s _).trans (by rw [m.2, mul_zero])⟩, e ▸ Matrix.ext fun a b => ?_, fun w => ?_⟩
  · rw [f, Pi.smul_apply, smul_smul] at z
    exact ⟨(mul_eq_zero_iff_right s0).1 (i.2 _ _ z).1, (smul_eq_zero_iff_right s0).1 (i.2 _ _ z).2⟩
  · have := star_ne_zero.2 s0
    simp only [projectorMatrix, pairing2, Matrix.of_apply, Pi.smul_apply, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, star_mul']
    rw [mul_mul_mul_comm, ← mul_assoc s (star s), mul_div_mul_left _ _ (mul_ne_zero s0 this)]
  · have g : dirDerivAt G ((s • p) y) w = s ^ (d - 1) • dirDerivAt G (p y) w := funext fun j => by
      simp only [dirDerivAt, Pi.smul_apply, eval_smul_of_homogeneous31 (hG j).pderiv, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [g, smul_eq_zero_iff_right (pow_ne_zero _ s0), t]
    refine ⟨fun ⟨a, u, k⟩ => ⟨a * s⁻¹, s⁻¹ • u, ?_⟩, fun ⟨a, u, k⟩ => ⟨a * s, s • u, ?_⟩⟩
    · rw [f, Pi.smul_apply, smul_smul, inv_mul_cancel_right₀ s0, smul_inv_smul₀ s0, k]
    · rw [k, f, Pi.smul_apply, smul_smul]

theorem exists_normalized_lift {M : Type} [TopologicalSpace M] {G : J → ComplexPolynomial N} {ε : M → SquareMatrix N} {c : ComplexChart n M} {x : M} (hG : ∀ j, (G j).IsHomogeneous d)
    (h : ∃ p, IsRegularProjectiveLiftAt G ε c p x) : ∃ p, IsRegularProjectiveLiftAt G ε c p x ∧ ‖p (c x)‖ = 1 := by
  obtain ⟨p, pa⟩ := h
  have z := norm_ne_zero_iff.2 pa.2.self_of_nhds.2.1.1
  refine ⟨_, orthogonal_smul hG pa (inv_ne_zero (Complex.ofReal_ne_zero.2 z)), ?_⟩
  rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ z]

theorem fin {a b a' b' L : ℝ} (hLNonneg28 : 0 ≤ L) (a0 : 0 ≤ a') (ha : a' ^ 2 ≤ a) (hb : b' ^ 2 ≤ b) (h : b ≤ L * a' * b') : b ≤ L ^ 2 * a := by
  have := mul_nonneg hLNonneg28 a0
  have t : b' ≤ L * a' := not_lt.1 fun k => by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg L), mul_le_mul_of_nonneg_left t this]

theorem curvature_form_bound {G ξ : J → ComplexPolynomial N} (hG : ∀ j, (G j).IsHomogeneous d) {p : E n → E N} {y : E n} (im : IsConeImmersionAt p y) (P0 : p y ≠ 0)
    (tg : ∀ᶠ z in 𝓝 y, ∀ (a : ℂ) u, dirDerivAt G (p z) (a • p z + fderiv ℂ p z u) = 0) {Y : E N} (hY : ∀ j, dirDerivAt G (p y) Y j + eval (p y) (ξ j) = 0) {D ρ : ℝ} (D1 : 1 ≤ D) (hRhoPos18 : 0 < ρ)
    (b : ∀ j, ‖eval (p y) (ξ j)‖ ≤ D ∧ ∀ i, ‖eval (p y) (pderiv i (G j))‖ ≤ D ∧ ∀ k, ‖eval (p y) (pderiv k (pderiv i (G j)))‖ ≤ D)
    (ι : Fin c → J) (κ : Fin c → Fin N) (l : N ≤ c + (n + 1)) (hρ : ρ ≤ ‖eval (p y) (jacobianMinor G ι κ)‖) {t v w : E n}
    (o : ∀ u, fubiniStudyForm (p y) (Y - fderiv ℂ p y t) (fderiv ℂ p y u) = 0)
    (e : fubiniStudyForm (p y) (fderiv ℂ p y v) (fderiv ℂ p y v) = fubiniStudyForm (p y) (Y - fderiv ℂ p y t) (fderiv ℂ (fun z => fderiv ℂ p z v) y w)) :
    (fubiniStudyForm (p y) (fderiv ℂ p y v) (fderiv ℂ p y v)).re ≤
      ((c * c * c.factorial * N * D ^ (c + 1)) ^ 2 / ρ ^ 2) ^ 2 * (fubiniStudyForm (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re := by
  have hNormSqPos : 0 < ∑ i, ‖p y i‖ ^ 2 := (pow_pos (norm_pos_iff.2 P0) 2).trans_le (norm_sq_le_sum_norm_sq11 _)
  have hSelfNeZero : pairing2 (p y) (p y) ≠ 0 := (gram_self_eq_sum_norm_sq2 _).trans_ne (Complex.ofReal_ne_zero.2 hNormSqPos.ne')
  have t0 := tg.self_of_nhds
  have hOrthoZero : ∀ u, dirDerivAt G (p y) (pp (p y) (fderiv ℂ p y u)) = 0 := fun u => by rw [pp, sub_eq_neg_add, ← neg_smul, t0]
  set ν := pp (p y) (Y - fderiv ℂ p y t) with hν
  have cr := norm_gram_le_of_minor_bound (Matrix.of fun i k => eval (p y) (pderiv k (G (ι i)))) κ D1 hRhoPos18 (fun i k => ((b _).2 k).1)
    (hρ.trans_eq (congrArg _ ((eval (p y)).map_det _))) ((LinearMap.toSpanSingleton ℂ _ (p y)).coprod (fderiv ℂ p y).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun u z => Prod.ext (im.2 _ _ z).1 (im.2 _ _ z).2) (fun u => funext fun i => congrFun (t0 u.1 u.2) (ι i)) l (ν := ν) fun u => by
      have := o u.2
      rw [fubini_study_eq_gram_proj, div_eq_zero_iff, or_iff_left hSelfNeZero] at this
      exact (gram_smul_add_left _ _ _ _).trans (by rw [gram_proj_orthogonal hSelfNeZero, mul_zero, zero_add]; exact this)
  have n1 := cr ν (η := D) fun i => by
    have a := congrFun (t0 (pairing2 (p y) (Y - fderiv ℂ p y t) / pairing2 (p y) (p y)) t) (ι i)
    have a' := hY (ι i)
    refine (congrArg norm (?_ : dirDerivAt G (p y) ν (ι i) = -eval (p y) (ξ (ι i)))).trans_le ((norm_neg _).trans_le (b _).1)
    simp only [hν, pp, dirDerivAt, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at a a' ⊢
    linear_combination a' - a
  set a := pp (p y) (fderiv ℂ p y w) with ha
  set b' := pp (p y) (fderiv ℂ p y v) with hb
  have hCrBound := cr (fderiv ℂ (fun z => fderiv ℂ p z v) y w) (η := N * (N * (D * ‖a‖) * ‖b'‖)) fun i => by
    have h1 := fderiv_tangency_identity (F := G (ι i)) im.1.differentiableAt (V := fun z => fderiv ℂ p z v) (im.1.fderiv.differentiableAt.clm_apply (differentiableAt_const v))
      (tg.mono fun z h => by simpa [dirDerivAt] using congrFun (h 0 v) (ι i)) w
    have h2 := fderiv_tangency_identity (F := G (ι i)) im.1.differentiableAt im.1.differentiableAt (tg.mono fun z h => by simpa [dirDerivAt] using congrFun (h 1 0) (ι i)) w
    have h3 : ∑ k, eval (p y) (pderiv k (G (ι i))) * fderiv ℂ p y w k = 0 := by simpa [dirDerivAt] using congrFun (t0 0 w) (ι i)
    have h4 : ∑ k, eval (p y) (pderiv k (G (ι i))) * b' k = 0 := congrFun (hOrthoZero v) (ι i)
    have h5 : ∀ m, ∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * a k = ∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * fderiv ℂ p y w k -
        pairing2 (p y) (fderiv ℂ p y w) / pairing2 (p y) (p y) * (d - 1 : ℕ) * eval (p y) (pderiv m (G (ι i))) := fun m => by
      have := congrArg (eval (p y)) ((hG (ι i)).pderiv (i := m)).sum_X_mul_pderiv
      simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at this
      rw [mul_assoc, ← this, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [ha, pp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hSumEq : ∑ m, (∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * a k) * b' m =
        ∑ m, (∑ k, eval (p y) (pderiv k (pderiv m (G (ι i)))) * fderiv ℂ p y w k) * fderiv ℂ p y v m := by
      simp only [h5, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h4, mul_zero, sub_zero]
      simp only [hb, pp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (pairing2 (p y) (fderiv ℂ p y v) / pairing2 (p y) (p y)),
        ← Finset.mul_sum]
      rw [neg_eq_zero.1 (h2.symm.trans h3), mul_zero, sub_zero]
    refine (congrArg norm h1).trans_le ((norm_neg _).trans_le ?_)
    rw [← hSumEq]
    exact norm_sum_mul_le (fun m => norm_sum_mul_le (((b _).2 m).2) (norm_le_pi_norm a)) (norm_le_pi_norm b')
  rw [fubini_study_eq_gram_proj, fubini_study_eq_gram_proj, div_left_inj' hSelfNeZero, gram_proj_eq_sum_norm_sq hSelfNeZero] at e
  rw [← e, Complex.norm_of_nonneg (by positivity)] at hCrBound
  rw [gram_self_eq_sum_norm_sq2, Complex.norm_of_nonneg (by positivity), ← mul_assoc] at n1
  have hInvNonneg := (inv_pos.2 hRhoPos18).le
  have hDNonneg : 0 ≤ D := by linarith
  have hNuBound : ‖ν‖ ≤ c * (ρ⁻¹ * (c * (c.factorial * D ^ c * D))) := not_lt.1 fun k => by
    nlinarith [norm_sq_le_sum_norm_sq11 ν, (by positivity : (0 : ℝ) ≤ c * (ρ⁻¹ * (c * (c.factorial * D ^ c * D))))]
  rw [fubini_study_eq_gram_proj, fubini_study_eq_gram_proj, gram_proj_eq_sum_norm_sq hSelfNeZero, gram_proj_eq_sum_norm_sq hSelfNeZero, gram_self_eq_sum_norm_sq2, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (fin (by positivity) (norm_nonneg a) (norm_sq_le_sum_norm_sq11 a) (norm_sq_le_sum_norm_sq11 b')
    (hCrBound.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNuBound (by positivity)) (Nat.cast_nonneg c)).trans_eq ?_))) hNormSqPos.le
  rw [div_eq_mul_inv, ← inv_pow]
  ring

theorem chartEndo_chartMetric_at_self (Z : KahlerManifold n) (x : Z.M) (μ : Z.M → E n →L[ℝ] E n) :
    chartEndo μ (chartAt (E n) x) (chartAt (E n) x x) = μ x ∧ chartMetric Z.g (chartAt (E n) x) (chartAt (E n) x x) = Z.g x := by
  have hMemSource := mem_chart_source (E n) x
  have e : chartAt (E n) x ∘ (chartAt (E n) x).symm =ᶠ[𝓝 (chartAt (E n) x x)] id := (chartAt (E n) x).eventually_right_inverse' hMemSource
  have i : translateWitt (chartAt (E n) x) (chartAt (E n) x) (chartAt (E n) x x) = .id ℝ _ := e.fderiv_eq.trans fderiv_id
  have j : toMatrix5 (ContinuousLinearMap.id ℝ (E n)) = 1 := Matrix.ext fun a b => by simp [toMatrix5, Matrix.one_apply, Pi.single_apply]
  rw [chartEndo, chartMetric, toP, fromChartDeriv, (chartAt (E n) x).left_inv hMemSource, i, pull, j]
  exact ⟨rfl, by simp⟩

theorem hermQuadForm_neg (g : SquareMatrix n) (A : E n →L[ℝ] E n) (w : E n) : hermQuadForm g (complexLinearPart3 (-A) w) = hermQuadForm g (complexLinearPart3 A w) := by
  rw [show complexLinearPart3 (-A) w = -complexLinearPart3 A w by simp [complexLinearPart3, add_comm], hermQuadForm, hermQuadForm, star_neg, mulVec_neg, neg_dotProduct_neg]

end ProjectiveCurvatureBounds

open ProjectiveCurvatureBounds in
theorem curvature_bound_assembly : pullbackMetricFacts → tangentProjectionDerivative → deformationNormBound := by
  intro fl sf n N d
  obtain ⟨C, C1, hC⟩ := exists_homogeneous_eval_deriv_bound N d
  generalize hc : N - (n + 1) = c
  refine ⟨(c * c * c.factorial * N * C ^ (c + 1)) ^ 2, (c + 1) * 2, sq_nonneg _, fun J G ξ Z ε μ R ρ pr vr hRadius hRhoPos18 b hGenerators x w => ?_⟩
  have hl : IsHolomorphicChart (chartAt (E n) x) := Z.holomorphic x
  have hMemSource := mem_chart_source (E n) x
  obtain ⟨p, pa, p1⟩ := exists_normalized_lift pr.form ((pr.holomorphic _).1 hl x hMemSource)
  obtain ⟨Y, lo⟩ := vr.2.1 _ p x hl pa
  have li := (vr.2.2 _ p Y x lo).2.2.self_of_nhds.2
  have hMetric := (pr.metric _ p x hl pa).self_of_nhds
  obtain ⟨im, m, -, -⟩ := pa.2.self_of_nhds
  rw [(chartEndo_chartMetric_at_self Z x μ).1, fderiv_neg] at li
  rw [(chartEndo_chartMetric_at_self Z x μ).2] at hMetric
  obtain ⟨-, -, -, hChart, hChartAux, -⟩ := fl n N p Y _ im
  obtain ⟨ι, κ, hρ⟩ := hGenerators _ m p1
  have hRNonneg3 : 0 ≤ R := by linarith
  have tg : ∀ᶠ z in 𝓝 (chartAt (E n) x x), ∀ (a : ℂ) u, dirDerivAt G (p z) (a • p z + fderiv ℂ p z u) = 0 := pa.2.mono fun z h a u => (h.2.2.2 _).2 ⟨a, u, rfl⟩
  have hY := lo.2.2.2.self_of_nhds
  have hLo := lo.2.2.1
  generalize chartAt (E n) x x = y at *
  have s2 := sf n N p Y y w (complexLinearPart3 (fderiv ℝ (tangentProjection2 p Y) y) w) im hLo
  have o := (hChartAux _).1 rfl
  have key := curvature_form_bound pr.form im m.1 tg hY (one_le_mul_of_one_le_of_one_le C1 hRadius) hRhoPos18
    (fun k => ⟨(hC _ R _ (vr.1 k) hRNonneg3 (fun α => (b k α).2.trans hRadius) p1.le).1, (hC _ R _ (pr.form k) hRNonneg3 (fun α => (b k α).1) p1.le).2⟩)
    ι κ (by omega) hρ o s2
  have e : (c * c * c.factorial * N * (C * R) ^ (c + 1)) ^ 2 = (c * c * c.factorial * N * C ^ (c + 1)) ^ 2 * R ^ ((c + 1) * 2) := by ring
  rw [li, hMetric, hermQuadForm_neg, hChart, hChart, ← e]
  exact key

end ProjectiveVarieties2.OperatorModel
