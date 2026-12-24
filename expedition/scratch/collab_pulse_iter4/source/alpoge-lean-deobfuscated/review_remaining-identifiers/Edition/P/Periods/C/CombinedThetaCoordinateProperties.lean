/- Reading edition
Establishes holomorphicity and period transformations for combined theta coordinates,
proves their first block separates covered points, and studies both blocks under field
automorphisms.
-/

import P.Periods.S.ScaledLevelFourThetaTransformations
import P.Periods.Q.QuarticThetaCoordinateSeparation
import P.Periods.C.CombinedThetaConeAlgebraicity
import P.Periods.C.ContinuousCompletionInClosedCones
import P.Periods.D.DuplicationViaHalfProducts
import P.Periods.G.GaloisCompatiblePeriodRepresentations

namespace PeriodLatticeRealization.ConcreteEstimates.LawExists

open Transcendence.K Torsion5 AbelianVarietyGalois CategoryTheory

open private mul29 from P.Periods.D.DuplicationViaHalfProducts

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {m g k : ℕ} {c : importedCharts A.X (Fin m)}
  {u : (Fin g → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))}

private theorem isHolomorphicAtIdentity_comp_neg {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : IsHolomorphicAtIdentity Ω r F) :
    IsHolomorphicAtIdentity Ω r fun a => F (-a) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => f (-z), hf.comp differentiable_id.neg, fun a => ?_⟩
  have hc (x : Fin g → ℝ) : hcLe2 (-x) = -hcLe2 x := funext fun i => by simp [hcLe2]
  have hp : remaining_condition Ω (-a) = -remaining_condition Ω a := by simp [remaining_condition, hc, Matrix.mulVec_neg, add_comm]
  show F (-a) = _
  rw [e (-a), hp, Prod.fst_neg, hc, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem holomorphic_one_weight_zero {Ω : Matrix (Fin g) (Fin g) ℂ} : IsHolomorphicAtIdentity Ω 0 fun _ => 1 :=
  ⟨fun _ => 1, differentiable_const _, fun a => by simp [ex]⟩

private theorem isHolomorphicAtIdentity_pow {Ω : Matrix (Fin g) (Fin g) ℂ} {r : ℝ} {F : V (Fin g) → ℂ} (hF : IsHolomorphicAtIdentity Ω r F) (n : ℕ) :
    IsHolomorphicAtIdentity Ω (n * r) fun a => F a ^ n := by
  induction n with
  | zero => simpa using holomorphic_one_weight_zero
  | succ n ih =>
    convert mul29 ih hF using 1
    · push_cast
      ring
    · funext a
      simp [pow_succ]

theorem combined_coordinate_holomorphic (Z : ThetaCoordinateUniformization c u k) (i : CombinedThetaIndex g m) : IsHolomorphicAtIdentity Z.Ω 256 fun a => combinedThetaCoords Z a i := by
  rcases i with ⟨p, q⟩ | b
  · have h1 (j : Fin m) := Z.isSection4 j
    have h2 (j : Fin m) := isHolomorphicAtIdentity_comp_neg (Z.isSection4 j)
    have hp (i : Fin 4 → Fin m) : IsHolomorphicAtIdentity Z.Ω 4 fun a => Z.fourFormProduct i a := by
      have := mul29 (mul29 (h1 (i 0)) (h2 (i 1))) (mul29 (h1 (i 2)) (h2 (i 3)))
      norm_num at this
      exact this
    have := mul29 (hp p) (isHolomorphicAtIdentity_pow (hp q) 63)
    norm_num at this
    exact this
  · exact scaled_theta_holomorphic_weight_256 Z.siegelProof b

theorem combined_coordinates_add_period (Z : ThetaCoordinateUniformization c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (a : V (Fin g)) :
    combinedThetaCoords Z (a + l) = ex (256 * sym a l) • combinedThetaCoords Z a := by
  obtain ⟨l', rfl⟩ := Z.kernel l hl
  funext i
  rcases i with ⟨p, q⟩ | b
  · simp only [combinedThetaCoords, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, quartic_add_period Z hl, mul_pow, ← ex_nat_mul]
    rw [show ((63 : ℕ) : ℂ) * (4 * (sym a (localShiftPoint l') : ℂ)) = 252 * sym a (localShiftPoint l') by push_cast; ring]
    rw [show (256 : ℂ) * sym a (localShiftPoint l') = 4 * sym a (localShiftPoint l') + 252 * sym a (localShiftPoint l') by ring, ex_add2]
    ring
  · exact congrFun (scaled_theta_add_integral_shift Z.siegelProof a l') b

theorem exists_left_coordinate_ne_zero (Z : ThetaCoordinateUniformization c u k) (a : V (Fin g)) : ∃ p, combinedThetaCoords Z a (.inl p) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_quartic_ne_zero Z a
  exact ⟨(i, i), by simpa [combinedThetaCoords] using hi⟩

theorem cover_eq_of_left_block_proportional (Z : ThetaCoordinateUniformization c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ p, combinedThetaCoords Z a (.inl p) = μ * combinedThetaCoords Z b (.inl p)) : Z.cover a = Z.cover b := by
  obtain ⟨J, hJSpec⟩ := exists_quartic_ne_zero Z b
  have hNonzero : Z.fourFormProduct J a ≠ 0 := by
    intro z
    obtain ⟨I, hI⟩ := exists_quartic_ne_zero Z a
    have e₁ := h (J, J)
    have e₂ := h (I, I)
    simp only [combinedThetaCoords, Sum.elim_inl, z, zero_mul] at e₁ e₂
    have μ₀ : μ = 0 := by
      rcases mul_eq_zero.1 e₁.symm with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 (mul_eq_zero.1 h' |>.resolve_left hJSpec)) hJSpec
    rw [μ₀, zero_mul] at e₂
    exact hI (by simpa using e₂)
  refine cover_eq_of_quartics_proportional Z (μ := μ * Z.fourFormProduct J b ^ 63 / Z.fourFormProduct J a ^ 63) fun I => ?_
  have e := h (I, J)
  simp only [combinedThetaCoords, Sum.elim_inl] at e
  field_simp
  linear_combination e

theorem left_block_galois_proportional (Z : ThetaCoordinateUniformization c u k) {φ : AbelianVarietyArithmetic.Invariant2 (e '' K) →* Module.End ℤ (CoordinateFamily A (e.comp (algebraMap K AlgNumbers)))}
    (mor : ∀ σ P, (φ σ P).schemeHom = specMap2 (σ.1 : ℂ →+* ℂ) ≫ P.schemeHom) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    {a a' : V (Fin g)} (h : φ ⟨σ, Jacobian2.J.GaloisTorsion.smul_up_eq_self hσ⟩ (Z.cover a) = Z.cover a') :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ p, σ (combinedThetaCoords Z a (.inl p)) = μ * combinedThetaCoords Z a' (.inl p) := by
  have hCoverRel {x x'} (h : φ ⟨σ, Jacobian2.J.GaloisTorsion.smul_up_eq_self hσ⟩ (Z.cover x) = Z.cover x') : Z.HasLabelSymmetry σ x x' :=
    (congrArg CoordinateFamily.schemeHom h).symm.trans (mor _ _)
  have hn : φ ⟨σ, Jacobian2.J.GaloisTorsion.smul_up_eq_self hσ⟩ (Z.cover (-a)) = Z.cover (-a') := by rw [map_neg, map_neg, h, map_neg]
  obtain ⟨κ, hKappaNe6, hκ⟩ := galois_form_proportional_of_labelSymmetry Z (hCoverRel h)
  obtain ⟨κ', hKappaNe, hκ'⟩ := galois_form_proportional_of_labelSymmetry Z (hCoverRel hn)
  refine ⟨(κ * κ') ^ 128, pow_ne_zero _ (mul_ne_zero hKappaNe6 hKappaNe), fun p => ?_⟩
  simp only [combinedThetaCoords, Sum.elim_inl, ThetaCoordinateUniformization.fourFormProduct, map_mul, map_pow, hκ, hκ']
  ring

theorem galois_theta_values_proportional (Z : ThetaCoordinateUniformization c u k)
    {φ : AbelianVarietyArithmetic.Invariant2 (e '' K) →* Module.End ℤ (CoordinateFamily A (e.comp (algebraMap K AlgNumbers)))} (ga : Jacobian2.J.GaloisUniformization Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).schemeHom = specMap2 (σ.1 : ℂ →+* ℂ) ≫ P.schemeHom) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z) :
    ∃ w : V (Fin g) → LayeredIndex (Fin g) 4 → ℂ, Continuous w ∧
      (∀ l, Z.cover l = 0 → ∀ a, w (a + 4 • l) = ex (16 * sym a (4 • l)) • w a) ∧
      ∀ a a', φ ⟨σ, Jacobian2.J.GaloisTorsion.smul_up_eq_self hσ⟩ (Z.cover a) = Z.cover a' →
        ∃ c : ℂ, (fun b => σ (scaledTranslatedThetaChar 4 Z.Ω (4 • a) b)) = c • w (4 • a') := by
  classical
  set τ : AbelianVarietyArithmetic.Invariant2 (e '' K) := ⟨σ, Jacobian2.J.GaloisTorsion.smul_up_eq_self hσ⟩ with hτ
  have pre (a' : V (Fin g)) : ∃ a, φ τ (Z.cover a) = Z.cover a' := by
    obtain ⟨a, _, h⟩ := (Jacobian2.J.GaloisTorsion.exists_related_image_and_preimage ga hσ a').2
    exact ⟨a, h⟩
  choose a₀ ha₀ using pre
  choose μ hμ₀ hμ using fun a' => left_block_galois_proportional Z mor hσ (ha₀ a')
  let J : V (Fin g) → CombinedThetaIndex g m → ℂ := fun a' i => (μ a')⁻¹ * σ (combinedThetaCoords Z (a₀ a') i)
  have hJInl (a' p) : J a' (.inl p) = combinedThetaCoords Z a' (.inl p) := by
    simp only [J, hμ, ← mul_assoc, inv_mul_cancel₀ (hμ₀ a'), one_mul]
  have gen (a a') (h : φ τ (Z.cover a) = Z.cover a') : ∃ ν : ℂ, ν ≠ 0 ∧ ∀ i, σ (combinedThetaCoords Z a i) = ν * J a' i := by
    have hl : Z.cover (a - a₀ a') = 0 := by
      rw [map_sub, sub_eq_zero]
      exact Jacobian2.J.GaloisTorsion.inj τ (h.trans (ha₀ a').symm)
    refine ⟨σ (ex (256 * sym (a₀ a') (a - a₀ a'))) * μ a', mul_ne_zero ((map_ne_zero σ).2 (ex_ne_zero2 _)) (hμ₀ a'),
      fun i => ?_⟩
    have e := congrFun (combined_coordinates_add_period Z hl (a₀ a')) i
    rw [show a₀ a' + (a - a₀ a') = a by abel, Pi.smul_apply, smul_eq_mul] at e
    simp only [J, e, map_mul]
    field_simp [hμ₀ a']
  have hJTranslate (l) (hl : Z.cover l = 0) (a') : J (a' + l) = ex (256 * sym a' l) • J a' := by
    have h : φ τ (Z.cover (a₀ (a' + l))) = Z.cover a' := by rw [ha₀, map_add, hl, add_zero]
    obtain ⟨ν, -, hν⟩ := gen _ _ h
    have e₁ (i) : J (a' + l) i = ((μ (a' + l))⁻¹ * ν) * J a' i := by
      change (μ (a' + l))⁻¹ * σ (combinedThetaCoords Z (a₀ (a' + l)) i) = _
      rw [hν]
      ring
    obtain ⟨p, hp⟩ := exists_left_coordinate_ne_zero Z a'
    have e₂ := e₁ (.inl p)
    rw [hJInl, hJInl, congrFun (combined_coordinates_add_period Z hl a') (.inl p), Pi.smul_apply, smul_eq_mul] at e₂
    have e₃ : (μ (a' + l))⁻¹ * ν = ex (256 * sym a' l) := (mul_right_cancel₀ hp e₂).symm
    funext i
    rw [e₁, e₃]
    rfl
  let S : Set (CombinedThetaIndex g m → ℂ) := ⋂ (P : MvPolynomial (CombinedThetaIndex g m) ℂ)
    (_ : ∀ a (c : ℂ), MvPolynomial.eval (c • combinedThetaCoords Z a) P = 0), {v | MvPolynomial.eval v (P.map (σ : ℂ →+* ℂ)) = 0}
  have ev (y : CombinedThetaIndex g m → ℂ) (P : MvPolynomial (CombinedThetaIndex g m) ℂ) :
      MvPolynomial.eval (fun i => σ (y i)) (P.map (σ : ℂ →+* ℂ)) = σ (MvPolynomial.eval y P) :=
    (MvPolynomial.eval₂_eq_eval_map _ _ _).symm.trans (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) y P).symm
  have hSMem (v) : v ∈ S ↔ ∃ (x : V (Fin g)) (d : ℂ), v = fun i => σ (d * combinedThetaCoords Z x i) := by
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hWitness
      by_cases v₀ : v = 0
      · exact ⟨0, 0, by rw [v₀]; funext i; simp⟩
      have y₀ : (fun i => σ.symm (v i)) ≠ 0 := fun z => v₀ (funext fun i => by
        simpa using congrArg σ (congrFun z i))
      obtain ⟨x, d, hx⟩ := mem_theta_cone_of_polynomial_zeros Z (fun l hl a => combined_coordinates_add_period Z hl a) (combined_coordinate_holomorphic Z)
        (fun a z => (exists_left_coordinate_ne_zero Z a).elim fun p hp => hp (congrFun z p)) y₀ fun P hP => by
          have e := ev (fun i => σ.symm (v i)) P
          simp only [RingEquiv.apply_symm_apply] at e
          rw [hWitness P hP] at e
          exact (map_eq_zero_iff _ σ.injective).1 e.symm
      refine ⟨x, d, funext fun i => ?_⟩
      have := congrArg σ (congrFun hx i)
      simpa using this
    · rintro ⟨x, d, rfl⟩ P hP
      rw [show (fun i => σ (d * combinedThetaCoords Z x i)) = fun i => σ ((d • combinedThetaCoords Z x) i) from rfl, ev, hP, map_zero]
  have closed : IsClosed S := isClosed_iInter fun P => isClosed_iInter fun _ =>
    isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  let G : V (Fin g) → ((Fin 4 → Fin m) × (Fin 4 → Fin m)) → ℂ := fun a' p => combinedThetaCoords Z a' (.inl p)
  let W : V (Fin g) → LayeredIndex (Fin g) 4 → ℂ := fun a' b => J a' (.inr b)
  have elim (a') : Sum.elim (G a') (W a') = J a' := funext fun i => by
    rcases i with p | b
    · exact (hJInl a' p).symm
    · rfl
  have cont : Continuous W := by
    refine continuous_unique_cone_completion closed (fun v hWitness d => ?_) (continuous_pi fun p => (combined_coordinate_holomorphic Z (.inl p)).continuous2)
      (fun a' => ?_) (fun v hWitness z => ?_) (fun a' v hWitness => ?_)
    · obtain ⟨x, d', rfl⟩ := (hSMem v).1 hWitness
      exact (hSMem _).2 ⟨x, σ.symm d * d', funext fun i => by simp [mul_assoc]⟩
    · rw [elim, hSMem]
      exact ⟨a₀ a', σ.symm (μ a')⁻¹, funext fun i => by simp [J]⟩
    · obtain ⟨x, d, rfl⟩ := (hSMem v).1 hWitness
      obtain ⟨p, hp⟩ := exists_left_coordinate_ne_zero Z x
      have : d = 0 := by
        have := z p
        simp only [map_mul, mul_eq_zero, map_eq_zero_iff _ σ.injective] at this
        exact this.resolve_right hp
      funext i
      simp [this]
    · obtain ⟨x, d, hx⟩ := (hSMem _).1 hWitness
      obtain ⟨x', hx'⟩ := ga.mem τ x
      obtain ⟨κ, hKappaNe6, hκ⟩ := left_block_galois_proportional Z mor hσ hx'.symm
      have hCoverEq : Z.cover a' = Z.cover x' := cover_eq_of_left_block_proportional Z (μ := σ d * κ) fun p => by
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hκ] at this
        rw [this]
        ring
      obtain ⟨ν, -, hν⟩ := gen x a' (hx'.symm.trans hCoverEq.symm)
      have one : σ d * ν = 1 := by
        obtain ⟨p, hp⟩ := exists_left_coordinate_ne_zero Z a'
        have := congrFun hx (.inl p)
        simp only [Sum.elim_inl, map_mul, hν, hJInl] at this
        exact mul_right_cancel₀ hp (by linear_combination this.symm)
      funext b
      have := congrFun hx (.inr b)
      simp only [Sum.elim_inr, map_mul, hν] at this
      rw [this, ← mul_assoc, one, one_mul]
  refine ⟨fun x => W ((4 : ℝ)⁻¹ • x), cont.comp (continuous_const_smul _), fun l hl a => ?_, fun a a' h => ?_⟩
  · have e : (4 : ℝ)⁻¹ • (a + 4 • l) = (4 : ℝ)⁻¹ • a + l := by
      rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    have s : (256 : ℂ) * sym ((4 : ℝ)⁻¹ • a) l = 16 * sym a (4 • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left2, sym_smul_right2]
      push_cast
      ring
    funext b
    simp only [W, e, hJTranslate l hl, Pi.smul_apply, smul_eq_mul, s]
  · obtain ⟨ν, -, hν⟩ := gen a a' h
    refine ⟨ν, funext fun b => ?_⟩
    have e : (4 : ℝ)⁻¹ • (4 • a') = a' := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num
    simp only [Pi.smul_apply, smul_eq_mul, W, e]
    exact hν (.inr b)

end PeriodLatticeRealization.ConcreteEstimates.LawExists
