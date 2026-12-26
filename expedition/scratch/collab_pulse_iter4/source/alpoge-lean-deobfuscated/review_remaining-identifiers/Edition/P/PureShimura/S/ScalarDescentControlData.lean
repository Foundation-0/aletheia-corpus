/- Reading edition
Describes descent of matrices over a number field to rationals via the trace form, proving
injectivity, commutation and form identities, and constructing control assignments for
subdata.
-/

import P.PureShimura.R.RationalFunctionalsAndRepresentationMaps
import P.PureShimura.R.ReductionSectionIntertwining

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ScalarDescent
open Matrix Finset PureShimura2.L PureShimura2.Top.U
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum AdmissibleExtension)
open E.Estimates31 (adCentralizer mem_centralizer_iff3 ad_mulVec_of_mem ratCastMatrix_mem_adCentralizer adCentralizer_mul_comm ratVecCast_sub)
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {ε : SquareMatrix n F} {P : Matrix (Fin n) (Fin m) F}
abbrev rationalTrace (F : Type) [Field F] [NumberField F] : F →ₗ[ℚ] ℚ := Algebra.trace ℚ F
theorem eq_of_trace_map_smul {A B : Matrix (Fin n) (Fin m) F} (h : ∀ f : F, (f • A).map (rationalTrace F) = (f • B).map (rationalTrace F)) : A = B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((traceForm_nondegenerate ℚ F).1 _ fun f => by
    rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, sub_eq_zero]; exact congrFun₂ (h f) i j)
variable (P) in
def UniformPowerComparison : Subalgebra ℚ (SquareMatrix n F × SquareMatrix m ℚ) := ((slotDegree P).restrictScalars ℚ).comap ((AlgHom.id ℚ _).prodMap (ratMatrixAlgHom F))
theorem progression2 {A B} : (A, B) ∈ UniformPowerComparison P ↔ P * hqMem3 F B = A * P := .rfl
theorem embedding_intertwines (τ : F →+* ℝ) {A B} (h : (A, B) ∈ UniformPowerComparison P) : P.map τ * realSquareMatrix B = A.map τ * P.map τ := by
  rw [← Matrix.map_mul, ← progression2.1 h, Matrix.map_mul, ratMatrix_map_ringHom]; rfl
variable (P) in
def coordForm (ψ : SquareMatrix n ℚ) : SquareMatrix m ℚ := (Pᵀ * hqMem3 F ψ * P).map (rationalTrace F)
theorem adjoin_eq_ev {ψ : SquareMatrix n ℚ} {A B A' B'} (h : (A, B) ∈ UniformPowerComparison P) (h' : (A', B') ∈ UniformPowerComparison P) (e : Aᵀ * hqMem3 F ψ = hqMem3 F ψ * A') :
    Bᵀ * coordForm P ψ = coordForm P ψ * B' := by
  rw [coordForm, ← map_rat_mul_real, ← map_real_mul_rat, Matrix.mul_assoc _ P, progression2.1 h', ← Matrix.mul_assoc (_ * _), Matrix.mul_assoc _ _ A', ← e, ← Matrix.mul_assoc Pᵀ,
    ← transpose_mul, ← progression2.1 h, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
theorem coordForm_real_sum {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (h : ∀ x, (rationalTrace F x : ℝ) = ∑ i, τ i x) (ψ : SquareMatrix n ℚ) :
    realSquareMatrix (coordForm P ψ) = ∑ i, (P.map (τ i))ᵀ * realSquareMatrix ψ * P.map (τ i) := Matrix.ext fun a b => (h _).trans (by
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun i _ => by rw [show realSquareMatrix ψ = _ from (ratMatrix_map_ringHom (τ i) ψ).symm, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]; rfl)
variable (ε P) in
structure EmbeddingData : Prop where
  fix : ε * P = P
  inj : ∀ x, P *ᵥ padicVal F x = 0 → x = 0
  jet_block_map_eq_top : ∀ w, ∃ x, P *ᵥ padicVal F x = ε *ᵥ w
namespace EmbeddingData
variable (h : EmbeddingData ε P)
include h
theorem eq_of_proj_mulVec_eq {x y : Vec2 m ℚ} (e : P *ᵥ padicVal F x = P *ᵥ padicVal F y) : x = y := sub_eq_zero.1 (h.inj _ (by rw [ratVecCast_sub, mulVec_sub, e, sub_self]))
theorem eq_of_proj_mul_ratCastMatrix_eq {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * hqMem3 F A = P * hqMem3 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.eq_of_proj_mulVec_eq (by rw [← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec, mulVec_mulVec, mulVec_mulVec, e])
theorem exists_uniform_period_probe (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * hqMem3 F B = ε * A := by
  choose x hx using fun j => h.jet_block_map_eq_top fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem mul_eq_of_mul_projector_eq {A B : SquareMatrix n F} (e : A * P = B * P) : A * ε = B * ε := by
  obtain ⟨C, c⟩ := h.exists_uniform_period_probe (1 : SquareMatrix n F)
  rw [← mul_one ε, ← c, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem id2 : ε * ε = ε := (h.mul_eq_of_mul_projector_eq (h.fix.trans (Matrix.one_mul P).symm)).trans (one_mul ε)
theorem ex {A : SquareMatrix n F} (c : Commute A ε) : ∃ B, (A, B) ∈ UniformPowerComparison P :=
  (h.exists_uniform_period_probe (A * P)).imp fun _ e => progression2.2 (e.trans (by rw [← Matrix.mul_assoc, ← c.eq, Matrix.mul_assoc, h.fix]))
variable {A A' : SquareMatrix n F} {B B' : SquareMatrix m ℚ}
theorem huSpec3 (a : (A, B) ∈ UniformPowerComparison P) (b : (A', B') ∈ UniformPowerComparison P) (e : A = A') : B = B' := h.eq_of_proj_mul_ratCastMatrix_eq ((progression2.1 a).trans (e ▸ (progression2.1 b).symm))
theorem stabilizer_proj_eq_of_cond_indep (a : (A, B) ∈ UniformPowerComparison P) (b : (A', B') ∈ UniformPowerComparison P) (e : Commute A A') : B * B' = B' * B := h.huSpec3 (mul_le_pow_add5 a b) (mul_le_pow_add5 b a) e
theorem commute_of_descended_commute (a : (A, B) ∈ UniformPowerComparison P) (b : (A', B') ∈ UniformPowerComparison P) (c : A * ε = A) (c' : Commute A' ε) (e : B * B' = B' * B) : A * A' = A' * A := by
  have := h.mul_eq_of_mul_projector_eq ((progression2.1 (mul_le_pow_add5 a b :)).symm.trans ((congrArg (P * hqMem3 F ·) e).trans (progression2.1 (mul_le_pow_add5 b a :))))
  rwa [mul_assoc, c'.eq, ← mul_assoc, c, mul_assoc, c] at this
theorem translateWitt (e : (A, B) ∈ UniformPowerComparison P) : B.trace = rationalTrace F (A * ε).trace := by
  let T : Vec2 m ℚ →ₗ[ℚ] Vec2 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ padicVal F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ padicVal F x)
    rw [mulVec_mulVec _ A, ← progression2.1 e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.fix, ratCastMatrix_mulVec, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← E.Estimates31.trace_restrictScalars_eq_trace_trace]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ padicVal F (S (ε *ᵥ w)) = (A * ε) *ᵥ w
  obtain ⟨x, hx⟩ := h.jet_block_map_eq_top w
  rw [← hx, s, hx, mulVec_mulVec]
theorem dualValuation {ψ : SquareMatrix n ℚ} (s : εᵀ * hqMem3 F ψ = hqMem3 F ψ * ε) {C : Matrix (Fin m) (Fin n) ℚ} {f : F} (e : P * hqMem3 F C = f • ε) :
    (f • (hqMem3 F ψ * P)).map (rationalTrace F) = Cᵀ * coordForm P ψ := by
  rw [coordForm, ← map_rat_mul_real, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show hqMem3 F Cᵀ = (hqMem3 F C)ᵀ from rfl, ← transpose_mul, e, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, s, Matrix.mul_assoc, h.fix]
theorem det {ψ : SquareMatrix n ℚ} (s : εᵀ * hqMem3 F ψ = hqMem3 F ψ * ε) (d : ψ.det ≠ 0) : (coordForm P ψ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have : hqMem3 F ψ * P * hqMem3 F (replicateCol (Fin 1) x) = 0 := eq_of_trace_map_smul fun f => by
    obtain ⟨C, c⟩ := h.exists_uniform_period_probe (f • 1 : SquareMatrix n F)
    rw [← Matrix.smul_mul, map_real_mul_rat, h.dualValuation s (c.trans (by rw [mul_smul_comm, mul_one])), Matrix.mul_assoc, ← replicateCol_mulVec, e]
    simp
  refine x0 (h.inj x (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det ψ).2 d.isUnit).map (ratMatrixAlgHom F)) ?_))
  rw [mulVec_mulVec, mulVec_zero]
  exact funext fun i => congrFun₂ this i 0
theorem exists_compatible_lift3 {c : SquareMatrix m ℚ} (o : ∀ f : F, ∃ Ω, (f • 1, Ω) ∈ UniformPowerComparison P ∧ c * Ω = Ω * c) : ∃ C, (C, c) ∈ UniformPowerComparison P ∧ C * ε = C := by
  obtain ⟨C, e⟩ := h.exists_uniform_period_probe (1 : SquareMatrix n F)
  rw [mul_one] at e
  have : ∀ w, ∃ x, P *ᵥ padicVal F x = ε *ᵥ w ∧ (P * hqMem3 F (c * C)) *ᵥ w = P *ᵥ padicVal F (c *ᵥ x) := fun w => evalRight (W :=
    { carrier := {w | ∃ x, P *ᵥ padicVal F x = ε *ᵥ w ∧ (P * hqMem3 F (c * C)) *ᵥ w = P *ᵥ padicVal F (c *ᵥ x)}
      add_mem' := fun ⟨x, a, b⟩ ⟨y, a', b'⟩ => ⟨x + y, by
        simp only [mulVec_add, show ∀ x y : Vec2 m ℚ, padicVal F (x + y) = padicVal F x + padicVal F y from fun _ _ => funext fun _ => Rat.cast_add _ _, a, b, a', b',
          and_self]⟩
      zero_mem' := ⟨0, by simp [show padicVal F (0 : Vec2 m ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a, b⟩ => let ⟨Ω, u, v⟩ := o f; ⟨Ω *ᵥ x, by
        rw [mulVec_mulVec _ c, v, ← mulVec_mulVec _ Ω, mulVec_smul, mulVec_smul, ← a, b, ← ratCastMatrix_mulVec Ω, ← ratCastMatrix_mulVec Ω, mulVec_mulVec, mulVec_mulVec,
          progression2.1 u]
        simp [smul_mulVec]⟩ }) fun φ => ⟨C *ᵥ (φ ∘ w), by rw [← ratCastMatrix_mulVec, mulVec_mulVec, e]; rfl, by
      rw [mulVec_mulVec _ c, ← ratCastMatrix_mulVec, mulVec_mulVec]; rfl⟩
  have k : P * hqMem3 F c = P * hqMem3 F (c * C) * P := Matrix.ext fun i j => by
    obtain ⟨x, a, b⟩ := this (P *ᵥ padicVal F (Pi.single j 1))
    rw [mulVec_mulVec, h.fix] at a
    rw [h.eq_of_proj_mulVec_eq a, ← ratCastMatrix_mulVec, mulVec_mulVec, mulVec_mulVec, E.Estimates31.ratVecCast_single_one, mulVec_single_one, mulVec_single_one] at b
    exact (congrFun b i).symm
  exact ⟨_, progression2.2 k, by rw [← e, ← Matrix.mul_assoc, ← k, castMatrix_mul6, Matrix.mul_assoc]⟩
end EmbeddingData
structure DescentData3 (D₀ D : Datum2) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ω : F →+* SquareMatrix D.n ℚ) (ε : SquareMatrix D₀.n F) (G : Matrix (Fin D₀.n) (Fin D.n) F) :
    Prop where
  lieCenter : ∀ c, c ∈ boundedIntegralGeneratorData D ↔ ∃ x, ω x = c
  g : EmbeddingData ε G
  c : ε ∈ adCentralizer D₀.L F
  i : G * hqMem3 F ι = ε
  o : ∀ f, G * hqMem3 F (ω f) = f • G
  l : IsAdjointIntertwiner D.L D₀.L G
variable {D₀ D : Datum2} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω : F →+* SquareMatrix D.n ℚ}
theorem exists_control_assignment (s₀ : isIrreducibleDatum D₀) (b : AdmissibleExtension D₀ D ι N X) (h : ∀ c, c ∈ boundedIntegralGeneratorData D ↔ ∃ x, ω x = c) : ∃ ε G, DescentData3 D₀ D ι ω ε G := by
  have c : ∀ f, ω f ∈ boundedIntegralGeneratorData D := fun f => (h _).2 ⟨f, rfl⟩
  have u := (killing_det_ne_zero (R := ℚ) D₀.mem).isUnit
  obtain ⟨M, hM⟩ : ∃ M, killingMatrix2 D₀.L ℚ * M = ιᵀ * killingMatrix2 D.L ℚ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix _ _ F, ∀ f : F, (f • H).map (rationalTrace F) = M * ω f := ⟨of fun i j =>
    ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm ((entryAddMonoidHom ℚ i j).comp
      ((addMonoidHomMulLeft M).comp ω.toAddMonoidHom)).toRatLinearMap, fun f => Matrix.ext fun i j =>
      (congrArg (rationalTrace F) (mul_comm _ _)).trans (LinearMap.BilinForm.apply_toDual_symm_apply (hB := traceForm_nondegenerate ℚ F) _ f)⟩
  have ho : ∀ f, H * hqMem3 F (ω f) = f • H := fun f => eq_of_trace_map_smul fun g => by
    rw [← Matrix.smul_mul, map_real_mul_rat, smul_smul, hH, hH, map_mul, Matrix.mul_assoc]
  have slotDegree : ∀ A₀ A A₀' A', ι * A₀' = A' * ι → A₀'ᵀ * killingMatrix2 D₀.L ℚ = killingMatrix2 D₀.L ℚ * A₀ → A'ᵀ * killingMatrix2 D.L ℚ = killingMatrix2 D.L ℚ * A →
      (∀ f, ω f * A = A * ω f) → H * hqMem3 F A = hqMem3 F A₀ * H := fun A₀ A A₀' A' e e₀ e₁ k => eq_of_trace_map_smul fun f => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, map_real_mul_rat, map_rat_mul_real, hH, Matrix.mul_assoc, k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← nonsing_inv_mul_cancel_left _ (M * A) u, ← Matrix.mul_assoc _ M, hM, Matrix.mul_assoc ιᵀ, ← e₁, ← Matrix.mul_assoc ιᵀ, ← transpose_mul, ← e,
      transpose_mul, Matrix.mul_assoc A₀'ᵀ, ← hM, ← Matrix.mul_assoc A₀'ᵀ, e₀, Matrix.mul_assoc _ A₀, nonsing_inv_mul_cancel_left _ _ u]
  have ha : ∀ x, H * hqMem3 F (ad D.L ℚ (ι *ᵥ x)) = hqMem3 F (ad D₀.L ℚ x) * H := fun x => slotDegree _ _ (-_) (-_)
    (by rw [Matrix.mul_neg, Matrix.neg_mul, b.2.2.1 x]) (by rw [transpose_neg, neg_mul, ad_transpose_killing, neg_neg])
    (by rw [transpose_neg, neg_mul, ad_transpose_killing, neg_neg]) fun f => c f _
  have hi : ∀ x, H *ᵥ padicVal F x = 0 → x = 0 := fun x e => eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero _ fun v =>
    GaloisTransferData.gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (killingMatrix2 D.L ℚ *ᵥ x))) (fun w m y => by
      obtain ⟨f, rfl⟩ := (h w).1 m
      have : (M * ω f) *ᵥ x = 0 := funext fun i => by
        simpa [← hH, mulVec, dotProduct, padicVal, mul_sum, mul_comm _ ((x _ : ℚ) : F), mul_left_comm f, pm, mul_comm (x _)] using
          congrArg (fun v => rationalTrace F (f * v i)) e
      refine (dotProduct_comm (killingMatrix2 D.L ℚ *ᵥ x) _).trans ?_
      rw [ mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_mul, Matrix.mul_assoc,
        (GaloisTransferData.slotOf m).killingMatrix2, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, ← mulVec_mulVec, this, mulVec_zero, dotProduct_zero]) v)
  have i0 : H * hqMem3 F ι ≠ 0 := fun e => (GaloisTransferData.hNormLeR s₀).ne' (by
    rw [← b.2.1, show ι = 0 from ext_iff_mulVec.2 fun x => (hi _ (by rw [← ratCastMatrix_mulVec, mulVec_mulVec, e, zero_mulVec])).trans (zero_mulVec _).symm,
      rank_zero])
  have h0 : H ≠ 0 := fun e => i0 (by rw [e, Matrix.zero_mul])
  have : ∀ a ∈ adCentralizer D₀.L ℚ, ∃ f : F, hqMem3 F a * H = f • H := fun a m => by
    obtain ⟨w, m', e⟩ := GaloisTransferData.exists_centralizer_transport s₀ b (mem_centralizer_iff3.1 m)
    obtain ⟨f, rfl⟩ := (h w).1 m'
    exact ⟨f, (slotDegree _ _ _ _ e (GaloisTransferData.slotOf (mem_centralizer_iff3.1 m)).killingMatrix2 (GaloisTransferData.slotOf m').killingMatrix2 fun g => by rw [← map_mul, mul_comm, map_mul]).symm.trans (ho f)⟩
  choose! j hj using this
  obtain ⟨ε, e1, e2, hEpsilonCond, hEpsilonProjection, hEpsilonAux⟩ := E.Estimates31.gradedProjector s₀ j (smul_left_injective F h0 ((hj 1 (one_mem _)).symm.trans (by simp [castMatrix_one4])))
    fun a p a' q => ⟨smul_left_injective F h0 ((hj _ (add_mem p q)).symm.trans (by
      rw [ratMatrix_eq_mapMatrix, map_add, Matrix.add_mul, ← ratMatrix_eq_mapMatrix, ← ratMatrix_eq_mapMatrix, hj a p, hj a' q]; exact (add_smul _ _ _).symm)),
      smul_left_injective F h0 ((hj _ (mul_mem p q)).symm.trans (by
        rw [castMatrix_mul6, Matrix.mul_assoc, hj a' q, Matrix.mul_smul, hj a p, smul_smul, mul_comm]))⟩
  have fx : ε * H = H := by
    obtain ⟨t, a, b⟩ := matrix_mem_of_rat_functionals (X := ε) {
      carrier := {X | ∃ t : F, X * H = t • H ∧ X * ε = t • ε}
      add_mem' := fun ⟨t, a, b⟩ ⟨s, a', b'⟩ => ⟨t + s, by simp only [Matrix.add_mul, add_smul, a, b, a', b', and_self]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun f _ ⟨t, a, b⟩ => ⟨f * t, by simp only [Matrix.smul_mul, smul_smul, a, b, and_self]⟩ } fun φ =>
      have := mem_centralizer_iff3.2 (map_functional_mem_centralizer φ e1); ⟨_, hj _ this, hEpsilonProjection _ this⟩
    rw [a, smul_left_injective F hEpsilonCond (b.symm.trans (e2.trans (one_smul F ε).symm)), one_smul]
  have c1 : H * hqMem3 F ι ∈ adCentralizer D₀.L F := E.Estimates31.mem_adCentralizer_of_comm_ratCast fun x => by
    rw [Matrix.mul_assoc, ← castMatrix_mul6, b.2.2.1, castMatrix_mul6, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := hEpsilonAux _ c1
  rw [adCentralizer_mul_comm D₀.mem c1 e1, ← Matrix.mul_assoc, fx] at ht
  have t0 : t ≠ 0 := fun e => i0 (by rw [ht, e, zero_smul])
  have g1 : t⁻¹ • H * hqMem3 F ι = ε := by rw [Matrix.smul_mul, ht, inv_smul_smul₀ t0]
  have g2 : ∀ f, t⁻¹ • H * hqMem3 F (ω f) = f • t⁻¹ • H := fun f => by rw [Matrix.smul_mul, ho, smul_comm]
  have hEpsilonFixScaledH : ε * t⁻¹ • H = t⁻¹ • H := by rw [Matrix.mul_smul, fx]
  have hScaledHIntertwines : ∀ x, t⁻¹ • H * hqMem3 F (ad D.L ℚ (ι *ᵥ x)) = hqMem3 F (ad D₀.L ℚ x) * t⁻¹ • H := fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, ha]
  have hScaledHReflectsZero : ∀ x, (t⁻¹ • H) *ᵥ padicVal F x = 0 → x = 0 := fun x e => hi x ((smul_eq_zero.1 ((smul_mulVec _ _ _).symm.trans e)).resolve_left
    (inv_ne_zero t0))
  generalize t⁻¹ • H = G at g1 g2 hEpsilonFixScaledH hScaledHIntertwines hScaledHReflectsZero
  let W : Submodule F (Vec2 D.n F) := LinearMap.eqLocus (mulLinearMap F G ∘ₗ adLinear D.L F)
    ((mulLinearMap F).flip G ∘ₗ adLinear D₀.L F ∘ₗ G.mulVecLin)
  refine ⟨ε, G, h, ⟨hEpsilonFixScaledH, hScaledHReflectsZero, fun w => evalRight (W :=
    { carrier := {w | ∃ x, G *ᵥ padicVal F x = ε *ᵥ w}
      add_mem' := fun ⟨x, a⟩ ⟨y, a'⟩ => ⟨x + y, by rw [mulVec_add, ← a, ← a', ← mulVec_add]; exact congrArg _ (funext fun _ => Rat.cast_add _ _)⟩
      zero_mem' := ⟨0, by simp [show padicVal F (0 : Vec2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a⟩ => ⟨ω f *ᵥ x, by rw [← ratCastMatrix_mulVec, mulVec_mulVec, g2, smul_mulVec, a, mulVec_smul]⟩ }) fun φ =>
    ⟨ι *ᵥ (φ ∘ w), by rw [← ratCastMatrix_mulVec, mulVec_mulVec, g1]; rfl⟩⟩, e1, g1, g2, fun x => evalRight (W := W) fun φ => GaloisTransferData.gen b
      (P := (W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ F).compLeft _)) (fun w m y => ?_) (φ ∘ x)⟩
  obtain ⟨f, rfl⟩ := (h w).1 m
  change G * ad D.L F (padicVal F _) = ad D₀.L F (G *ᵥ padicVal F _) * G
  rw [ad_ratCast_eq_ratCastMatrix_ad, (GaloisTransferData.slotOf m).ad, castMatrix_mul6, ← Matrix.mul_assoc, g2, Matrix.smul_mul, hScaledHIntertwines, ← ratCastMatrix_mulVec, ← ratCastMatrix_mulVec, mulVec_mulVec, mulVec_mulVec, g2,
    Matrix.smul_mul, g1, smul_mulVec, ad_smul, ad_mulVec_of_mem e1, mem_centralizer_iff3.1 e1, Matrix.smul_mul, Matrix.mul_assoc, hEpsilonFixScaledH, ad_ratCast_eq_ratCastMatrix_ad]
variable {ε : SquareMatrix D₀.n F} {G : Matrix (Fin D₀.n) (Fin D.n) F} (g : DescentData3 D₀ D ι ω ε G)
include g
theorem DescentData3.perm_apply_eq_of_fixes_torsion (x) : ε *ᵥ G *ᵥ x = G *ᵥ x := by rw [mulVec_mulVec, g.g.fix]
theorem DescentData3.logDeriv2 (f) : (f • 1, ω f) ∈ UniformPowerComparison G := progression2.2 ((g.o f).trans (by simp))
theorem DescentData3.killingMatrix2 : killingMatrix2 D.L ℚ = coordForm G (killingMatrix2 D₀.L ℚ) := Matrix.ext fun i j => by
  have k := fun i => (progression2 (A := ad D₀.L F (G *ᵥ Pi.single i 1))).2 (by rw [← g.l, ← ad_ratCast_eq_ratCastMatrix_ad, E.Estimates31.ratVecCast_single_one])
  have := g.g.translateWitt (mul_le_pow_add5 (k i) (k j))
  rw [← killing_eq_trace_ad_mul, mul_assoc, ← mem_centralizer_iff3.1 g.c, ← ad_mulVec_of_mem g.c, g.perm_apply_eq_of_fixes_torsion, ← killing_eq_trace_ad_mul, ← vecMul_transpose G (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec] at this
  rw [coordForm, show hqMem3 F (PureShimura2.killingMatrix2 D₀.L ℚ) = PureShimura2.killingMatrix2 D₀.L F from Matrix.ext fun _ _ => Rat.cast_intCast _]
  simpa using this
variable (b : AdmissibleExtension D₀ D ι N X)
include b
theorem DescentData3.slotDegree {t₀ t} (e : t * ι = ι * t₀) (c : ∀ w ∈ boundedIntegralGeneratorData D, w * t = t * w) (c₀ : ∀ w ∈ boundedIntegralGeneratorData D₀, w * t₀ = t₀ * w) :
    (hqMem3 F t₀, t) ∈ UniformPowerComparison G ∧ Commute (hqMem3 F t₀) ε := by
  have k : Commute (hqMem3 F t₀) ε := matrix_mem_of_rat_functionals (LinearMap.eqLocus (.mulLeft F (hqMem3 F t₀)) (.mulRight F (hqMem3 F t₀))) fun φ =>
    Commute.map (c₀ _ (map_functional_mem_centralizer φ g.c)).symm (ratMatrixAlgHom F)
  obtain ⟨t', h⟩ := g.g.ex k
  refine ⟨GaloisTransferData.unique_of_compatible b (fun w m => ?_) c (g.g.eq_of_proj_mul_ratCastMatrix_eq ?_) ▸ h, k⟩
  · obtain ⟨f, rfl⟩ := (g.lieCenter w).1 m
    exact g.g.stabilizer_proj_eq_of_cond_indep (g.logDeriv2 f) h ((Commute.one_left _).smul_left f)
  · rw [e, castMatrix_mul6, castMatrix_mul6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, progression2.1 h, Matrix.mul_assoc, g.i, k.eq]
variable (s₀ : isIrreducibleDatum D₀)
include s₀
theorem DescentData3.exists_scalar {c} (m : c ∈ boundedIntegralGeneratorData D₀) : ∃ f, ι * c = ω f * ι ∧ ε * hqMem3 F c = f • ε := by
  obtain ⟨w, m', e⟩ := GaloisTransferData.exists_centralizer_transport s₀ b m
  obtain ⟨f, rfl⟩ := (g.lieCenter w).1 m'
  exact ⟨f, e, by rw [← g.i, Matrix.mul_assoc, ← castMatrix_mul6, e, castMatrix_mul6, ← Matrix.mul_assoc, g.o, Matrix.smul_mul]⟩
theorem DescentData3.lie_mem_range (s : isIrreducibleDatum D) : (D₀.n : ℚ) • ε.map (rationalTrace F) = (D.n : ℚ) • 1 := sub_eq_zero.1 (E.Estimates31.auxNode s₀ (sub_mem
    (Subalgebra.smul_mem _ (mem_centralizer_iff3.2 (map_functional_mem_centralizer _ g.c)) _) (Subalgebra.smul_mem _ (one_mem _) _)) fun c m => by
  obtain ⟨f, e, k⟩ := g.exists_scalar b s₀ (mem_centralizer_iff3.1 m)
  have t := GaloisTransferData.trace_transfer s₀ s b (A₀ := realMatrix c) (A := realMatrix (ω f)) (by rw [← ratMatrixToReal_mul, ← e, ratMatrixToReal_mul]) fun P p => p.mul_eq_smul_one_of_reverse (GaloisTransferData.centralizer_cast_slot ((g.lieCenter _).2 ⟨f, rfl⟩))
  have q : ∀ {n} (A : SquareMatrix n ℚ), (realMatrix A).trace = A.trace := fun A => (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
  rw [q, q, g.g.translateWitt (g.logDeriv2 f), smul_mul_assoc, one_mul, ← k, AddMonoidHom.map_trace (rationalTrace F), map_real_mul_rat] at t
  rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, one_mul, trace_smul, trace_smul, sub_eq_zero]
  exact_mod_cast t)

end PureShimura2.ModularFunctionBounds.ScalarDescent
