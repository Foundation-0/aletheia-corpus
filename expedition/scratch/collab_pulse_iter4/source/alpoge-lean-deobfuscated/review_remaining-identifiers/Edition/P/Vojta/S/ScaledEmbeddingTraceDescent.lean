/- Reading edition
Shows that scaled embedding differentials commute with weighted traces and uses this
compatibility to descend tangent relations from a number field to rational data.
-/

module
public import P.Vojta.S.ScaledEmbeddingGeneratorStatements
public import P.Vojta.T.TraceDualArithmeticBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta Module
open ArithmeticCore.V.AbcCriteria (placeNorm)
open Fintype (card)
open scoped Pointwise

variable {γ σ : Type} {s r : ℕ}

private theorem map_eval_parametric_polynomial {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (c : γ → S)
    (x : Fin s → S) (Θ : S) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    φ (evalCoeffPoly c x Θ W) = evalCoeffPoly (φ ∘ c) (φ ∘ x) (φ Θ) W := by
  rw [evalCoeffPoly, evalCoeffPoly, Polynomial.hom_eval₂]
  congr 1
  ext i
  · simp [evaluationHom2]
  · cases i <;> simp [evaluationHom2]

private theorem residue_ratio_eq_sum_single [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.residueRatio c t ϑ z f = ∑ k, z k * 𝒮.residueRatio c t ϑ (Pi.single k 1) f := by
  classical
  simp only [ScaledEmbedding.residueRatio, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem log_deriv_eq_sum_single [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ z l = ∑ k, z k * 𝒮.logDeriv4 c t ϑ (Pi.single k 1) l := by
  simp only [ScaledEmbedding.logDeriv4, residue_ratio_eq_sum_single 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

private theorem map_log_deriv [Fintype γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    φ (𝒮.logDeriv4 c t ϑ z l) = 𝒮.logDeriv4 (φ ∘ c) (φ ∘ t) (φ ϑ) (φ ∘ z) l := by
  simp [ScaledEmbedding.logDeriv4, ScaledEmbedding.residueRatio, map_div₀, map_sub, map_mul, map_sum, map_eval_parametric_polynomial]

private theorem map_coord {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (l : σ ⊕ Fin r) :
    φ (𝒮.coord2 c t ϑ l) = 𝒮.coord2 (φ ∘ c) (φ ∘ t) (φ ϑ) l := by
  simp [ScaledEmbedding.coord2, map_div₀, map_eval_parametric_polynomial]

private theorem regular_map {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (h : 𝒮.Regular2 c t ϑ) : 𝒮.Regular2 (φ ∘ c) (φ ∘ t) (φ ϑ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun l => ?_⟩
  · rw [← map_eval_parametric_polynomial, h1, map_zero]
  · rw [← map_eval_parametric_polynomial]; exact (map_ne_zero φ).2 h2
  · rw [← map_coord]; exact (map_ne_zero φ).2 (h3 l)


private theorem comp_single_one [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (k : γ ⊕ Fin s) :
    φ ∘ (Pi.single k 1 : γ ⊕ Fin s → S) = Pi.single k 1 := by
  funext x
  by_cases hx : x = k
  · subst hx; simp
  · simp [hx]

private theorem log_deriv_sum_elim_eq_add_sums [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.logDeriv4 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.logDeriv4 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [log_deriv_eq_sum_single, Fintype.sum_sum_type]
  rfl

private theorem minor_eq_det_log_deriv_single [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)
    (I : Fin s → σ ⊕ Fin r) :
    𝒮.logDerivMinor c t ϑ I = (Matrix.of fun j i => 𝒮.logDeriv4 c t ϑ (Pi.single (.inr j) 1) (I i)).det := by
  unfold ScaledEmbedding.logDerivMinor
  congr 1
  ext j i
  rw [Matrix.of_apply, Matrix.of_apply, log_deriv_sum_elim_eq_add_sums]
  simp [Pi.single_apply]

private theorem log_deriv_single_map [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (k : γ ⊕ Fin s) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 (φ ∘ c) (φ ∘ t) (φ ϑ) (Pi.single k 1) l = φ (𝒮.logDeriv4 c t ϑ (Pi.single k 1) l) := by
  rw [map_log_deriv, comp_single_one]

private theorem map_aeval_int {ι S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') (f : ι → S)
    (P : MvPolynomial ι ℤ) : φ (aeval f P) = aeval (φ ∘ f) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem log_deriv_scaled_trace [Fintype γ] [DecidableEq γ] {E : Type} [Field E] [NumberField E] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (c : γ → ℚ)
    (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (x : γ ⊕ Fin s → E) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (fun k => K * Algebra.trace ℚ E (ω * x k)) l = K * Algebra.trace ℚ E
      (ω * 𝒮.logDeriv4 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) x l) := by
  rw [log_deriv_eq_sum_single, log_deriv_eq_sum_single (z := x)]
  simp_rw [log_deriv_single_map]
  rw [TraceSpanReconstruction.trace_mul_sum_rat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem tangent_relations_scaled_trace [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ] {E : Type} [Field E] [NumberField E] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
    (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (K : ℕ) (ω : E) (u : γ → E)
    (h : 𝒮.isScaledTangentDirection ρ (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) u) :
    𝒮.isScaledTangentDirection ρ c t ϑ (fun k => K * Algebra.trace ℚ E (ω * u k)) := by
  intro i
  have e1 : ∀ l, 𝒮.logDeriv4 c t ϑ (Sum.elim (fun k => K * Algebra.trace ℚ E (ω * u k)) 0) l = K *
      Algebra.trace ℚ E (ω * 𝒮.logDeriv4 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ)
        (Sum.elim u 0) l) := by
    intro l
    rw [← log_deriv_scaled_trace]
    congr 1
    funext k
    cases k <;> simp
  simp_rw [e1]
  rw [← mul_zero (K : ℚ), ← map_zero (Algebra.trace ℚ E), ← mul_zero ω, ← h i, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.coord2 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) = algebraMap ℚ E ∘ 𝒮.coord2 c t ϑ :=
    funext fun l => (map_coord _ _ _ _ _ l).symm
  rw [hc, ← map_aeval_int, Function.comp_apply,
    show ω * (algebraMap ℚ E (aeval (𝒮.coord2 c t ϑ) (pderiv l (ρ i))) * (algebraMap ℚ E (𝒮.coord2 c t ϑ l) *
      𝒮.logDeriv4 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l)) =
      (aeval (𝒮.coord2 c t ϑ) (pderiv l (ρ i)) * 𝒮.coord2 c t ϑ l) • (ω *
      𝒮.logDeriv4 (algebraMap ℚ E ∘ c) (algebraMap ℚ E ∘ t) (algebraMap ℚ E ϑ) (Sum.elim u 0) l) by
      rw [Algebra.smul_def, map_mul]; ring, map_smul, smul_eq_mul]
  ring

private theorem minor_map [Fintype γ] [DecidableEq γ] {S S' : Type} [Field S] [Field S'] (φ : S →+* S') (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) :
    𝒮.logDerivMinor (φ ∘ c) (φ ∘ t) (φ ϑ) I = φ (𝒮.logDerivMinor c t ϑ I) := by
  rw [minor_eq_det_log_deriv_single, minor_eq_det_log_deriv_single, RingHom.map_det]
  congr 1
  ext j i
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, log_deriv_single_map]

private theorem nat_cast_is_integral {E : Type} [Field E] (m : ℕ) : IsIntegral ℤ (m : E) := by
  have : IsIntegral ℤ (algebraMap ℤ E (m : ℤ)) := isIntegral_algebraMap
  simpa using this

private theorem ht_int_cast_le_log3 (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm

theorem scaled_embedding_trace_descent : integralGeneratorDenominatorBound := by
  intro γ σ E _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ hT0 hW hd hy hN h1 hyh hz hq
  classical
  have hFinrankOne : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hFinrankOne.trans hd
  set R : ℝ := Real.exp (N * h) with hRDef
  have hNLe : (N : ℝ) ≤ N * h := by nlinarith
  have hRGe : 2 ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hR1 : 1 ≤ R := by linarith
  have hNLeR : (N : ℝ) ≤ R := by have := Real.add_one_le_exp (N * h); linarith
  have hmul : ∀ x ∈ y, Height.mulHeight₁ x ≤ R := by
    intro x hx
    rw [← Real.exp_log (Height.mulHeight₁_pos x), ← Height.logHeight₁_eq_log_mulHeight₁]
    apply Real.exp_le_exp.2
    have hx' := hyh x hx
    rw [ht, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx'
    have : (finrank ℚ E : ℝ) * h ≤ N * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by linarith)
    linarith
  have hconj : ∀ x ∈ y, ∀ τ : E →+* ℂ, ‖τ x‖ ≤ R := fun x hx τ =>
    (TraceSpanReconstruction.norm_embedding_le_mul_height3 x τ).trans (hmul x hx)
  choose hxPolar hDenNe6 hHeightLe41 hFactor15 using fun x : E => NumberField.exists_nat_le_mulHeight₁ x
  set D₀ : ℕ := ∏ x ∈ y, hxPolar x with hDDef4
  have hDenomIntegral : ∀ x ∈ y, IsIntegral ℤ ((D₀ : E) * x) := by
    intro x hx
    rw [hDDef4, ← Finset.mul_prod_erase y hxPolar hx, Nat.cast_mul, mul_comm (hxPolar x : E), mul_assoc]
    exact (nat_cast_is_integral _).mul (hFactor15 x)
  have hD0Le : (D₀ : ℝ) ≤ R ^ N := by
    rw [hDDef4, Nat.cast_prod]
    calc ∏ x ∈ y, (hxPolar x : ℝ) ≤ ∏ _x ∈ y, R :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun x hx => (hHeightLe41 x).trans (hmul x hx)
      _ = R ^ y.card := Finset.prod_const R
      _ ≤ R ^ N := pow_le_pow_right₀ hR1 hy
  set Y : Set E := (y : Set E)
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, hjLe, hj⟩ := TraceSpanReconstruction.exists_pow_stabilization_le_finrank M (Submodule.subset_span (Set.mem_insert _ _))
  have hjLeN : j ≤ N := hjLe.trans hd
  set F := M ^ j with hFEq5
  have hFMul : F * M ≤ F := by rw [hFEq5, ← pow_succ, hj]
  have hMulClosed : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    TraceSpanReconstruction.mul_pow_le_of_mul_le hFMul j (Submodule.mul_mem_mul ha hb)
  have hOneMem : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have hyMem : ∀ x ∈ y, x ∈ F := fun x hx => by
    simpa using hFMul (Submodule.mul_mem_mul hOneMem (Submodule.subset_span (Set.mem_insert_of_mem _ hx)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => hMulClosed _ ha _ hb
        one_mem' := hOneMem
        add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a hOneMem }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, hBasis, hrec⟩ := TraceSpanReconstruction.exists_trace_dual_expansion F _ (Submodule.span_pow _ j).symm hinv
  have hOmegaBound : ∀ i, (∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω i) := by
    intro i
    obtain ⟨hPowBound37, h2'⟩ := TraceSpanReconstruction.embedding_and_integrality_of_set_pow Y D₀ hR1 (fun x hx => ⟨hconj x hx, hDenomIntegral x hx⟩) j (ω i) (hBasis i)
    refine ⟨fun τ => (hPowBound37 τ).trans (pow_le_pow_right₀ hR1 hjLeN), ?_⟩
    rw [show (D₀ : E) ^ N * ω i = (D₀ : E) ^ (N - j) * ((D₀ : E) ^ j * ω i) by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjLeN]]
    exact ((nat_cast_is_integral D₀).pow _).mul h2'
  set φ : ℚ →+* E := algebraMap ℚ E with hφ
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have hzSpan : ∀ b, z b ∈ Submodule.span E (Set.range U) := by
    intro b
    have e : z b = ∑ i, β i • U (i, b) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (hyMem _ (hz b k))]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, b), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.logDeriv4 (φ ∘ c) t₀ hT0 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.logDeriv4 (φ ∘ c) t₀ hT0 (Pi.single (.inr j) 1) (.inl i)
  have hLogDerivEq : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.logDeriv4 (φ ∘ c) t₀ hT0 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [log_deriv_sum_elim_eq_add_sums]
    rfl
  obtain ⟨e, he⟩ := TraceSpanReconstruction.exists_spanning_selection_mod_row_space A T U z hzSpan fun v => by
    obtain ⟨normalizedY, y', hWitness⟩ := hW.2.2.1 v
    exact ⟨normalizedY, y', funext fun i => by rw [hWitness i, hLogDerivEq, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun b => (e b).elim 0 fun p => ω p.1
  let b' : Fin (card σ) → Fin (card σ) := fun b => (e b).elim b fun p => p.2
  have hElimEq : ∀ b, (e b).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' b * z (b' b) k)) := by
    intro b
    simp only [U, ω', b']
    cases e b <;> funext k <;> simp
  have hOmegaSpec2 : ∀ b, (∀ τ : E →+* ℂ, ‖τ (ω' b)‖ ≤ R ^ N) ∧ IsIntegral ℤ ((D₀ : E) ^ N * ω' b) := by
    intro b
    cases hb : e b with
    | none => simp [ω', hb, isIntegral_zero, pow_nonneg (zero_le_one.trans hR1)]
    | some p => simpa [ω', hb] using hOmegaBound p.1
  set K : ℕ := D₀ ^ (N + 1) with hK
  have hKLe : (K : ℝ) ≤ R ^ (N * (N + 1)) := by
    rw [hK, Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hD0Le _
  have hint : ∀ b k, ∃ m : ℤ, (m : ℚ) = K * Algebra.trace ℚ E (ω' b * z (b' b) k) := by
    intro b k
    obtain ⟨m, hm⟩ := TraceSpanReconstruction.exists_int_eq_trace_of_integral ((hOmegaSpec2 b).2.mul (hDenomIntegral _ (hz _ k)))
    refine ⟨m, ?_⟩
    rw [hm, show (D₀ : E) ^ N * ω' b * ((D₀ : E) * z (b' b) k) = ((K : ℕ) : E) * (ω' b * z (b' b) k) by
      rw [hK]; push_cast; ring, TraceSpanReconstruction.trace_nat_cast_mul]
  choose z' hz' using hint
  have hProdBound : ∀ (a x : E) {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → (∀ τ : E →+* ℂ, ‖τ a‖ ≤ A') →
      (∀ τ : E →+* ℂ, ‖τ x‖ ≤ B') → |((Algebra.trace ℚ E (a * x) : ℚ) : ℝ)| ≤ N * (A' * B') := by
    intro a x A' B' hA hB ha hx
    refine (TraceSpanReconstruction.abs_trace_le_sum_norm_embeddings _).trans ?_
    calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (a * x)‖ ≤ ∑ embed14 : E →ₐ[ℚ] ℂ, A' * B' := Finset.sum_le_sum fun τ _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (ha (τ : E →+* ℂ)) (hx (τ : E →+* ℂ)) (norm_nonneg _) hA
      _ = finrank ℚ E * (A' * B') := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
      _ ≤ N * (A' * B') := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (mul_nonneg hA hB)
  have hRNonneg : 0 ≤ R := by linarith
  have hPolyLe : N * (N + 1) + N + 5 ≤ (N + 2) ^ 5 := by
    have hNOne : 1 ≤ N := by exact_mod_cast hN1
    calc N * (N + 1) + N + 5 ≤ (N + 2) ^ 2 := by nlinarith
      _ ≤ (N + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hScaledLe : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) ≤ (N + 2) ^ 6 * h := by
    have : (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 6 := by
      calc (N * (N + 1) + N + 5) * N ≤ (N + 2) ^ 5 * (N + 2) := Nat.mul_le_mul hPolyLe (by omega)
        _ = (N + 2) ^ 6 := by ring
    have h' : ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N ≤ (N + 2) ^ 6 := by exact_mod_cast this
    calc ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * N * h := by ring
      _ ≤ (N + 2) ^ 6 * h := mul_le_mul_of_nonneg_right h' (by linarith)
  have hLogPow : ∀ a : ℕ, Real.log (R ^ a) = a * (N * h) := fun a => by rw [Real.log_pow, hRDef, Real.log_exp]
  set m₁ : ℕ := ⌈R ^ (N * (N + 1) + N + 4)⌉₊ with hm₁
  have hMOnePos : 0 < m₁ := Nat.ceil_pos.2 (pow_pos (by linarith) _)
  have hMOneBound : (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 5) := by
    have hPowBound37 : 1 ≤ R ^ (N * (N + 1) + N + 4) := one_le_pow₀ hR1
    calc (m₁ : ℝ) ≤ R ^ (N * (N + 1) + N + 4) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ R ^ (N * (N + 1) + N + 4) * R := by nlinarith
      _ = R ^ (N * (N + 1) + N + 5) := by rw [← pow_succ]
  refine ⟨z', 1, m₁, one_pos, hMOnePos, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.cast_one, one_mul]
    calc Real.log m₁ ≤ Real.log (R ^ (N * (N + 1) + N + 5)) := Real.log_le_log (by exact_mod_cast hMOnePos) hMOneBound
      _ = ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := hLogPow _
      _ ≤ _ := hScaledLe
  · intro b k
    have hb : |((z' b k : ℤ) : ℝ)| ≤ R ^ (N * (N + 1) + N + 2) := by
      have e1 : ((z' b k : ℤ) : ℝ) = (K : ℝ) * ((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hz' b k)
        push_cast at this ⊢
        exact this
      rw [e1, abs_mul, Nat.abs_cast]
      have hTraceBound := hProdBound (ω' b) (z (b' b) k) (pow_nonneg hRNonneg N) hRNonneg (hOmegaSpec2 b).1 (hconj _ (hz _ k))
      calc (K : ℝ) * |((Algebra.trace ℚ E (ω' b * z (b' b) k) : ℚ) : ℝ)| ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R)) :=
            mul_le_mul hKLe hTraceBound (abs_nonneg _) (pow_nonneg hRNonneg _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 2) := by ring
    calc ht ((z' b k : ℤ) : ℚ) ≤ Real.log (R ^ (N * (N + 1) + N + 2)) := ht_int_cast_le_log3 _ (one_le_pow₀ hR1) hb
      _ = ((N * (N + 1) + N + 2 : ℕ) : ℝ) * (N * h) := hLogPow _
      _ ≤ ((N * (N + 1) + N + 5 : ℕ) : ℝ) * (N * h) := by
          apply mul_le_mul_of_nonneg_right _ (by nlinarith)
          exact_mod_cast (by omega : N * (N + 1) + N + 2 ≤ N * (N + 1) + N + 5)
      _ ≤ _ := hScaledLe
  · intro v
    obtain ⟨normalizedY, y', hWitness⟩ := he v
    have hD0Pos : 0 < D₀ := Finset.prod_pos fun x _ => Nat.pos_of_ne_zero (hDenNe6 x)
    have hK0 : (K : E) ≠ 0 := by rw [hK]; exact_mod_cast (pow_pos hD0Pos _).ne'
    refine ⟨normalizedY, fun b => y' b / K, fun i => ?_⟩
    rw [hLogDerivEq, congrFun hWitness i, Pi.add_apply]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hElimEq]
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← map_intCast φ, hz' b k, φ.map_mul, map_natCast]
    field_simp
  · intro t ϑ hreg b
    have hMapRegular := regular_map φ 𝒮 c t ϑ hreg
    obtain ⟨hWittDegree, hExpandEq⟩ := hW.2.2.2 E (φ ∘ t) (φ ϑ) hMapRegular (b' b)
    refine ⟨?_, ?_⟩
    · have e : (fun k => ((z' b k : ℤ) : ℚ)) = fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * z (b' b) k) :=
        funext (hz' b)
      rw [e]
      exact tangent_relations_scaled_trace 𝒮 ρ c t ϑ K (ω' b) (z (b' b)) hWittDegree
    intro w I v hInd hmax hWitness l
    set aQ : γ ⊕ Fin s → σ ⊕ Fin r → ℚ := fun k l => 𝒮.logDeriv4 c t ϑ (Pi.single k 1) l with hQEstimate
    let minorMatrix : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun j i => aQ (.inr j) (I i)
    have hDetNeZero : minorMatrix.det ≠ 0 := by rw [← minor_eq_det_log_deriv_single]; exact hInd
    let Lattice3 : Matrix (Fin s) (Fin s) E := Matrix.of fun j i => φ (aQ (.inr j) (I i))
    have hMapDetNeZero : Lattice3.det ≠ 0 := by
      have : Lattice3 = φ.mapMatrix minorMatrix := by ext; rfl
      rw [this, ← RingHom.map_det]
      exact (map_ne_zero φ).2 hDetNeZero
    have hLE : ∀ (u : γ → E) (v : Fin s → E) l, 𝒮.logDeriv4 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim u v) l =
        ∑ k, u k * φ (aQ (.inl k) l) + ∑ j, v j * φ (aQ (.inr j) l) := by
      intro u v l
      rw [log_deriv_sum_elim_eq_add_sums]
      simp only [log_deriv_single_map, hQEstimate]
    let rhsVector : Fin s → E := fun i => ∑ k, z (b' b) k * φ (aQ (.inl k) (I i))
    let solution : Fin s → E := Matrix.vecMul (-rhsVector) Lattice3⁻¹
    have hSolutionEq : Matrix.vecMul solution Lattice3 = -rhsVector := by
      simp only [solution, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hMapDetNeZero), Matrix.vecMul_one]
    have hEvalZero : ∀ i, 𝒮.logDeriv4 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) solution) (I i) = 0 := by
      intro i
      rw [hLE]
      have := congrFun hSolutionEq i
      simp only [Matrix.vecMul, dotProduct, Lattice3, Matrix.of_apply, Pi.neg_apply] at this
      rw [this]
      simp [rhsVector]
    have hMapMinor : ∀ I', 𝒮.logDerivMinor (φ ∘ c) (φ ∘ t) (φ ϑ) I' = φ (𝒮.logDerivMinor c t ϑ I') := fun I' =>
      minor_map φ 𝒮 c t ϑ I'
    have hMapMinorNeZero : 𝒮.logDerivMinor (φ ∘ c) (φ ∘ t) (φ ϑ) I ≠ 0 := by rw [hMapMinor]; exact (map_ne_zero φ).2 hInd
    have hExpand := hExpandEq I solution hMapMinorNeZero hEvalZero l
    set minorRatio : (Fin s → σ ⊕ Fin r) → ℚ := fun I' => 𝒮.logDerivMinor c t ϑ I' / 𝒮.logDerivMinor c t ϑ I with hRhoAux9
    have hMinorRatioEq : (fun I' => 𝒮.logDerivMinor (φ ∘ c) (φ ∘ t) (φ ϑ) I' / 𝒮.logDerivMinor (φ ∘ c) (φ ∘ t) (φ ϑ) I) =
        fun I' => φ (minorRatio I') := by
      funext I'
      rw [hRhoAux9, map_div₀, hMapMinor, hMapMinor]
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at hExpand
    simp only [hMinorRatioEq] at hExpand
    set mappedDirection := 𝒮.logDeriv4 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) solution) l with hBaseScaleDef
    let v' : Fin s → ℚ := fun j => K * Algebra.trace ℚ E (ω' b * solution j)
    have hdir : Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v' =
        fun k => (K : ℚ) * Algebra.trace ℚ E (ω' b * (Sum.elim (z (b' b)) solution) k) := by
      funext k
      cases k with
      | inl k => exact hz' b k
      | inr j => rfl
    have hDirectionEq : ∀ l', 𝒮.logDeriv4 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') l' =
        K * Algebra.trace ℚ E (ω' b * 𝒮.logDeriv4 (φ ∘ c) (φ ∘ t) (φ ϑ) (Sum.elim (z (b' b)) solution) l') := by
      intro l'
      rw [hdir, log_deriv_scaled_trace]
    have hv' : ∀ i, 𝒮.logDeriv4 c t ϑ (Sum.elim (fun k => ((z' b k : ℤ) : ℚ)) v') (I i) = 0 := by
      intro i
      rw [hDirectionEq, hEvalZero, mul_zero, map_zero, mul_zero]
    have hVEq : v = v' := by
      have hdiff : Matrix.vecMul (v - v') minorMatrix = 0 := by
        funext i
        have h1 := hWitness i
        have h2 := hv' i
        rw [log_deriv_sum_elim_eq_add_sums] at h1 h2
        simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply, minorMatrix,
          Matrix.of_apply, hQEstimate]
        linarith
      have := congrArg (fun x => Matrix.vecMul x minorMatrix⁻¹) hdiff
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hDetNeZero), Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact sub_eq_zero.1 this
    rw [hVEq, hDirectionEq]
    have hcard : (n : ℝ) * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) ≤ N := by
      have : n * (n + 1) ^ card (Fin s → σ ⊕ Fin r) ≤ N := by
        rw [show card (Fin s → σ ⊕ Fin r) = (card σ + r) ^ s by simp [Fintype.card_sum]]
        calc n * (n + 1) ^ ((card σ + r) ^ s) ≤ (n + 1) * (n + 1) ^ ((card σ + r) ^ s) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) ^ ((card σ + r) ^ s + 1) := by ring
          _ ≤ N := hN
      exact_mod_cast this
    cases w with
    | none =>
      simp only [placeNorm, Option.elim, Nat.cast_one, one_mul]
      have hρ : ∀ I', |(minorRatio I' : ℝ)| ≤ 1 := by
        intro I'
        have := hmax I'
        simp only [placeNorm, Option.elim] at this
        rw [hRhoAux9, Rat.cast_div, abs_div, div_le_one (abs_pos.2 (by exact_mod_cast hInd))]
        exact this
      have hBaseScaleNorm : ∀ τ : E →+* ℂ, ‖τ mappedDirection‖ ≤ R ^ 3 := by
        intro τ
        have heq := congrArg τ hExpand
        simp only [map_add, map_sum, map_mul, map_pow, map_zero] at heq
        have hb1 := TraceSpanReconstruction.norm_root_le_one_add_sum_norm3 (τ mappedDirection) _ heq
        have hb2 : ∑ k : Fin n, ‖τ (aeval (fun I' => φ (minorRatio I')) (q (b' b) I l k))‖ ≤ N * R := by
          calc ∑ k : Fin n, ‖τ (aeval (fun I' => φ (minorRatio I')) (q (b' b) I l k))‖
              ≤ ∑ _k : Fin n, ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := Finset.sum_le_sum fun k _ => by
                have := TraceSpanReconstruction.norm_embedding_aeval_le_of_abs_le_one (q (b' b) I l k) (hW.1 _ _ _ _) Y (hq _ _ _ _) τ hRNonneg
                  (fun x hx => hconj x hx τ) minorRatio hρ
                exact_mod_cast this
            _ = n * ((n + 1 : ℝ) ^ card (Fin s → σ ⊕ Fin r)) * R := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
            _ ≤ N * R := mul_le_mul_of_nonneg_right hcard hRNonneg
        have h3 : (N : ℝ) * R ≤ R * R := mul_le_mul_of_nonneg_right hNLeR hRNonneg
        have h4 : 1 + R * R ≤ R ^ 3 := by nlinarith
        linarith
      calc |(((K : ℚ) * Algebra.trace ℚ E (ω' b * mappedDirection) : ℚ) : ℝ)|
          = K * |((Algebra.trace ℚ E (ω' b * mappedDirection) : ℚ) : ℝ)| := by push_cast; rw [abs_mul, Nat.abs_cast]
        _ ≤ R ^ (N * (N + 1)) * (N * (R ^ N * R ^ 3)) :=
            mul_le_mul hKLe (hProdBound _ _ (pow_nonneg hRNonneg _) (pow_nonneg hRNonneg _) (hOmegaSpec2 b).1 hBaseScaleNorm) (abs_nonneg _)
              (pow_nonneg hRNonneg _)
        _ ≤ R ^ (N * (N + 1)) * (R * (R ^ N * R ^ 3)) := by gcongr
        _ = R ^ (N * (N + 1) + N + 4) := by ring
        _ ≤ m₁ := Nat.le_ceil _
    | some p =>
      have : Fact (p : ℕ).Prime := ⟨p.2⟩
      simp only [placeNorm, Option.elim, Nat.cast_one, one_mul]
      have hRatioPadicLe : ∀ I', padicNorm p (minorRatio I') ≤ 1 := by
        intro I'
        have h' := hmax I'
        simp only [placeNorm, Option.elim] at h'
        have h'' : padicNorm p (𝒮.logDerivMinor c t ϑ I') ≤ padicNorm p (𝒮.logDerivMinor c t ϑ I) := by exact_mod_cast h'
        rw [hRhoAux9, padicNorm.div, div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hInd).symm)]
        exact h''
      set β : ℕ := ∏ I', (minorRatio I').den with hBetaDef
      have hβ : padicNorm p ((β ^ n : ℕ) : ℚ) = 1 := by
        have := (padicNorm.int_eq_one_iff (p := p) ((β ^ n : ℕ) : ℤ)).2 (by
          intro hdvd
          have hPowBound37 : (p : ℕ) ∣ β ^ n := Int.natCast_dvd_natCast.1 hdvd
          have hPDvdProd := (Nat.Prime.prime p.2).dvd_of_dvd_pow hPowBound37
          obtain ⟨I', -, hI'⟩ := ((Nat.Prime.prime p.2).dvd_finsetProd_iff _).1 hPDvdProd
          have h2' := TraceSpanReconstruction.padic_norm_den_eq_one_of_le_one (hRatioPadicLe I')
          rw [padicNorm.int_eq_one_iff] at h2'
          exact h2' (Int.natCast_dvd_natCast.2 hI'))
        simpa using this
      set μ : E := ((β : ℕ) : E) ^ n * D₀ with hμ
      have hIntegralMul : ∀ k, IsIntegral ℤ (μ * aeval (fun I' => φ (minorRatio I')) (q (b' b) I l k)) := fun k =>
        TraceSpanReconstruction.is_integral_den_prod_pow_mul_aeval _ (hW.1 _ _ _ _) Y (hq _ _ _ _) D₀ hDenomIntegral minorRatio
      have hMuIntegral : IsIntegral ℤ μ := ((nat_cast_is_integral _).pow _).mul (nat_cast_is_integral _)
      have hMuScaleIntegral : IsIntegral ℤ (μ * mappedDirection) := by
        refine TraceSpanReconstruction.is_integral_of_monic_relation (μ * mappedDirection)
          (fun k => μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (minorRatio I')) (q (b' b) I l k)))
          (fun k => (hMuIntegral.pow _).mul (hIntegralMul k)) ?_
        have e : (μ * mappedDirection) ^ n + ∑ k : Fin n, μ ^ (n - 1 - k) * (μ * aeval (fun I' => φ (minorRatio I')) (q (b' b) I l k)) *
            (μ * mappedDirection) ^ (k : ℕ) = μ ^ n * (mappedDirection ^ n + ∑ k : Fin n, aeval (fun I' => φ (minorRatio I')) (q (b' b) I l k) *
              mappedDirection ^ (k : ℕ)) := by
          rw [mul_add, Finset.mul_sum, mul_pow]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := k.2
          rw [show μ ^ n = μ ^ (n - 1 - k) * μ * μ ^ (k : ℕ) by
            rw [← pow_succ, ← pow_add]; congr 1; omega]
          ring
        rw [e, hExpand, mul_zero]
      obtain ⟨m, hm⟩ := TraceSpanReconstruction.exists_int_eq_trace_of_integral ((hOmegaSpec2 b).2.mul hMuScaleIntegral)
      have hX : ((β ^ n : ℕ) : ℚ) * (K * Algebra.trace ℚ E (ω' b * mappedDirection)) = m := by
        rw [hm, show (D₀ : E) ^ N * ω' b * (μ * mappedDirection) = ((β ^ n * K : ℕ) : E) * (ω' b * mappedDirection) by
          rw [hμ, hK]; push_cast; ring, TraceSpanReconstruction.trace_nat_cast_mul]
        push_cast
        ring
      have hpn : padicNorm p (K * Algebra.trace ℚ E (ω' b * mappedDirection)) ≤ 1 := by
        have := padicNorm.of_int (p := p) m
        rw [← hX, padicNorm.mul, hβ, one_mul] at this
        exact this
      exact_mod_cast hpn

end ArithmeticCore.V.FourPointHypotheses
