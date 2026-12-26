/- Reading edition
Combines entrywise size bounds for adjoint maps, exponentials, the Killing matrix and its
inverse, and bracket frames to bound all matrices appearing in a local chart construction.
-/

import P.SpecialPoints.P.PeriodFrameTransport

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
open PureShimura2 PureShimura2.L Matrix Complex
open PureShimura2.FunctionalTranscendence (base_scale_input)
variable {D : Datum2} {N m e e' : ℕ} {s : HasLocalProductExpansion N} {ι κ : Type}

theorem IsSpecialPoint.modularAction [Fintype κ] {A : (Fin N → ℂ) → Matrix ι κ ℂ} {x : (Fin N → ℂ) → κ → ℂ} (a : IsSpecialPoint s m e A) (b : ∀ i, approxClosure s m e' (x · i))
    (l : m ≤ 3) (c : Fintype.card κ ≤ s.b) (i : ι) : approxClosure s m (e + e' + 2) fun v => (A v *ᵥ x v) i :=
  .sum2 _ l (c.trans (approxClosure.base_le_base_pow_two_pow _)) fun k => (a i k).mul (b k)
theorem IsSpecialPoint.const_matrix {M : Matrix ι κ ℂ} (l : m ≤ 3) (h : ∀ i j, ‖M i j‖ ≤ s.b) : IsSpecialPoint s m 0 fun _ => M :=
  .const l fun i j => by rw [pow_zero, pow_one]; exact h i j
section
variable (hn : Fintype.card (Fin D.n) ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (l : m ≤ 3) {x : (Fin N → ℂ) → Vec2 D.n ℂ}
include hn hc l
theorem matrix_bound_ad2 (a : ∀ i, approxClosure s m e (x · i)) : IsSpecialPoint s m (e + 2) fun v => ad D.L ℂ (x v) := fun j k =>
  (approxClosure.sum2 Finset.univ l (hn.trans (approxClosure.base_le_base_pow_two_pow _)) fun i => (a i).mul (IsSpecialPoint.const_matrix (M := (D.L.c i).map Int.cast) l (hc i) j k)).congr
    fun v _ => Matrix.sum_apply _ _ _ _
theorem matrix_bound_e2_and_neg (a : ∀ i, approxClosure s m e (x · i)) : IsSpecialPoint s m (3 * e + 14) (fun v => D.e2 (x v)) ∧ IsSpecialPoint s m (3 * e + 14) fun v => D.e2 (-x v) := by
  have h : ∀ x : (Fin N → ℂ) → Vec2 D.n ℂ, (∀ i, approxClosure s m (e + 1) (x · i)) → IsSpecialPoint s m (3 * e + 14) fun v => D.e2 (x v) := fun x a =>
    ((((IsSpecialPoint.one2 l).add (matrix_bound_ad2 hn hc l a)).add (((matrix_bound_ad2 hn hc l a).mul (matrix_bound_ad2 hn hc l a) l hn).scaleChain (c := 2⁻¹) (by norm_num))).mono le_rfl
      (by omega)).congr fun v _ => by rw [Datum2.e2, sq]
  exact ⟨h _ fun i => (a i).mono le_rfl e.le_succ, h _ fun i => ((a i).scaleChain (c := -1) (by norm_num)).congr fun v _ => (neg_one_mul _).symm⟩
theorem killing_and_inverse_bounded : IsSpecialPoint s m 3 (fun _ => killingMatrix2 D.L ℂ) ∧ IsSpecialPoint s m (s.b + 6) fun _ => (killingMatrix2 D.L ℂ)⁻¹ := by
  have a : IsSpecialPoint s m 3 fun _ => killingMatrix2 D.L ℂ := fun i j => (approxClosure.sum2 Finset.univ l (hn.trans (approxClosure.base_le_base_pow_two_pow _)) fun r =>
    (IsSpecialPoint.const_matrix (M := (D.L.c i).map Int.cast) l (hc i)).mul (IsSpecialPoint.const_matrix (M := (D.L.c j).map Int.cast) l (hc j)) l hn r r).congr
      fun v _ => by simp [killingMatrix2, trace, Matrix.mul_apply]
  refine ⟨a, (((a.adjoin_eq_ev l hn).scaleChain (c := (killingMatrix2 D.L ℂ).det⁻¹) ?_).mono le_rfl (by omega)).congr fun _ _ => by rw [Matrix.inv_def, Ring.inverse_eq_inv']⟩
  have d : (killingMatrix2 D.L ℂ).det = ((killingMatrix2 D.L ℤ).det : ℂ) := (Int.cast_det _).symm
  have n := killing_det_ne_zero (R := ℂ) D.mem
  rw [d] at n ⊢
  rw [norm_inv, norm_intCast]
  exact (inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n))).trans one_le_two
theorem frames_bounded {σ τ : (Fin N → ℂ) → ComplexColumnMatrix D (Fin N)} (a : IsSpecialPoint s m e σ) (b : IsSpecialPoint s m e τ) :
    IsSpecialPoint s m (2 * e + 4) (fun v => R (σ v) (τ v)) ∧ IsSpecialPoint s m (2 * e + 4) fun v => R' (σ v) (τ v) := by
  have u : IsSpecialPoint s m (2 * e + 4) fun v => segmentProfile (σ v) (τ v) := fun i p =>
    ((matrix_bound_ad2 hn hc l (x := fun v => (τ v)ᵀ p.1) fun i => b i p.1).modularAction (x := fun v => (σ v)ᵀ p.2) (fun i => a i p.2) l hn i).mono le_rfl
      (by omega)
  exact ⟨((a.from_cols3 b).mono le_rfl (by omega)).from_cols3 u, (((b.scaleChain (by norm_num)).from_cols3 (a.scaleChain (by norm_num))).mono le_rfl (by omega)).from_cols3
    fun i p => u i p.swap⟩
end

theorem chart_matrices_bounded (K : scaleFactor5.LocalAlgebraicChart D) {s : HasLocalProductExpansion K.N} {t : Fin K.N → (Fin K.N → ℂ) → ℂ} {ε Ψ : SquareMatrix D.n ℂ} (hScaleBound21 : 16 ≤ s.b) (n : D.n ≤ s.b)
    (n' : K.N ≤ s.b) (hc : ∀ i j k, ‖(D.L.c i j k : ℂ)‖ ≤ s.b) (hA : ∀ i p, ‖K.A p i‖ ≤ s.b ∧ ‖K.B i p‖ ≤ s.b)
    (he : ∀ i j, ‖ε i j‖ ≤ s.b ∧ ‖Ψ i j‖ ≤ s.b) (co : ∀ p, approxClosure s 3 0 (· p)) (ht : ∀ b, approxClosure s 3 2 (t b))
    (hd : approxClosure s 3 (4 * s.b) fun v => (base_scale_input t v).det⁻¹) : IsSpecialPoint s 2 3 (base_scale_input t) ∧ IsSpecialPoint s 0 (300 * s.b) (zetaD K t ε) ∧ IsSpecialPoint s 0 (300 * s.b) (secondDerivData K t ε Ψ) ∧
      (∀ r, IsSpecialPoint s 0 (300 * s.b) fun v => SampleDomain K t ε Ψ v r) ∧ IsSpecialPoint s 0 (300 * s.b) fun v => (zetaD K t ε v)ᵀ * killingMatrix2 D.L ℂ * zetaD K t ε v := by
  have hn : Fintype.card (Fin D.n) ≤ s.b := (Fintype.card_fin _).trans_le n
  have hN : Fintype.card (Fin K.N) ≤ s.b := (Fintype.card_fin _).trans_le n'
  have l : 1 ≤ 3 := by omega
  have hThreeNonneg : 0 ≤ 3 := by omega
  obtain ⟨k, k'⟩ := killing_and_inverse_bounded hn hc l
  have p : IsSpecialPoint s 1 (2 * s.b) fun _ => killingLift K := (k'.mul (IsSpecialPoint.const_matrix (M := K.Aᵀ) l fun i j => (hA i j).1) l hn).mono le_rfl (by omega)
  have B := IsSpecialPoint.const_matrix (M := K.B) l fun i j => (hA i j).2
  have E := IsSpecialPoint.const_matrix (M := ε) l fun i j => (he i j).1
  have j : IsSpecialPoint s 2 3 (base_scale_input t) := fun b q => (ht b).shiftDerivation q
  have hJMono := j.mono one_le_two le_rfl
  have j' : IsSpecialPoint s 1 (6 * s.b) fun v => (base_scale_input t v)⁻¹ := fun a b => (((hd.mono l le_rfl).mul (hJMono.adjoin_eq_ev l hN a b)).mono le_rfl
    (by omega)).congr fun v _ => by simp only [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  have c : ∀ q, approxClosure s 1 (7 * s.b) fun v => ((2 : ℂ) • jacobianDerivativeContraction K t v) q := fun q => (((approxClosure.sum2 Finset.univ l (hN.trans (approxClosure.base_le_base_pow_two_pow _))
    fun i => j.shiftDerivation j' l n' i i q).scaleChain (c := 2) (by norm_num)).mono le_rfl (by omega)).congr
      fun v _ => by rw [Pi.smul_apply, smul_eq_mul, jacobianDerivativeContraction, Finset.sum_apply]
  obtain ⟨h1, h2⟩ := matrix_bound_e2_and_neg hn hc l (x := correctionVector K t) (p.modularAction c l hN)
  obtain ⟨h3, h4⟩ := matrix_bound_e2_and_neg hn hc l (x := fun v => K.B *ᵥ v) (B.modularAction (fun q => (co q).mono l le_rfl) l hN)
  have g : IsSpecialPoint s 1 (37 * s.b) (correctedActionMatrix K t) := (h3.mul h1 l hn).mono le_rfl (by omega)
  have g' : IsSpecialPoint s 1 (37 * s.b) (inverseTransport K t) := (h2.mul h4 l hn).mono le_rfl (by omega)
  obtain ⟨r, r'⟩ := frames_bounded hn hc l (e := 44 * s.b) ((g.mul (p.mul hJMono.translateWitt l hN) l hn).mono le_rfl (by omega))
    ((g.mul (B.mul j' l hN) l hn).mono le_rfl (by omega))
  have G : IsSpecialPoint s 1 (2 * (44 * s.b) + 4) (zetaD K t ε) := r.from_cols3 (E.mono le_rfl (by omega))
  have G' : IsSpecialPoint s 0 (164 * s.b) (secondDerivData K t ε Ψ) := fun i => i.rec (((r'.translateWitt.mul k l hn).mul ((g.mul (IsSpecialPoint.const_matrix (M := Ψ) l
    fun i j => (he i j).2) l hn).mul g' l hn) l hn).mono zero_le_one (by omega)) (E.mono zero_le_one (by omega))
  exact ⟨j, G.mono zero_le_one (by omega), G'.mono le_rfl (by omega), fun q => (G'.mul (G.shiftDerivation (j'.mono zero_le_one le_rfl) hThreeNonneg n' q)
    hThreeNonneg hn).mono le_rfl (by omega), ((G.translateWitt.mul k l hn).mul G l hn).mono zero_le_one (by omega)⟩

end PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
