/- Reading edition
Constructs scaling factors relating a complex number to its image under an automorphism
fixing a field generator and combines auxiliary hypotheses into a transformation result.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.PureShimura.A.AlgebraicityFromBoundedConjugates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.CoordPolynomial
open Matrix Complex MvPolynomial PureShimura2 PureShimura2.Datum2 HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H
open PureShimura2.heightSubmodule hiding flagWeightsSatisfy
open PureShimura2.heightSubmodule.P
open PureShimura2.LinearGroup (chartJetDet SL WronskianGaloisEquivariance WronskianNonvanishing sameValueAt_trans sameValueAt_symm congr_refl2 sameValueAt_mul2 sameValueAt_of_dvd)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled eval_mvPolynomial_mem ringEquiv_eval)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open scoped IntermediateField

theorem exists_level_three_galois_scales {D : Datum2} (C : D.ThetaFamilyData) (c : ThetaCoordinateChange D) {k R : ℕ} (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance) (w : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k) {z ζ : ℂ}
    (hq : PureShimuraBounds2.heightSubmodule.BoundedScaledWronskianPowers C c k R z) (seq2 : zFamily C ζ) (hK : PureShimuraBounds2.heightSubmodule.ValuedField R ≤ ℚ⟮ζ⟯) (σ : ℂ ≃+* ℂ) (x x' : Vec2 D.n ℝ) (e : σ ζ = ζ)
    (h : C.IsConjugateAtLevel σ 1 3 x x') : ∃ s r, Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨s, r, a⟩ := degree_scaleCols_le C c wz disjoint_center three_pos dvd_rfl w (galois_fix_level_three_root seq2.2 e) h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ : ∃ I, PureShimura2.LinearGroup.chartJetDet c (exceptionRateNNReal C ∘ I) x ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 c x hx).2
  obtain ⟨Q, hQ, hQCoeff, hQSpec⟩ := hq.2 I
  have mQ : map (σ : ℂ →+* ℂ) Q = Q := MvPolynomial.ext _ _ fun ν => by
    rw [coeff_map]; exact galois_fix_level_three_root (hK (IntermediateField.subset_adjoin _ _ (hQCoeff ν))) e
  have h1 := hQSpec x' hx'
  rw [show C.θ 3 x' = s • fun i => σ (C.θ 3 x i) from funext a.2.2.1, TranscendenceData.toFiltration_smul2 hQ, ← mQ, ← ringEquiv_eval, ← hQSpec x hx,
    show PureShimura2.LinearGroup.chartJetDet c (exceptionRateNNReal C ∘ I) x' = r * σ (PureShimura2.LinearGroup.chartJetDet c (exceptionRateNNReal C ∘ I) x) from a.2.2.2 I, map_mul, map_pow] at h1
  refine ⟨s, r, a, mul_right_cancel₀ (pow_ne_zero k ((map_ne_zero σ).2 hI)) ?_⟩
  linear_combination h1

theorem assemble_galois_scaling (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) (lv : PureShimura2.F.CanonicalHeights2) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance) (sl : SL) :
    PureShimuraBounds2.heightSubmodule.ExistsWronskianGaloisScalar := fun D C c k w R z ζ hq seq2 hK => by
  have H := exists_level_three_galois_scales C c wz disjoint_center w hq seq2 hK
  have z0 : z ≠ 0 := hq.1
  refine ⟨seq2, hq.1, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.GaloisCompatibleData σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, PureShimura2.LinearGroup.chartJetDet c (exceptionRateNNReal C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := exists_level_wronskian_automorphic c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := exists_level_wronskian_automorphic c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.IsAutomorphicForm (M₁ * M₂ * M) k (exceptionRateNNReal C i) := fun i => homogeneousCoeffs_of_level_dvd lv d₃ (automorphic_of_tuple_coord w i)
  replace f₁ := fun i => homogeneousCoeffs_of_level_dvd lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => homogeneousCoeffs_of_level_dvd lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.IsConjugateAtLevel σ u M x x' → ∀ w (ι : Type) (F F' : ι → Vec2 D.n ℝ → ℂ),
      (∀ i, D.IsAutomorphicForm (M₁ * M₂ * M) w (F i) ∧ D.IsAutomorphicForm (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.IsConjugateAtLevel σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (PureShimura2.LinearGroup.chartJetDet c (F ∘ I) x) * PureShimura2.LinearGroup.chartJetDet c (F' ∘ J) x' = σ (PureShimura2.LinearGroup.chartJetDet c (F ∘ J) x) * PureShimura2.LinearGroup.chartJetDet c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    disjoint_center D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', sameValueAt_trans g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (det_ne_zero_of_equivariant cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (modularAction D α x) (modularAction D β x') s r → ∀ i, exists_lattice_matrix_factorization β k (exceptionRateNNReal C i) x' =
      s * σ (D.idx5 (ratMatrixToComplex α) x) ^ k / D.idx5 (ratMatrixToComplex β) x' ^ k * σ (exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [PureShimura2.heightSubmodule.exists_lattice_matrix_factorization, PureShimura2.heightSubmodule.exists_lattice_matrix_factorization, show exceptionRateNNReal C i (modularAction D β x') = s * σ (exceptionRateNNReal C i (modularAction D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have hExistsScalePair : ∀ x x', C.IsConjugateAtLevel σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, exists_lattice_matrix_factorization β k (exceptionRateNNReal C i) x' = s * σ (exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, exceptionRateNNReal C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, exceptionRateNNReal C i (modularAction D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (action_mem_domain a hx))
    obtain ⟨I, hI⟩ := wz _ (action_mem_domain a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => exceptionRateNNReal C p.1 x * exists_lattice_matrix_factorization α k (exceptionRateNNReal C p.2) x)
      (fun p x => exceptionRateNNReal C p.1 x * exists_lattice_matrix_factorization β k (exceptionRateNNReal C p.2) x) (fun p => ⟨homogeneous_mul (f₀ _) (f₁ _), homogeneous_mul (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (det_ne_zero_of_equivariant cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show exceptionRateNNReal C p.1 y' = s * σ (exceptionRateNNReal C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have hGammaAction : ∀ γ, (∀ i, D.IsHolomorphicAtIdentity (exists_lattice_matrix_factorization γ k (exceptionRateNNReal C i))) → D.EquivariantBasisChanges D γ → ∀ y ∈ D.X,
        PureShimura2.LinearGroup.chartJetDet c ((fun (p : _ × _) x => exceptionRateNNReal C p.1 x * exists_lattice_matrix_factorization γ k (exceptionRateNNReal C p.2) x) ∘ fun l => (I' l, j)) y =
          exists_lattice_matrix_factorization γ k (exceptionRateNNReal C j) y ^ (c.N + 1) * PureShimura2.LinearGroup.chartJetDet c (automorphyFactor4 C 3 ∘ I') y ∧
        PureShimura2.LinearGroup.chartJetDet c ((fun (p : _ × _) x => exceptionRateNNReal C p.1 x * exists_lattice_matrix_factorization γ k (exceptionRateNNReal C p.2) x) ∘ fun l => (i, I l)) y = automorphyFactor4 C 3 i y ^ (c.N + 1) *
          (PureShimura2.LinearGroup.chartJetDet c (automorphyFactor4 C 3 ∘ I) (modularAction D γ y) / D.idx5 (ratMatrixToComplex γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(wronskian_congr_on_domain c (fun _ _ _ => mul_comm _ _) h).trans (wronskian_mul c hc ce cn (F := exceptionRateNNReal C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (wronskian_mul c hc ce cn (F := fun l => exists_lattice_matrix_factorization γ k (exceptionRateNNReal C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (wronskian_slash_eq c hc ce cn (F := exceptionRateNNReal C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := hGammaAction α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨hBetaAtPoint, hBetaPointSpec⟩ := hGammaAction β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, hBetaAtPoint, hBetaPointSpec, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (eq_of_scaling_relations q.1 q₁.1 (n x hx) (det_ne_zero_of_equivariant cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (det_ne_zero_of_equivariant cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.idx5 (ratMatrixToComplex α) x) ^ k / D.idx5 (ratMatrixToComplex β) x' ^ k = t at E ⊢
    change σ (PureShimura2.LinearGroup.chartJetDet c (automorphyFactor4 C 3 ∘ I) (modularAction D α x) * PureShimura2.LinearGroup.chartJetDet c (automorphyFactor4 C 3 ∘ I') x * (automorphyFactor4 C 3 i x * exists_lattice_matrix_factorization α k (exceptionRateNNReal C j) x) ^ (c.N + 1)) * _ =
      σ (PureShimura2.LinearGroup.chartJetDet c (automorphyFactor4 C 3 ∘ I) (modularAction D α x) * PureShimura2.LinearGroup.chartJetDet c (automorphyFactor4 C 3 ∘ I') x * (automorphyFactor4 C 3 i x * exists_lattice_matrix_factorization α k (exceptionRateNNReal C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := hExistsScalePair x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := eq_mul_conj_of_cross_ratio (J x x' m k _ (Sum.elim (exceptionRateNNReal C) fun i => exists_lattice_matrix_factorization α k (exceptionRateNNReal C i)) (Sum.elim (exceptionRateNNReal C) fun i => exists_lattice_matrix_factorization β k (exceptionRateNNReal C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := hExistsScalePair y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [PureShimura2.heightSubmodule.wronskianProductTerm, PureShimura2.heightSubmodule.wronskianProductTerm, show PureShimura2.LinearGroup.chartJetDet c (exceptionRateNNReal C ∘ a.1) x' = r * σ (PureShimura2.LinearGroup.chartJetDet c (exceptionRateNNReal C ∘ a.1) x) from q.2.2.2 _, show PureShimura2.LinearGroup.chartJetDet c (Function.update (exceptionRateNNReal C ∘ a.1) a.2.1
    (exists_lattice_matrix_factorization β (k + 1) (exceptionRateNNReal C a.2.2))) x' = r * σ (PureShimura2.LinearGroup.chartJetDet c (Function.update (exceptionRateNNReal C ∘ a.1) a.2.1 (exists_lattice_matrix_factorization α (k + 1) (exceptionRateNNReal C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

end PureShimuraBounds2.heightSubmodule.CoordPolynomial
