/- Reading edition
Proves that a complex number is algebraic when all its automorphic conjugates fixing
algebraic numbers stay bounded. It then derives Galois-twisted multiplicative relations
for theta values under conjugation of level structures.
-/

import P.PureShimura.W.WronskianSlashAndTwistedAutomorphy
import P.PureShimura.I.InverseGaloisMatchingProperties
import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.P
open Matrix Complex MvPolynomial HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H
open PureShimura2.LinearGroup (chartJetDet SL WronskianGaloisEquivariance WronskianNonvanishing sameValueAt_trans sameValueAt_symm congr_refl2 sameValueAt_mul2 sameValueAt_of_dvd)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled eval_mvPolynomial_mem ringEquiv_eval)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open Siegel2.F (AlgNumbers embed2)
open scoped IntermediateField

theorem mem_algebraicNumbers_iff3 {x : ℂ} : x ∈ AlgNumbers ↔ flagWeightsSatisfy x := mem_algebraicClosure_iff
theorem algebraicNumbers_countable4 : Countable AlgNumbers := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicNumbers_iff3.1).to_subtype
theorem isAlgebraic_of_isAlgebraic_algebraicClosure {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem isAlgebraic_coe {x : ℂ} (h : IsAlgebraic AlgNumbers x) : flagWeightsSatisfy x := isAlgebraic_of_isAlgebraic_algebraicClosure h
theorem galois_fix_level_three_root {ζ a : ℂ} (h : a ∈ ℚ⟮ζ⟯) {σ : ℂ ≃+* ℂ} (e : σ ζ = ζ) : σ a = a :=
  (IntermediateField.adjoin_simple_le_iff (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q =>
    map_ratCast σ q)).2 e h
theorem exists_scalar_mul_integral_poly {S : Set ℂ} (f : S.Finite) (h : ∀ a ∈ S, flagWeightsSatisfy a) : ∃ ζ, IsIntegral ℤ ζ ∧ ∀ a ∈ S, a ∈ ℚ⟮ζ⟯ := by
  haveI := f.to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ S)
  obtain ⟨N, hNPos, hN⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))).exists_integral_multiple
  refine ⟨N • (t : ℂ), hN, fun a m => (?_ : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin _ _ m)⟩
  refine (IntermediateField.lift_top ℚ _).ge.trans ?_
  rw [← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
  have := div_mem (IntermediateField.mem_adjoin_simple_self ℚ (N • (t : ℂ))) (intCast_mem _ N)
  rwa [show N • (t : ℂ) / N = t from by rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hNPos)]] at this
theorem algebraic_of_bounded_conjugates (a2 : Siegel2.F.GaloisTransitivity) {z : ℂ} {B : ℝ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, flagWeightsSatisfy a → σ a = a) → ‖σ z‖ ≤ B) : flagWeightsSatisfy z := by
  by_contra t
  obtain ⟨n, hn⟩ := exists_nat_gt (B + ‖z‖)
  obtain ⟨σ, a, b⟩ := (a2 AlgNumbers algebraicNumbers_countable4).1 1 ![z] ![n - z] (algebraicIndependent_iff_transcendental.2 fun q => t (isAlgebraic_coe q))
    (algebraicIndependent_iff_transcendental.2 fun q => t (by simpa using (isAlgebraic_nat n).sub (isAlgebraic_coe q)))
  have := h σ fun x m => a x (mem_algebraicNumbers_iff3.2 m)
  have e := norm_sub_norm_le (n : ℂ) z
  rw [show σ z = n - z from b 0] at this
  rw [Complex.norm_natCast] at e
  linarith

theorem scaleParameter (a2 : Siegel2.F.GaloisTransitivity) {P : Type} (T : Subalgebra ℂ (P → ℂ)) (nz : ∀ f ∈ T, ∀ g ∈ T, f * g = 0 → f = 0 ∨ g = 0)
    (ρ : (ℂ ≃+* ℂ) → P → P → Prop) (exists_preimage_translate : ∀ σ, (∀ a, flagWeightsSatisfy a → σ a = a) → ∀ x', ∃ x, ρ σ x x') {R R' : P → ℂ} {𝓔 : Set (P → ℂ)}
    (hE : ∀ f ∈ 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x)) (m : R ∈ Algebra.adjoin ℂ 𝓔) (m' : R' ∈ Algebra.adjoin ℂ 𝓔)
    (e : R * R' ∈ Submonoid.closure 𝓔) (ne : R * R' ≠ 0) : ∃ z : ℂ, z ≠ 0 ∧ ∃ S : Set ℂ, S.Finite ∧ (∀ a ∈ S, flagWeightsSatisfy a) ∧
      ∀ σ, (∀ a ∈ S, σ a = a) → ∀ x x', ρ σ x x' → z * R x' = σ (z * R x) := by
  classical
  have cl : ∀ f ∈ Submonoid.closure 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x) := fun f h =>
    Submonoid.closure_induction hE ⟨one_mem _, fun σ _ _ _ => (map_one σ).symm⟩ (fun f g _ _ a b => ⟨mul_mem a.1 b.1,
      fun σ x x' r => by rw [Pi.mul_apply, Pi.mul_apply, a.2 σ x x' r, b.2 σ x x' r, map_mul]⟩) h
  obtain ⟨t, t1, t2⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m)
  obtain ⟨t', hFinite, hSpan⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m')
  obtain ⟨κ, i, hi, sp, li⟩ := exists_linearIndependent' ℂ (Subtype.val : ↥(t ∪ t') → P → ℂ)
  haveI := Fintype.ofInjective i hi
  have ce : ∀ j, (Subtype.val ∘ i) j ∈ Submonoid.closure 𝓔 := fun j => (Finset.mem_union.1 (i j).2).elim (@t1 _) (@hFinite _)
  generalize Subtype.val ∘ i = b at sp li ce
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_left _ h⟩, rfl⟩) t2))
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_right _ h⟩, rfl⟩) hSpan))
  let L := Fintype.linearCombination ℂ b
  have hLExpand : ∀ a x, L a x = ∑ j, a j * b j x := fun a x => Finset.sum_apply _ _ _
  have hLEquivariant : ∀ σ x x', ρ σ x x' → ∀ a, L (σ ∘ a) x' = σ (L a x) := fun σ x x' h a => by
    simp only [hLExpand, map_sum, map_mul, (cl _ (ce _)).2 σ x x' h, Function.comp]
  have LT : ∀ a, L a ∈ T := fun a => sum_mem fun j _ => T.smul_mem (cl _ (ce j)).1 _
  have hLNe : ∀ a ∈ Metric.sphere (0 : κ → ℂ) 1, L a ≠ 0 := fun a h z => by
    rw [show a = 0 from funext (Fintype.linearIndependent_iff.1 li a z)] at h
    simp at h
  change L r * L s ∈ _ at e
  change L r * L s ≠ 0 at ne
  generalize hE : L r * L s = E at e ne
  obtain ⟨n, hn⟩ := ((isCompact_sphere (0 : κ → ℂ) 1).prod (isCompact_sphere (0 : κ → ℂ) 1)).elim_directed_cover
    (fun n : ℕ => ⋃ x, {p | ‖E x‖ < n * ‖L p.1 x * L p.2 x‖}) (fun n => isOpen_iUnion fun x => isOpen_lt continuous_const (by
      simp only [hLExpand]; fun_prop)) (fun p h => by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 fun z => (nz _ (LT p.1) _ (LT p.2) z).elim (hLNe _ h.1) (hLNe _ h.2)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖E x‖ / ‖L p.1 x * L p.2 x‖)
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨x, (div_lt_iff₀ (norm_pos_iff.2 hx)).1 hn⟩⟩)
    (directed_of_isDirected_le fun n n' h => Set.iUnion_mono fun x p q =>
      lt_of_lt_of_le q (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (norm_nonneg _)))
  have hNormMul : ∀ a a', L a * L a' = E → ‖a‖ * ‖a'‖ ≤ n := fun a a' h => by
    have a0 : ‖a‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, zero_mul])
    have a1 : ‖a'‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, mul_zero])
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (@hn ((‖a‖ : ℂ)⁻¹ • a, (‖a'‖ : ℂ)⁻¹ • a') ⟨by simp [norm_smul, a0], by simp [norm_smul, a1]⟩)
    replace hx : ‖E x‖ < n * ‖L ((‖a‖ : ℂ)⁻¹ • a) x * L ((‖a'‖ : ℂ)⁻¹ • a') x‖ := hx
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_mul_smul_comm, show L a x * L a' x = E x from congrFun h x,
      norm_smul, ← mul_inv, norm_inv, norm_mul, norm_real, norm_real, norm_norm, norm_norm, ← mul_assoc] at hx
    have := lt_of_mul_lt_mul_right ((one_mul _).trans_lt hx) (norm_nonneg _)
    exact ((lt_mul_inv_iff₀ (by positivity)).1 this).le.trans' (one_mul _).ge
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (show s ≠ 0 from fun z => ne (by rw [← hE, z, map_zero, mul_zero]))
  refine ⟨s j, hj, _, Set.finite_range (s j • r), Set.forall_mem_range.2 fun l => algebraic_of_bounded_conjugates a2 (B := n) fun σ h => ?_,
    fun σ h x x' q => ?_⟩
  · refine le_trans ?_ (hNormMul (σ ∘ r) (σ ∘ s) (funext fun x' => ?_))
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, mul_comm]
      exact mul_le_mul (norm_le_pi_norm (σ ∘ r) l) (norm_le_pi_norm (σ ∘ s) j) (norm_nonneg _) (norm_nonneg _)
    · obtain ⟨x, q⟩ := exists_preimage_translate σ h x'
      rw [Pi.mul_apply, hLEquivariant σ x x' q, hLEquivariant σ x x' q, ← map_mul, (cl _ e).2 σ x x' q, ← hE]; rfl
  · have := hLEquivariant σ x x' q (s j • r)
    rwa [show σ ∘ (s j • r) = s j • r from funext fun l => h _ ⟨l, rfl⟩, map_smul] at this

theorem eq_mul_conj_of_cross_ratio {ι : Type} {σ : ℂ ≃+* ℂ} {a b : ι → ℂ} (h : ∀ I J, σ (a I) * b J = σ (a J) * b I) {I : ι} (z : a I ≠ 0) {r : ℂ}
    (e : b I = r * σ (a I)) (J : ι) : b J = r * σ (a J) :=
  mul_left_cancel₀ ((map_ne_zero σ).2 z) (by rw [h, e]; ring)

variable {D : Datum2} (C : D.ThetaFamilyData) (c : ThetaCoordinateChange D) {k M : ℕ}
def automorphyFactor4 (M : ℕ) (i : Fin (C.r M)) (x : Vec2 D.n ℝ) : ℂ := C.θ M x i
def Sc (M : ℕ) (σ : ℂ ≃+* ℂ) (x x' : Vec2 D.n ℝ) (s r : ℂ) : Prop := s ≠ 0 ∧ r ≠ 0 ∧ (∀ i, automorphyFactor4 C M i x' = s * σ (automorphyFactor4 C M i x)) ∧
  ∀ I, chartJetDet c (automorphyFactor4 C M ∘ I) x' = r * σ (chartJetDet c (automorphyFactor4 C M ∘ I) x)
theorem eq_zero_or_eq_zero_of_mul_eq_zero_on_X (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) : ∀ f ∈ relMatrix D, ∀ f' ∈ relMatrix D, (∀ x ∈ D.X, f x * f' x = 0) → (∀ x ∈ D.X, f x = 0) ∨ ∀ x ∈ D.X, f' x = 0 := by
  have ir := (overflow_le_bucket_capacity D ⊤ _ EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.left_combined_of_linear_input).2.2.2.2.2.2.2.1
  rw [show D.subspaceSlice ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.mem_realSpan_top.ge trivial)] at ir
  exact fun f a f' b => ir f f' a.1 b.1
theorem eq_of_comp_equiv_symm_eq (p : 0 < M) (d : 3 ∣ M) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M) : ∀ x' ∈ D.X, ∃ x, C.IsConjugateAtLevel σ 1 M x x' := fun x' h => by
  obtain ⟨x, u', a, b⟩ := (C.ex M σ.symm p d (σ.symm_apply_eq.2 e.symm)).1 x' h
  obtain ⟨u, a', b'⟩ := C.inv _ _ _ _ a
  have := sameValueAt_mul2 (congr_refl2 (A := u M)) b
  rw [mul_one] at this
  exact ⟨x, u, a', sameValueAt_trans (sameValueAt_symm this) (b' M p)⟩
theorem degree_scaleCols_le (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance) (p : 0 < M) (d : 3 ∣ M) (w : HasLocalProductExpansion.LaurentPoly D M (C.θ M) k) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M)
    {x x' : Vec2 D.n ℝ} (h : C.IsConjugateAtLevel σ 1 M x x') : ∃ s r, Sc C c M σ x x' s r := by
  obtain ⟨u, m, g⟩ := h
  obtain ⟨hx, hx', s, s0, hs⟩ := (C.ex M σ p d e).2 x x' u m g
  have J := disjoint_center D C c σ x x' u M k _ (automorphyFactor4 C M) (automorphyFactor4 C M) p d m (fun i => ⟨automorphic_of_tuple_coord w i, automorphic_of_tuple_coord w i⟩) fun y y' ⟨v, a, b⟩ =>
    ((C.ex M σ p d e).2 y y' v a (sameValueAt_trans b g)).2.2
  obtain ⟨I, hI⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x hx).2
  obtain ⟨I', hI'⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x' hx').2
  have := eq_mul_conj_of_cross_ratio J hI (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
  exact ⟨s, _, s0, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), congrFun hs, this⟩

theorem exists_integral_generator_scaling (a2 : Siegel2.F.GaloisTransitivity) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance) (p : 0 < M) (d : 3 ∣ M) (w : HasLocalProductExpansion.LaurentPoly D M (C.θ M) k) :
    ∃ ζ z : ℂ, IsIntegral ℤ ζ ∧ C.ζ M ∈ ℚ⟮ζ⟯ ∧ z ≠ 0 ∧ ∀ σ x x', σ ζ = ζ → C.IsConjugateAtLevel σ 1 M x x' →
      ∃ s r, Sc C c M σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨B, al⟩ := C.base M p d
  have S := @degree_scaleCols_le D C c k M wz disjoint_center p d w
  have hF := fun I => automorphic_wronskian c wo (F := automorphyFactor4 C M ∘ I) fun _ => automorphic_of_tuple_coord w _
  choose R r1 r2 using fun I => (w.2 _ _).1 (automorphic_pow (hF I) k)
  replace r2 : ∀ I, ∀ x ∈ D.X, eval (C.θ M x) (R I) = chartJetDet c (automorphyFactor4 C M ∘ I) x ^ k := fun I x h => (r2 I x h).symm
  replace hF : ∀ I, chartJetDet c (automorphyFactor4 C M ∘ I) ∈ relMatrix D := fun I => (hF I).1
  replace wz : ∀ x ∈ D.X, ∃ I, chartJetDet c (automorphyFactor4 C M ∘ I) x ≠ 0 := fun x h => (wz D M _ _ _ p d B c x h).2
  have hMemD : ∀ i, automorphyFactor4 C M i ∈ relMatrix D := B.holomorphic
  generalize (c.N + 1) * k + 1 = j at r1 ⊢
  obtain ⟨i₀, h0⟩ : ∃ i, automorphyFactor4 C M i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ base_point_mem_domain)
  obtain ⟨T, hT, h1⟩ := B.model.ratIndicator _ base_point_mem_domain
  obtain ⟨I₀, h2⟩ := wz _ base_point_mem_domain
  obtain ⟨m, hm⟩ : X i₀ * ∏ i ∈ T, X i ∈ (Ideal.span ({P : MvPolynomial _ ℂ | ∃ e, P.IsHomogeneous e ∧
      ∀ x ∈ D.X, eval (C.θ M x) P = 0} ∪ Set.range R)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span]
    intro v hV
    by_contra q
    simp only [map_mul, map_prod, aeval_X] at q
    obtain ⟨x, hx, s, s0, rfl⟩ := B.model.image v (fun z => q (by rw [z]; simp)) ⟨T, hT, right_ne_zero_of_mul q⟩
      fun e P a b => hV P (.inl ⟨e, a, b⟩)
    obtain ⟨I, hI⟩ := wz x hx
    have : eval (s • C.θ M x) (R I) = 0 := hV _ (.inr ⟨I, rfl⟩)
    rw [TranscendenceData.toFiltration_smul2 (r1 I), r2 I x hx] at this
    exact mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ hI) this
  let P := {x // x ∈ D.X ∧ automorphyFactor4 C M i₀ x ≠ 0 ∧ chartJetDet c (automorphyFactor4 C M ∘ I₀) x ≠ 0}
  let u : Fin (C.r M) → P → ℂ := fun i x => automorphyFactor4 C M i x / automorphyFactor4 C M i₀ x
  let ρ : _ → P → ℂ := fun I x => chartJetDet c (automorphyFactor4 C M ∘ I) x / chartJetDet c (automorphyFactor4 C M ∘ I₀) x
  let 𝓣 : Subalgebra ℂ (P → ℂ) :=
    { carrier := {φ | ∃ g ∈ relMatrix D, ∃ h ∈ relMatrix D, ∀ x : P, g x ≠ 0 ∧ φ x = h x / g x}
      mul_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm]; rfl⟩⟩
      add_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem a b'), fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.add_apply, (e x).2, (e' x).2, div_add_div _ _ (e x).1 (e' x).1]; rfl⟩⟩
      algebraMap_mem' := fun r => ⟨1, one_mem _, _, (relMatrix D).algebraMap_mem r, fun x => ⟨one_ne_zero, (div_one _).symm⟩⟩ }
  have kill : ∀ f ∈ relMatrix D, (∀ x : P, f x = 0) → ∀ x ∈ D.X, f x = 0 := fun f a b =>
    (eq_zero_or_eq_zero_of_mul_eq_zero_on_X overflow_le_bucket_capacity f a _ (mul_mem (hMemD i₀) (hF I₀)) fun x hx => mul_eq_zero.2 (or_iff_not_imp_right.2 fun q =>
      b ⟨x, hx, mul_ne_zero_iff.1 q⟩)).resolve_right fun q => mul_ne_zero h0 h2 (q _ base_point_mem_domain)
  have hHomogEval : ∀ (x : P) e (Q : MvPolynomial _ ℂ), Q.IsHomogeneous e →
      eval (fun i => u i x) Q = eval (C.θ M x) Q / automorphyFactor4 C M i₀ x ^ e := fun x e Q h => by
    rw [show (fun i => u i x) = (automorphyFactor4 C M i₀ x)⁻¹ • C.θ M x from funext fun _ => div_eq_inv_mul _ _, TranscendenceData.toFiltration_smul2 h, inv_pow,
      div_eq_inv_mul]
  have hRatio := fun (x : P) I => (hHomogEval x j _ (r1 I)).trans (congrArg (· / _) (r2 I x x.2.1))
  have ev : ∀ Q, (fun x : P => eval (fun i => u i x) Q) ∈ Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) :=
    eval_mvPolynomial_mem fun i => Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
  have hMemFun : (fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) / eval (fun i => u i x) (R I₀)) ∈
      Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) := by
    generalize (X i₀ * ∏ i ∈ T, X i : MvPolynomial _ ℂ) ^ m = Q at hm
    induction hm using Submodule.span_induction with
    | mem Q h =>
      rcases h with ⟨e, a, b⟩ | ⟨I, rfl⟩
      · simp only [hHomogEval _ e Q a, fun x : P => b x x.2.1, zero_div]; exact zero_mem _
      · simp only [hRatio, fun x : P => div_div_div_cancel_right₀ (pow_ne_zero j x.2.2.1), ← div_pow]
        exact _root_.pow_mem (Algebra.subset_adjoin (.inr ⟨I, rfl⟩)) k
    | zero => simp only [map_zero, zero_div]; exact zero_mem _
    | add Q Q' _ _ a b => simp only [map_add, add_div]; exact add_mem a b
    | smul a Q _ b => simp only [smul_eq_mul, map_mul, mul_div_assoc]; exact mul_mem (ev a) b
  have pr : ((fun x : P => eval (fun i => u i x) (R I₀)) * fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) /
      eval (fun i => u i x) (R I₀)) = (u i₀ * ∏ i ∈ T, u i) ^ m := funext fun x => by
    rw [Pi.mul_apply, mul_div_cancel₀ _ ((hRatio x I₀).trans_ne (div_ne_zero (pow_ne_zero _ x.2.2.2) (pow_ne_zero _ x.2.2.1)))]
    simp only [map_pow, map_mul, map_prod, eval_X, Pi.pow_apply, Pi.mul_apply, Finset.prod_apply]
  have hGalois : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ x' : P, ∃ x : P, σ (C.ζ M) = C.ζ M ∧ C.IsConjugateAtLevel σ 1 M x x' := fun σ e x' => by
    obtain ⟨x, h⟩ := eq_of_comp_equiv_symm_eq C p d e _ x'.2.1
    obtain ⟨s, r, -, -, a, b⟩ := S e h
    exact ⟨⟨x, (C.wf _ _ _ _ h.choose_spec.1).1, (map_ne_zero σ).1 (right_ne_zero_of_mul ((a _).symm.trans_ne x'.2.2.1)),
      (map_ne_zero σ).1 (right_ne_zero_of_mul ((b _).symm.trans_ne x'.2.2.2))⟩, e, h⟩
  obtain ⟨z, z0, Z, hZTrace, hZGram, hZRatio⟩ := scaleParameter a2 𝓣 (fun f ⟨g, _, h, b, e⟩ f' ⟨g', _, h', b', e'⟩ q => (eq_zero_or_eq_zero_of_mul_eq_zero_on_X overflow_le_bucket_capacity h b h' b'
      (kill _ (mul_mem b b') fun x => by
        have := congrFun q x
        rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm] at this
        exact (div_eq_zero_iff.1 this).resolve_right (mul_ne_zero (e x).1 (e' x).1))).imp
      (fun q => funext fun x => by rw [(e x).2, q _ x.2.1, zero_div]; rfl) fun q => funext fun x => by
        rw [(e' x).2, q _ x.2.1, zero_div]; rfl) _ (fun σ h => hGalois σ (h _ al)) (by
      rintro _ (⟨i, rfl⟩ | ⟨I, rfl⟩)
      · refine ⟨⟨_, hMemD i₀, _, hMemD i, fun x => ⟨x.2.2.1, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, s0, -, a, -⟩ := S h.1 h.2
        simp only [u, a, map_div₀, mul_div_mul_left _ _ s0]
      · refine ⟨⟨_, hF I₀, _, hF I, fun x => ⟨x.2.2.2, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, -, hSNe, -, a⟩ := S h.1 h.2
        simp only [ρ, a, map_div₀, mul_div_mul_left _ _ hSNe]) (ev (R I₀)) hMemFun
    (pr ▸ _root_.pow_mem (mul_mem (Submonoid.subset_closure (.inl ⟨_, rfl⟩)) (prod_mem fun i _ =>
      Submonoid.subset_closure (.inl ⟨_, rfl⟩))) m) (pr ▸ Function.ne_iff.2 ⟨⟨_, base_point_mem_domain, h0, h2⟩, pow_ne_zero m
        (mul_ne_zero (div_ne_zero h0 h0) ((Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 h1 i hi) h0)))⟩)
  obtain ⟨ζ, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := exists_scalar_mul_integral_poly (hZTrace.insert (C.ζ M)) (Set.forall_mem_insert.2 ⟨al, hZGram⟩)
  refine ⟨ζ, z, one_le_I_two, alpha_add_three_le_two_pow_I_two _ (.inl rfl), z0, fun σ x x' e h => ?_⟩
  have e' := galois_fix_level_three_root (alpha_add_three_le_two_pow_I_two _ (.inl rfl)) e
  have key : ∀ y y' s r, C.IsConjugateAtLevel σ 1 M y y' → Sc C c M σ y y' s r → ∀ I, z * eval (C.θ M y') (R I) - σ z * eval (C.θ M y')
      (map (σ : ℂ →+* ℂ) (R I)) = (z * r ^ k - σ z * s ^ j) * σ (chartJetDet c (automorphyFactor4 C M ∘ I) y) ^ k := fun y y' s r ⟨_, h, _⟩ a I => by
    rw [r2 I _ (C.wf _ _ _ _ h).2.1, a.2.2.2, show C.θ M y' = s • fun i => σ (C.θ M y i) from funext a.2.2.1,
      TranscendenceData.toFiltration_smul2 ((r1 I).map _), ← ringEquiv_eval, r2 I _ (C.wf _ _ _ _ h).1, map_pow]
    ring
  obtain ⟨s, r, a⟩ := S e' h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ := wz x hx
  refine ⟨s, r, a, sub_eq_zero.1 ((mul_eq_zero.1 ((key x x' s r h a I).symm.trans (kill _ (sub_mem ((relMatrix D).smul_mem
    (eval_mvPolynomial_mem hMemD (R I)) z) ((relMatrix D).smul_mem (eval_mvPolynomial_mem hMemD (map (σ : ℂ →+* ℂ) (R I))) (σ z))) (fun y' => ?_) x' hx'))).resolve_right
      (pow_ne_zero _ ((map_ne_zero σ).2 hI)))⟩
  obtain ⟨y, h⟩ := hGalois σ e' y'
  obtain ⟨s, r, a⟩ := S e' h.2
  have := hZRatio σ (fun a m => galois_fix_level_three_root (alpha_add_three_le_two_pow_I_two a (.inr m)) e) y y' h
  have n1 := (map_ne_zero σ).2 y.2.2.1
  have hSigmaNe := (map_ne_zero σ).2 y.2.2.2
  have hFirstComponent := a.1
  simp only [hRatio, a.2.2.1, a.2.2.2, map_mul, map_div₀, map_pow, mul_pow] at this
  refine (key y y' s r h.2 a I).trans (mul_eq_zero_of_left (sub_eq_zero.2 ?_) _)
  field_simp at this
  linear_combination this

theorem eq_of_scaling_relations {n k : ℕ} {s s' r r' A B t z z' : ℂ} (s0 : s ≠ 0) (s1 : s' ≠ 0) (a0 : A ≠ 0) (exists_injective_family_of_distinct_fibers : B ≠ 0) (z0 : z' ≠ 0)
    (a : z * r ^ k = z' * s ^ (n * k + 1)) (b : z * r' ^ k = z' * s' ^ (n * k + 1)) (e : t = s' * A ^ k / B ^ k)
    (h : s ^ n * (r' / B ^ (n * k + 1)) = t ^ n * r / A ^ (n * k + 1)) : t = s := by
  have h1 : s ^ n * r' * A = s' ^ n * r * B := by
    rw [e, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k, pow_succ, pow_succ] at h
    field_simp at h
    linear_combination h
  have h2 := congrArg (z * · ^ k) h1
  simp only [mul_pow, ← pow_mul] at h2
  rw [e, div_eq_iff (pow_ne_zero _ exists_injective_family_of_distinct_fibers)]
  refine mul_left_cancel₀ (mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (n * k) s0) (pow_ne_zero (n * k) s1))) ?_
  linear_combination h2 - s ^ (n * k) * A ^ k * b + s' ^ (n * k) * B ^ k * a

omit C c in
theorem levelProduct (a2 : Siegel2.F.GaloisTransitivity) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance)
    (sl : SL) : ExistsWronskianGaloisScalar := fun D C c k w => by
  obtain ⟨ζ, z, one_le_I_two, alpha_add_three_le_two_pow_I_two, z0, H⟩ := exists_integral_generator_scaling C c a2 overflow_le_bucket_capacity wo wz disjoint_center three_pos dvd_rfl w
  refine ⟨ζ, z, ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two⟩, z0, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.GaloisCompatibleData σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, chartJetDet c (exceptionRateNNReal C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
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
        σ (chartJetDet c (F ∘ I) x) * chartJetDet c (F' ∘ J) x' = σ (chartJetDet c (F ∘ J) x) * chartJetDet c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    disjoint_center D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', sameValueAt_trans g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (det_ne_zero_of_equivariant cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (modularAction D α x) (modularAction D β x') s r → ∀ i, exists_lattice_matrix_factorization β k (exceptionRateNNReal C i) x' =
      s * σ (D.idx5 (ratMatrixToComplex α) x) ^ k / D.idx5 (ratMatrixToComplex β) x' ^ k * σ (exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [exists_lattice_matrix_factorization, exists_lattice_matrix_factorization, show exceptionRateNNReal C i (modularAction D β x') = s * σ (exceptionRateNNReal C i (modularAction D α x)) from q.2.2.1 i, map_div₀, map_pow]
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
        chartJetDet c ((fun (p : _ × _) x => exceptionRateNNReal C p.1 x * exists_lattice_matrix_factorization γ k (exceptionRateNNReal C p.2) x) ∘ fun l => (I' l, j)) y =
          exists_lattice_matrix_factorization γ k (exceptionRateNNReal C j) y ^ (c.N + 1) * chartJetDet c (automorphyFactor4 C 3 ∘ I') y ∧
        chartJetDet c ((fun (p : _ × _) x => exceptionRateNNReal C p.1 x * exists_lattice_matrix_factorization γ k (exceptionRateNNReal C p.2) x) ∘ fun l => (i, I l)) y = automorphyFactor4 C 3 i y ^ (c.N + 1) *
          (chartJetDet c (automorphyFactor4 C 3 ∘ I) (modularAction D γ y) / D.idx5 (ratMatrixToComplex γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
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
    change σ (chartJetDet c (automorphyFactor4 C 3 ∘ I) (modularAction D α x) * chartJetDet c (automorphyFactor4 C 3 ∘ I') x * (automorphyFactor4 C 3 i x * exists_lattice_matrix_factorization α k (exceptionRateNNReal C j) x) ^ (c.N + 1)) * _ =
      σ (chartJetDet c (automorphyFactor4 C 3 ∘ I) (modularAction D α x) * chartJetDet c (automorphyFactor4 C 3 ∘ I') x * (automorphyFactor4 C 3 i x * exists_lattice_matrix_factorization α k (exceptionRateNNReal C j) x) ^ (c.N + 1)) * _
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
  rw [wronskianProductTerm, wronskianProductTerm, show chartJetDet c (exceptionRateNNReal C ∘ a.1) x' = r * σ (chartJetDet c (exceptionRateNNReal C ∘ a.1) x) from q.2.2.2 _, show chartJetDet c (Function.update (exceptionRateNNReal C ∘ a.1) a.2.1
    (exists_lattice_matrix_factorization β (k + 1) (exceptionRateNNReal C a.2.2))) x' = r * σ (chartJetDet c (Function.update (exceptionRateNNReal C ∘ a.1) a.2.1 (exists_lattice_matrix_factorization α (k + 1) (exceptionRateNNReal C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

omit C c in
theorem norm2 (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (wz : WronskianNonvanishing) (pc : LinearGroup.hasSizeBound) (hk : LinearGroup.ProjectiveHeightLaws) (g : ExistsWronskianGaloisScalar) : GaloisEquivThetaRatios :=
    fun D C k hInput => by
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k₀, w⟩ : ∃ k, HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k := B.full
  obtain ⟨ζ, z, one_le_I_two, -, H⟩ := g D C c k₀ w
  have hPowEqBasePow : ∀ γ x, D.idx5 γ x ^ k = D.idx5 γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.level2 3, ∀ x ∈ D.X, D.idx5 (domainActionMatrix D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.level2 3, ∀ x ∈ D.X, D.idx5 (domainActionMatrix D γ) x ^ k = D.idx5 (domainActionMatrix D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((hInput i).2 γ a x b).symm.trans ((automorphic_of_tuple_coord w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, exceptionRateNNReal C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ base_point_mem_domain)
    obtain ⟨I, hI⟩ : ∃ I, chartJetDet c (exceptionRateNNReal C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ base_point_mem_domain).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, exceptionRateNNReal C i₀ x ^ d * exceptionRateNNReal C i x = a := fun i => by
      have f := homogeneous_mul (automorphic_pow (automorphic_of_tuple_coord w i₀) d) (automorphic_of_tuple_coord w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← domainActionMatrix, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), TranscendenceData.toFiltration_smul2 a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((wronskian_mul c hc ce cn (F := exceptionRateNNReal C ∘ I) base_point_mem_domain
      (automorphic_pow (automorphic_of_tuple_coord w i₀) d).1.1 fun _ => (automorphic_of_tuple_coord w _).1.1).symm.trans ((wronskian_congr_on_domain c (F' := fun l _ => a (I l)) (fun l => ha _)
        base_point_mem_domain).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := survives c hc ce base_point_mem_domain
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.bracket2 D.y₀)ᵀ * killingMatrix2 D.L ℂ * 1 = 0 := matrix_ext_of_dot_mul_vec fun u v => by
      rw [← FunctionalTranscendence.WronskianJacobian.killingForm_mulVec_mulVec, ← FunctionalTranscendence.WronskianJacobian.killingForm_projector_adjoint, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (isUnit_killingMatrix_det (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [Datum2.idx5, e2]
  refine ⟨ζ, one_le_I_two.1.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (LinearGroup.correspondenceOfDatum C) (LinearGroup.correspondenceOfDatum C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, hInvRelation⟩ := C.inv _ _ _ _ m
  have c1 : LinearGroup.IsCoherentSeq u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : LinearGroup.IsCoherentSeq v := (C.wf _ _ _ _ m').2.2.2.1
  have := LinearGroup.limMatrix_eq_of_congr (v := fun _ => 1) fun N p => LinearGroup.congr_one_mul_comm (hInvRelation N p)
  rw [LinearGroup.limMatrix_mul, LinearGroup.limMatrix_const_one] at this
  obtain rfl : β = β' := LinearGroup.injective_restrict (by
    rw [← mul_one (LinearGroup.ratMatrixToAlgebra β), ← this, ← mul_assoc, ← (LinearGroup.ratCongr_iff_limMatrix_intertwines c1 c2).1 l, (LinearGroup.ratCongr_iff_limMatrix_intertwines c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, congr_refl2⟩
  rw [hPowEqBasePow, hPowEqBasePow, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end PureShimura2.heightSubmodule.P
