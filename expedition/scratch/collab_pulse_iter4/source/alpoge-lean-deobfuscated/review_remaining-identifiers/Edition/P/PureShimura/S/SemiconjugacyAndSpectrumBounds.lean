/- Reading edition
Transfers semiconjugacy through generated algebras and polynomials, proves separability of
minimal polynomials, and bounds eigenvalue counts on spans of logarithms of Galois images
under stated hypotheses.
-/

import P.PureShimura.P.PrimeBoundAssemblyStep
import P.PureShimura.P.PadicLimitsOfIntegerSequences

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.B
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open SubdataAndModularForms (hMem8)
open Filter Topology
section
variable {n : ℕ} {L : LieLattice2 n} {F : Type} [Field F]
theorem semiconj_adjoin {W : SquareMatrix n F} {S : Set (SquareMatrix n F)} {𝒜 : Subalgebra F (SquareMatrix n F)} (h : ∀ b ∈ S, ∃ a ∈ 𝒜, SemiconjBy W a b) :
    ∀ x ∈ Algebra.adjoin F S, ∃ a ∈ 𝒜, SemiconjBy W a x := fun x m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨_, 𝒜.algebraMap_mem r, (Algebra.commutes r W).symm⟩
  | add _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, add_mem p.1 q.1, p.2.add_right q.2⟩
  | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, mul_mem p.1 q.1, p.2.mul_right q.2⟩
theorem semiconj_aeval {W A B : SquareMatrix n F} (h : SemiconjBy W A B) (P : Polynomial F) : SemiconjBy W (Polynomial.aeval A P) (Polynomial.aeval B P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => rw [map_add, map_add]; exact p.add_right q
  | monomial k r => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
                    exact SemiconjBy.mul_right (Algebra.commutes r W).symm (h.pow_right k)
theorem mulVec_mem_of_mem_adjoin2 {g x : SquareMatrix n F} {V : centralizerSet n F} (h : ∀ a ∈ V, g *ᵥ a ∈ V) (m : x ∈ Algebra.adjoin F {g}) : ∀ a ∈ V, x *ᵥ a ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ h
  | algebraMap r => exact fun a p => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r p
  | add _ _ _ _ p q => exact fun a u => by rw [add_mulVec]; exact add_mem (p a u) (q a u)
  | mul _ _ _ _ p q => exact fun a u => by rw [← mulVec_mulVec]; exact p _ (q a u)
theorem mem_normalizer_iff4 {V : centralizerSet n F} {a : Vec2 n F} : a ∈ lieNormalizer L V ↔ ∀ b ∈ V, ad L F a *ᵥ b ∈ V := by
  simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_antisymm a, neg_mem_iff]
theorem separable_minpoly_of_semiconj {W A x x' : SquareMatrix n ℂ} {P : Polynomial ℂ} (s : P.Separable) (e : Polynomial.aeval A P = 0) (m : x' ∈ Algebra.adjoin ℂ {A})
    (u : IsUnit W) (h : SemiconjBy W x' x) : (minpoly ℂ x).Separable := by
  have := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' A) s.squarefree (by
    rw [Polynomial.aeval_algHom_apply, e, map_zero])).of_mem_adjoin_singleton
      ((AlgHom.map_adjoin_singleton toLinAlgEquiv'.toAlgHom A).le ⟨x', m, rfl⟩)
  refine (PerfectField.separable_iff_squarefree.2 (minpoly.algEquiv_eq toLinAlgEquiv' x' ▸ this.minpoly_squarefree)).of_dvd
    (minpoly.dvd _ _ (u.mul_left_eq_zero.1 ?_))
  rw [← (semiconj_aeval h _).eq, minpoly.aeval, mul_zero]
theorem rank_idempotent_le {J} (hIndexJ : J ∈ periodPoints2 L) {g ε : SquareMatrix n ℂ} {a : Vec2 n ℂ} (m : g ∈ Algebra.adjoin ℂ {ad L ℂ a}) (h : harm L g) (u : IsUnit g)
    (e : ε * ε = ε) (c : Commute ε (ad L ℂ a)) : spectrumCard (ε * g + (1 - ε)) ≤ spectrumCard (ε * ad L ℂ a) := by
  obtain _ | n := n
  · exact (spectrum_card_le_dimension _).trans (Nat.zero_le _)
  obtain ⟨x, x0, hx⟩ : ∃ x, x ≠ 0 ∧ ad L ℂ a *ᵥ x = 0 :=
    (eq_or_ne a 0).elim (fun o => ⟨1, one_ne_zero, by rw [o, ad_zero, zero_mulVec]⟩) fun o => ⟨a, o, ad_mulVec_self a⟩
  have f : g *ᵥ x = x := ad_injective hIndexJ (u.mul_right_cancel ((h x).symm.trans (Algebra.commute_of_mem_adjoin_singleton_of_commute m
    (sub_eq_zero.1 (by rw [← ad_bracket_eq_commutator, hx, ad_zero]) : _ * _ = _).symm).eq.symm))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl : Polynomial.aeval _ P = g⟩ := m
  have t : ∀ A : SquareMatrix (n + 1) ℂ, Polynomial.aeval A P = Polynomial.aeval A P.divX * A + P.coeff 0 • 1 := fun A => by
    conv_lhs => rw [← P.divX_mul_X_add]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [t, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, smul_mulVec, one_mulVec] at f
  rw [smul_left_injective ℂ x0 (f.trans (one_smul _ x).symm), one_smul] at t
  have s : SemiconjBy ε (ad L ℂ a) (ε * ad L ℂ a) := by rw [SemiconjBy, mul_assoc, ← c.eq, ← mul_assoc, e]
  rw [show ε * _ + (1 - ε) = Polynomial.aeval (ε * ad L ℂ a) P by
      rw [t, t (ε * _), ← mul_assoc, ← (semiconj_aeval s _).eq, mul_add, mul_assoc, mul_one]; abel,
    spectrumCard, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  exact Set.ncard_image_le (finite_spectrum _)
theorem mem_normalizer_complexify_iff {V : RationalSubspace n} {a : Vec2 n ℂ} : a ∈ lieNormalizer L (degreeBlock V) ↔ a ∈ degreeBlock (lieNormalizer L V) := by
  refine ⟨fun h => mem_rationalSpan_iff_forall_functional.2 fun φ => Submodule.mem_iInf _ |>.2 fun x => Submodule.mem_iInf _ |>.2 fun m => ?_, fun h =>
    Submodule.span_le.2 ?_ h⟩
  · have := mem_rationalSpan_iff_forall_functional.1 (neg_mem (mem_normalizer_iff4.1 h (Rat.castHom ℂ ∘ x) (Submodule.subset_span ⟨x, m, rfl⟩))) φ
    rw [← ad_mul_vec_antisymm, ← ad_map_ringHom] at this
    exact (congrArg (· ∈ V) (funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def])).mp this
  · rintro _ ⟨a, p, rfl⟩
    refine mem_normalizer_iff4.2 (Submodule.span_le (p := (degreeBlock V).comap (mulVecLin _)).2 ?_)
    rintro _ ⟨b, q, rfl⟩
    exact Submodule.subset_span ⟨_, mem_normalizer_iff4.1 p b q, (comp_mulVec_eq_map_mulVec2 (Rat.castHom ℂ) _ b).trans (by rw [ad_map_ringHom]; rfl)⟩
theorem isLog_of_pow {l m : ℕ} [Fact l.Prime] {g : SquareMatrix n ℚ_[l]} {a} (h : BoxInputIndex L (g ^ m) a) (o : 0 < m) : BoxInputIndex L g a :=
  h.elim fun j h => ⟨m * j, mul_pos o h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
end
theorem spectrum_bound_of_span (hMax2 : SpectrumCardTangentBound) {n l : ℕ} [Fact l.Prime] (L : LieLattice2 n) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (κ : ℚ_[l] →+* F)
    {ν : AbsoluteValue F ℝ} (c : ∀ x, ν (κ x) = ‖x‖) {ε : SquareMatrix n F} (e : ε * ε = ε) (𝒯 : Submonoid (SquareMatrix n ℚ_[l])) {m}
    (h : ∀ g ∈ 𝒯, Commute ε (g.map κ) ∧ (spectrum F (ε * g.map κ + (1 - ε))).ncard ≤ m) :
    ∀ A ∈ Submodule.span F {A | ∃ g ∈ 𝒯, ∃ a, BoxInputIndex L g a ∧ A = ε * ad L F (κ ∘ a)}, (spectrum F A).ncard ≤ m := fun A p => by
  let := ν.toNormedField
  replace c := (AddMonoidHomClass.isometry_of_norm κ c).continuous
  refine hMax2 F n m ⟨⟨(fun g : SquareMatrix n ℚ_[l] => ε * g.map κ + (1 - ε)) '' 𝒯, ?_⟩, 1, one_mem 𝒯, by simp⟩ (fun j => κ (l ^ j))
    (fun j => (map_ne_zero κ).2 (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)))
    (map_zero κ ▸ (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one))
    (by rintro _ ⟨g, a, rfl⟩; exact (h g a).2) A (Submodule.span_mono ?_ p)
  · rintro _ _ ⟨g, a, rfl⟩ ⟨g', b, rfl⟩
    exact ⟨g * g', mul_mem a b, by simp only [idempotent_block_mul_one e (h g a).1, Matrix.map_mul]⟩
  rintro _ ⟨g, b, a, ⟨j, -, t⟩, rfl⟩
  rw [← ad_map_ringHom]
  refine ⟨_, fun i => ⟨g ^ (j * l ^ i), pow_mem b _, rfl⟩, ((((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map c)).tendsto _).comp t).congr
    fun i => ?_⟩
  have : ∀ (s : ℚ_[l]) (X : SquareMatrix n ℚ_[l]), (s⁻¹ • (X - 1)).map κ = (κ s)⁻¹ • (X.map κ - 1) := fun s X =>
    Matrix.ext fun a b => by simp [one_apply, apply_ite κ]
  simp only [Function.comp, id, this, mul_smul_comm, mul_sub, mul_one]
  congr 1; abel
theorem normalizer_partner_le_normalizer (minLie : F.MinimalLieDomainProperties) {D : Datum2} {U y} (t : D.IsMinimalLie U y) (u : U ≤ D.partner y) : lieNormalizer D.L (D.partner y) ≤ lieNormalizer D.L (toFamily2 D U) := fun a p => by
  have b : D.partner y ≤ lieNormalizer D.L U := sInf_le ⟨fun x p x' q => mem_normalizer_iff4.2 fun b r => by
    rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (mem_normalizer_iff4.1 p _ (mem_normalizer_iff4.1 q b r)) (mem_normalizer_iff4.1 q _ (mem_normalizer_iff4.1 p b r)), mem_real_span_iff_rho_add_central.2 fun φ => mem_normalizer_iff4.2 fun b r =>
      functional_comp_ad_mulVec φ y b ▸ mem_real_span_iff_rho_add_central.1 (t.1.2.2 b r) φ⟩
  have c : U ≤ U.comap (ad D.L ℚ a).mulVecLin := ((minLie D U y).2 t).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, q, x', r, rfl⟩
    have := add_mem (mem_normalizer_iff4.1 (b (mem_normalizer_iff4.1 p x (u q))) x' r) (neg_mem (mem_normalizer_iff4.1 (b (mem_normalizer_iff4.1 p x' (u r))) x q))
    rwa [← ad_mul_vec_antisymm, ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel] at this))
  refine mem_normalizer_iff4.2 (Submodule.span_le (p := (toFamily2 D U).comap (mulVecLin _)).2 ?_)
  rintro _ ⟨ω, q, x, r, rfl⟩
  exact Submodule.subset_span ⟨ω, q, _, c r, by simp only [mulVecLin_apply, mulVec_mulVec, q a]⟩
section
variable {D : Datum2} {C : D.ThetaFamilyData} {k : ComplexSubfield} {y : Vec2 D.n ℝ} (R : CompatibleLAdicSystem C k y) {σ : hgLe2 k} {l : ℕ} [Fact l.Prime] {ε : SquareMatrix D.n ℂ} {u}
theorem matchesActivity_rho (h : C.GaloisCompatibleData σ.1 y y u) : PadicLevelBounds.HasTaggedMatrixLimit.matchesActivity (R.ϱ l σ) u := fun i j N o => by simpa [toPadicSquareMatrix, queryKey] using (R.lim σ u h l).2 N o i j
theorem ultralimitFiltration (h : C.GaloisCompatibleData σ.1 y y u) : HasTaggedMatrixLimit u (R.ϱ l σ) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    simpa [norm_sub_rev] using matchesActivity_rho R (l := l) h i j _ (pow_pos (Fact.out : l.Prime).pos m))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))
open PadicLevelBounds.HasTaggedMatrixLimit in
theorem restrictedStabilizer {n : ℕ} {U : RationalSubspace n} {g : SquareMatrix n ℚ_[l]} {u} (h : matchesActivity g u) (f : IsModularlyIntertwined u U U) (i : ℚ_[l] →+* ℂ) : ∀ a ∈ degreeBlock U, g.map i *ᵥ a ∈ degreeBlock U :=
  span_cast_le_of_int (K := ℂ) (P := (degreeBlock U).comap (g.map i).mulVecLin) fun a m => by
    have k : g *ᵥ augmentedCoords _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (Vec2 n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := joint_consequence_of_inputs (l := l) e
      obtain ⟨b, hbMem, b2⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨matrixCentralizer b, hbMem, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact norm_add_le_of_le4 (h.mul_vec_eq_of_cm_fixed_torsion a i N p) (auxNode (b2 i)) (by simp [matrixCentralizer])
    show g.map i *ᵥ augmentedCoords ℂ a ∈ degreeBlock U
    rw [map_mulVec_intCoords]
    exact mem_rationalSpan_iff_forall_functional.2 fun φ => mem_span_iff_functionals.1 k (φ.comp i.toRatAlgHom.toLinearMap)
variable {R}
theorem exists_log_scaled_pow (log : LogarithmExistence) {a} (h : BoxInputIndex D.L (R.ϱ l σ) a) {m : ℕ} (o : 0 < m) :
    ∃ (a' : _) (q : ℚ_[l]), q ≠ 0 ∧ BoxInputIndex D.L (R.ϱ l (σ ^ m)) a' ∧ a = q • a' := by
  obtain ⟨a', p⟩ := (log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l (σ ^ m))).1
  obtain ⟨q, q0, e⟩ := ((log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)).2 a' (isLog_of_pow (map_pow (R.ϱ l) σ m ▸ p) o)).2.1 a h
  exact ⟨a', q, Rat.cast_ne_zero.2 q0.ne', p, e⟩
theorem exists_eigenscalar_of_bounded (hScalarAction : CentralIdempotentDecomposition) (e : HasExactLevel D ε) {ω} (h : ω ∈ PureShimura2.W.boundedIntegralGeneratorData D) : ∃ z : ℂ, z • ε = ε * hMem8 ω := by
  obtain ⟨s, a, -, b, c⟩ := (hScalarAction D).2
  refine Submodule.mem_span_singleton.1 (Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε)).2
    (fun ε' m => Submodule.mem_span_singleton.2 ?_) (b.ge (Submodule.subset_span ⟨ω, h, rfl⟩)))
  obtain rfl | d := eq_or_ne ε ε'
  exacts [⟨1, (one_smul _ _).trans e.1.symm⟩, ⟨0, (zero_smul _ _).trans ((c ε ((a ε).2 e)).2 ε' m d).symm⟩]
theorem spectrumCard_le_of_rep_bound (hMax2 : SpectrumCardTangentBound) (log : LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (v : Place2 l) (e : HasExactLevel D ε) {m} (h : ∀ τ ∈ K R (l ^ 2), binaryEncode v.κ ε (R.ϱ l τ) ≤ m)
    {U} (r : ∀ x ∈ U, (fun i => (x i : ℚ_[l])) ∈ lAdicLieSpan l C k y) {a} (p : BoxInputIndex D.L (R.ϱ l σ) a) :
    ∀ b ∈ degreeBlock (toFamily2 D U), spectrumCard (ε * ad D.L ℂ (v.κ ∘ a + b)) ≤ m := fun b q => by
  obtain ⟨T, hT⟩ : ∃ T : centralizerSet D.n ℂ, ∀ b, b ∈ T ↔ ε * ad D.L ℂ b ∈ Submodule.span ℂ {A | ∃ g ∈ (K R (l ^ 2)).toSubmonoid.map (R.ϱ l),
      ∃ a, BoxInputIndex D.L g a ∧ A = ε * ad D.L ℂ (v.κ ∘ a)} :=
    ⟨Submodule.comap (LinearMap.mulLeft ℂ ε ∘ₗ adLinear D.L ℂ) _, fun _ => Submodule.mem_comap⟩
  have hScale : ∀ (c : ℚ_[l]) (x : Vec2 D.n ℚ_[l]), v.κ ∘ (c • x) = v.κ c • v.κ ∘ x := fun c x => funext fun _ => map_mul _ _ _
  have t1 : ∀ σ a, BoxInputIndex D.L (R.ϱ l σ) a → v.κ ∘ a ∈ T := fun σ a p => by
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (kernel_index_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 σ
    obtain ⟨a', q, -, p', e'⟩ := exists_log_scaled_pow log p o
    rw [e', hScale]
    exact T.smul_mem _ ((hT _).2 (Submodule.subset_span ⟨_, ⟨_, w, rfl⟩, a', p', rfl⟩))
  have t2 : ∀ ω ∈ PureShimura2.W.boundedIntegralGeneratorData D, ∀ b ∈ T, hMem8 ω *ᵥ b ∈ T := fun ω c b m => by
    obtain ⟨z, f⟩ := exists_eigenscalar_of_bounded hScalarAction e c
    rw [hT, ad_mulVec_of_central (z := hMem8 ω) (map_commute_ad (Rat.castHom ℂ) c), ← mul_assoc, ← f, smul_mul_assoc]
    exact Submodule.smul_mem _ z ((hT b).1 m)
  have hMapMem : ∀ x ∈ lAdicLieSpan l C k y, v.κ ∘ x ∈ T := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨ω, c, u, g, a, ⟨τ, f, w⟩, s, p, rfl⟩ := m
      rw [PadicLevelBounds.AdelicCongruence.comp_mulVec_eq_map_mulVec2, padic_cast_map_eq_complex]
      exact t2 ω c _ (t1 ⟨τ, mem_fixing_subgroup_iff2.2 f⟩ a (by rwa [← tendsto_nhds_unique s (ultralimitFiltration R (σ := ⟨τ, mem_fixing_subgroup_iff2.2 f⟩) w)]))
    | zero => rw [show v.κ ∘ (0 : Vec2 D.n _) = 0 from funext fun _ => map_zero v.κ]; exact T.zero_mem
    | add x z _ _ p q => rw [show v.κ ∘ (x + z) = v.κ ∘ x + v.κ ∘ z from funext fun _ => map_add v.κ _ _]; exact T.add_mem p q
    | smul c x _ p => rw [hScale]; exact T.smul_mem _ p
  have hSpanLe : toFamily2 D U ≤ (T.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) := Submodule.span_le.2 (by
    rintro _ ⟨ω, c, x, m, rfl⟩
    change Rat.castHom ℂ ∘ _ ∈ T
    rw [PadicLevelBounds.AdelicCongruence.comp_mulVec_eq_map_mulVec2, show Rat.castHom ℂ ∘ x = v.κ ∘ (fun i => (x i : ℚ_[l])) from funext fun _ => (map_ratCast v.κ _).symm]
    exact t2 ω c _ (hMapMem _ (r x m)))
  exact spectrum_bound_of_span hMax2 D.L v.κ v.nm e.1 _ (by rintro _ ⟨g, w, rfl⟩; exact ⟨idempotent_commute_rep v.κ log w e, h g w⟩) _
    ((hT _).1 (T.add_mem (t1 σ a p) (Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact hSpanLe m) q)))
end
variable {S : Scheme2}
theorem assembled_statement_of_inputs (minLie : F.MinimalLieDomainProperties) (hMax2 : SpectrumCardTangentBound) (unipotentCriterion_holds : UnipotentCriterion) (log : LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (main_step_holds : LocalAlignmentMatrices) (main_of_bounds : CentralizerSeparabilityBound) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (correctedSubmonoid : GenericElementIsStrip)
    (hRecovery2 : Ext S → TopElementMaximizesSpectrum S) : ExtImpliesIdempotentBounds S := fun x rk D U₀ s => by
  obtain ⟨r₀, _, r2, hRadiusSpec⟩ := x.hIgnore.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, hIgnore⟩ := x.hIgnore.2.1 D (unit_square_roots_finite_field s) r₀ r2
  obtain ⟨c₁, hRelation3⟩ := x.ar.2.2.2.1 D
  obtain ⟨c₂, id⟩ := main_of_bounds D
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, r₀, ζ, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, hR, r1, hRelation3⟩ := hRelation3 y k η hi hh
  have hTwoLeDeg : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i b2 hConstructCost hFirstCard m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (add_le_pow_succ_add hTwoLeDeg r1 ((Real.log_le_self (by positivity)).trans (natCast_le_pow_self3 hTwoLeDeg _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have hDivisibility := lt_prime_of_factorial_dvd w hFirstCard (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, hIgnore, -, ce, -⟩ := hIgnore p w y γ b2 (hRadiusSpec y hi.1 hy) ((mem_kernel_iff_sameValueAt (R := R) (by omega) mk).1 m) (by omega)
    (hConstructCost ▸ mem_fixing_subgroup_iff2.1 σ.2 _ hz) (hRelation3 p w (mt (·.mul_right _) hFirstCard) (hConstructCost ▸ mem_fixing_subgroup_iff2.1 σ.2)) (hConstructCost ▸ mk)
  obtain ⟨θ, e1, e2, hDualPairing, ⟨N, n1, j, hSupEqMax⟩, N', sampleDegrees, hPeriodFirst, hPeriodSecond⟩ := ce x.ar.1
  obtain ⟨frobElem, -, d1, d2, ⟨_, -, d3⟩, -⟩ := hIgnore.frob
  have hFixed : realMatrix δ *ᵥ z = z := realSpan_le_iff (W := (realMatrix δ).mulVecLin.eqLocus .id).2 (fun a h => (realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (d2 a h))) hIgnore.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z hIgnore.tor.1.1 θ N N' (p ^ j) hDualPairing.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (map_mem_adjoin (Rat.castHom ℝ) e1) ((isHom_intMatrixToReal (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) hFixed)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((hScalarAction D).1 𝔱 δ (Submodule.ext fun b =>
      mem_centralizer_iff2.trans (hIgnore.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) hSupEqMax hPeriodFirst hPeriodSecond
  have t := main_step_holds D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk hIgnore
  obtain ⟨W', -, hWPrimeSpec, hWPrimeRelation, hWPrimeBound, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o hOrder => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast pow_le_pow_mul5 (add_le_pow_succ_add p2 (add_le_pow_succ_add p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast sampleDegrees))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, hWidthBound, hDistGeodesic, ternaryWeights, -⟩ := t l o
  have u := hWidthBound.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {hMem8 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, hAlg13, rfl⟩ := exists_log_scaled_pow log hOrder (mul_pos c0 frobElem)
    rw [← ad_map_ringHom, ad_smul]
    refine semiconj_adjoin ?_ _ (map_mem_adjoin v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l _)).2 a hAlg13).1 q))
    rintro _ rfl
    refine ⟨hMem8 δ ^ f, pow_mem (map_mem_adjoin (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← padic_cast_map_eq_complex v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map ternaryWeights v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => correctedSubmonoid D U y _ (main_statement_of_component_inputs D U y ex.1).1 (mem_normalizer_complexify_iff.2 (Submodule.span_mono (Set.image_mono (normalizer_partner_le_normalizer minLie ex.1 ex.2.1))
    (mem_normalizer_complexify_iff.1 (mem_normalizer_iff4.2 (mulVec_mem_of_mem_adjoin2 (restrictedStabilizer (matchesActivity_rho R mk) (x.hIgnore.2.2.2.2.1 D σ y γ _ mk (admissible_minimal_subspace hi.1)) v.κ) (ad_map_ringHom v.κ a ▸ map_mem_adjoin v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)).2 a hOrder).1)))))) (separable_minpoly_of_semiconj (sep.map (f := Rat.castHom ℂ)) ((aeval_map_ringHom3 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (spectrumCard_le_of_rep_bound hMax2 log hScalarAction v e (fun τ => hRecovery2 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) hOrder b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconj_adjoin (W := W.map v.κ) (𝒜 := curve_valuation_ratio_cases D (hMem8 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (commute_generators_of_uniformization v.κ hDistGeodesic ω h).symm⟩]) π m
    have := (RationalPeriodMap.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (hWidthBound.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (hWidthBound.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hWidthBound.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (kernel_index_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 frobElem) o
  rw [← pow_mul] at h
  rw [← spectrumCount_pow_eq i unipotentCriterion_holds log (show σ ∈ K R (3 ^ 2) from top.1) e o', spectrumCount_pow_eq_conj i hScalarAction hWPrimeSpec hWPrimeRelation hWPrimeBound e, ← spectrumCount_pow_eq_conj v.κ hScalarAction hWidthBound hDistGeodesic ternaryWeights e]
  obtain ⟨a', q, q0, hAlg13, e'⟩ := exists_log_scaled_pow log hOrder o'
  refine rank_idempotent_le D.mem (ad_map_ringHom v.κ a ▸ map_mem_adjoin v.κ (Algebra.adjoin_le ?_ (rep_mem_adjoin_of_log log h hAlg13))) (isHom_intMatrixToReal _ (haAux7 R l _).1.2)
    ((haAux7 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', ad_smul]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end PureShimura2.EffectiveLieBound.B
