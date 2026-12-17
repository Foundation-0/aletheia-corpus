/- Reading edition
Controls the number of distinct eigenvalues of ℓ-adic Galois images, transfers such bounds
across primes, finds small auxiliary primes, and assembles many auxiliary hypotheses into
the top-level result.
-/

import P.PureShimura.A.AdjoinedAdSubalgebraConstruction
import P.PureShimura.P.PrimeBoundAssemblyStep
import P.PureShimura.I.IntegralCastsAndPeriodPullback

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.shift_invariant_of_le
open Matrix Module PureShimura2.L PureShimura2.LT.A.K PureShimura2.EffectiveLieBound.B Filter
open Algebra (adjoin)
open Transfer4 (RulePiece queryKey Lower2)
open E (ComplexSubfield toPadicSquareMatrix BoundedFrobeniusPrime)
open GeometricPointStabilizers (spectrumCard EntriesBounded2 hHeightAux4 SpectrumCardAlgebraic Ext)
open PadicLevelBounds (RationalPeriodMap padicVal)
open EffectiveLieBound (CompatibleLAdicSystem hgLe2 EffectiveBoundStatement NumberFieldGaloisIndex BoundedIndexNonvanishingSubgroup UnipotentCriterion LocalAlignmentMatrices CentralizerSeparabilityBound CentralIdempotentDecomposition CompatibleSystemsExist)
open SubdataAndModularForms (hMem8)

theorem exists_small_good_prime (vanishing_of_lattice_translates : EffectiveBoundStatement) (hIndex2 : NumberFieldGaloisIndex) : ∃ c : ℕ, ∀ (k : ComplexSubfield) [FiniteDimensional ℚ k] (A : Subgroup (hgLe2 k)) (τ : hgLe2 k) (r p₀ : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → PolynomialAction A → EffectiveLieBound.IsFixedByInertia r (hgLe2 k) → ContainsInertiaAwayFrom r A → ∃ (p : ℕ) (v : RulePiece p), ∃ g ∈ A, PadicFrobeniusLift.tailComplementSum v ∧ ¬ p ∣ r ∧ p ≠ p₀ ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 1 + 2) ^ c := vanishing_of_lattice_translates.imp fun c h k _ A τ r p₀ n hrZeroCond ⟨k', _, o⟩ u u' => by
  have := binaryEquiv k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (hgLe2 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, fixing_antitone le_sup_left m⟩, o _ (fixing_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) hrZeroCond
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (hIndex2 k).1] using f⟩
section
variable {D : Datum2} {C : D.ThetaFamilyData} {k : ComplexSubfield} {y : Vec2 D.n ℝ} {R : CompatibleLAdicSystem C k y} {σ : hgLe2 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ)
variable (R) in
def ev (σ : hgLe2 k) : ℕ := spectrumCard ((R.ϱ l σ).map i)
theorem ev_pow_eq (unipotentCriterion_holds : UnipotentCriterion) (h : σ ∈ K R (l ^ 2)) {m : ℕ} (o : 0 < m) : ev R i (σ ^ m) = ev R i σ := by
  rw [ev, map_pow, Matrix.map_pow]
  have := spectrumCard_pow_eq (g := (R.ϱ l σ).map i) (mul_one 1) (.one_left _) ((haAux7 R l σ).1.1.map i.mapMatrix) ((unipotentCriterion_holds _).1 l i _ (coeffValLe_of_mem_kernel_prime_pow h)) o
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem semiconjBy_pow_map {W : SquareMatrix D.n ℚ_[l]} {δ : SquareMatrix D.n ℚ} {c e : ℕ} (p : W * toPadicSquareMatrix δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    SemiconjBy (W.map i) (hMem8 δ ^ (e * j)) ((R.ϱ l (σ ^ (c * j))).map i) := by
  rw [← padic_cast_map_eq_complex i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact (SemiconjBy.pow_right p j).map i.mapMatrix
theorem ev_pow_eq_of_conj {W : SquareMatrix D.n ℚ_[l]} {δ : SquareMatrix D.n ℚ} {c e : ℕ} (u : hHeightAux4 D.L W) (p : W * toPadicSquareMatrix δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    ev R i (σ ^ (c * j)) = spectrumCard (hMem8 δ ^ (e * j)) := by
  have := spectrumCard_conj_eq (W := W.map i) (u.1.1.map i.mapMatrix) (.one_left _) (semiconjBy_pow_map i p j).eq
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem norm_prime_pow (j : ℕ) : ‖(l : ℚ_[l])‖ ^ j = ((l : ℝ) ^ j)⁻¹ := by rw [Padic.norm_p, inv_pow]
theorem hasTaggedMatrixLimit_rep {u} (h : C.GaloisCompatibleData σ.1 y y u) : HasTaggedMatrixLimit u (R.ϱ l σ) := fun j a b => by
  simpa [toPadicSquareMatrix, queryKey] using (R.lim σ u h l).2 (l ^ j) (pow_pos (Fact.out : l.Prime).pos j) a b
variable (size2 : LogarithmExistence) (P : Place2 l)
include size2
theorem spectrumCard_ad_le_of_ev_bound {m} (h : ∀ τ ∈ K R (l ^ 2), ev R P.j τ ≤ m) : ∀ b ∈ projective_height_properties C k y P, spectrumCard (ad D.L ℂ b) ≤ m := fun b p => by
  refine (size2 l _ P.j).2.2 ((K R (l ^ 2)).toSubmonoid.map (R.ϱ l)) m (by rintro _ ⟨τ, q, rfl⟩; exact h τ q) (adLinear D.L ℂ b)
    (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ p))
  rintro _ ⟨u, g, x, ⟨τ, t, mk⟩, a, b, rfl⟩
  obtain rfl : g = R.ϱ l ⟨τ, mem_fixing_subgroup_iff2.2 t⟩ := Matrix.ext fun r s => eq_of_norm_sub_le_zero (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))) fun j => by
      rw [← sub_add_sub_cancel _ (u (l ^ j) r s : ℚ_[l]), norm_prime_pow]
      exact (Padic.nonarchimedean _ _).trans (max_le (a j r s) ((norm_sub_rev _ _).trans_le (hasTaggedMatrixLimit_rep (σ := ⟨τ, _⟩) mk j r s))))
  refine Submodule.subset_span ⟨_, ⟨_, fun q _ => ?_, rfl⟩, _, b, (PadicLevelBounds.AdelicCongruence.ad_map_ringHom P.j x).symm⟩
  rw [map_one]
  obtain rfl | o := eq_or_ne q l
  · rw [Nat.cast_pow, norm_pow, norm_prime_pow]; exact b.1
  · rw [Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out Fact.out).2 o).pow_right 2), sub_eq_add_neg]
    exact RationalPeriodMap.add (v := padicVal q) (haAux7 R q _).2.1 (PadicLevelBounds.AdelicCongruence.entry_bound_neg PadicLevelBounds.entryBound_one)
theorem exists_pow_adjoin_ad_equiv (log : GeometricPointStabilizers.LogarithmExistence) (h : σ ∈ K R (l ^ 2)) : ∃ m, 0 < m ∧ ∃ a ∈ projective_height_properties C k y P, ad D.L ℂ a ∈ adjoin ℂ {(R.ϱ l (σ ^ m)).map P.j} ∧
    (R.ϱ l (σ ^ m)).map P.j ∈ adjoin ℂ {ad D.L ℂ a} := by
  obtain ⟨a, m, o, t⟩ := (log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)).1
  obtain ⟨g1, g2, -⟩ := size2 l (Fin D.n) P.j
  obtain ⟨A, q⟩ := g1 _ (norm_prime_pow (l := l) 2 ▸ coeffValLe_of_mem_kernel_prime_pow h)
  replace q := (g2 _ _ q).2.1 m
  simp only [pow_mul] at t
  rw [tendsto_nhds_unique (g2 _ _ q).2.2 t, ← map_pow] at q
  obtain ⟨u, mk⟩ := R.ex (σ ^ m)
  refine ⟨m, o, _, Submodule.subset_span ⟨u, _, a, ⟨_, mem_fixing_subgroup_iff2.1 (σ ^ m).2, mk⟩, hasTaggedMatrixLimit_rep mk, q, rfl⟩, ?_⟩
  rw [← PadicLevelBounds.AdelicCongruence.ad_map_ringHom]
  exact ⟨map_mem_adjoin _ ((g2 _ _ q).1.ge (Algebra.self_mem_adjoin_singleton _ _)), map_mem_adjoin _ ((g2 _ _ q).1.le (Algebra.self_mem_adjoin_singleton _ _))⟩
end
theorem small (a2 : Siegel2.F.GaloisTransitivity) {n p N N' j : ℕ} {θ : SquareMatrix n ℚ} {Q : SquareMatrix n ℝ} (hp : p.Prime) (q : Q.PosDef) (i : (realMatrix θ)ᵀ * Q * realMatrix θ = Q)
    (sep : (minpoly ℚ θ).Separable) (d : Lower2 (N * p ^ j) θ) (o : 0 < N') (z : IsIntegral ℤ ((N' : ℚ) • θ)) : ∃ (b : ℕ) (s : Set ℂ), 0 < b ∧
      (b : ℝ) ≤ (2 * (N * N')) ^ n ^ 2 ∧ (∀ a ∈ s, IsAlgebraic ℚ a ∧ IsFixedByInertia b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : Place2 l) (W : SquareMatrix n ℚ_[l]), l ≠ p →
        IsUnit W → EntriesBounded2 1 W → EntriesBounded2 1 W⁻¹ → ∃ (T : SquareMatrix n ℂ) (e : Fin n → SquareMatrix n ℂ), extendedDegree T ∧ CompleteOrthogonalIdempotents e ∧ (∀ χ, IsIntegralMatrix2 P.O ((b : ℂ) • e χ)) ∧
          (∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)) ∧ (∀ M ∈ adjoin ℂ {T}, M ∈ Submodule.span ℂ (Set.range e)) ∧
          ∀ A ∈ adjoin ℂ {hMem8 θ}, ∀ B, SemiconjBy (W.map P.j) A B → B ∈ adjoin ℂ {T} := by
  have hNNPos : 0 < N * N' := mul_pos (Nat.pos_of_mul_pos_right d.1) o
  have c0 : ((N * N' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hNNPos.ne'
  obtain ⟨s, s1, s2, hSpecA, hFrame⟩ := spec (A := ((N * N' : ℕ) : ℚ) • θ) (by rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]; exact z.nsmul N)
  have t0 : (((N * N' : ℕ) : ℚ) • θ).map (Rat.castHom ℂ) = ((N * N' : ℕ) : ℂ) • hMem8 θ := Matrix.ext fun _ _ => by simp [hMem8]
  rw [t0] at s2
  have dg : extendedDegree (((N * N' : ℕ) : ℂ) • hMem8 θ) := (diagonalizable_of_separable_minpoly ((sep.map (f := Rat.castHom ℂ)).of_dvd (minpoly.dvd ℂ (hMem8 θ)
    ((aeval_map_ringHom3 (Rat.castHom ℂ) θ _).symm.trans (by rw [minpoly.aeval]; simp))))).of_dist_le2 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _)
  obtain ⟨b, hBPos, b1, b2⟩ := additional_joint_input_proof (Q := N * N') (fun _ => LT.A.rational_of_galois_fixed a2) hSpecA (by exact_mod_cast hNNPos) (fun a m => ⟨hFrame a m, by
    obtain ⟨v, o, e⟩ := mem_spectrum_iff_exists_eigenvector2.1 ((s2 a).1 m)
    have := first_joint_of_inputs q i (μ := ((N * N' : ℕ) : ℂ)⁻¹ * a) o (by
      rw [mul_smul, ← e, smul_mulVec, inv_smul_smul₀ c0]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    rw [norm_mul, norm_inv, inv_mul_eq_one₀ (norm_ne_zero_iff.2 c0)] at this
    simp [← this]⟩) s1
  refine ⟨b, s, hBPos, b1, fun a m => ⟨(hFrame a m).tower_top.isAlgebraic, fun r O σ r1 r2 hPowLe45 hEqCase => (b2 a m).elim fun c h =>
    exists_poly_derivation_extends hFrame m (hSpecA σ a m) h.1 h.2 O r1 r2 hPowLe45 (hEqCase a (mem_of_isIntegral7 O (hFrame a m)) (hFrame a m).tower_top.isAlgebraic)⟩, fun l _ P W lp u w w' => ?_⟩
  have sc : SemiconjBy (W.map P.j) (((N * N' : ℕ) : ℂ) • hMem8 θ) ((W * toPadicSquareMatrix (((N * N' : ℕ) : ℚ) • θ) * W⁻¹).map P.j) := by
    rw [← t0, SemiconjBy, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u), Matrix.map_mul, padic_cast_map_eq_complex]
    rfl
  have hConj : EntriesBounded2 1 (W * toPadicSquareMatrix (((N * N' : ℕ) : ℚ) • θ) * W⁻¹) := by
    obtain ⟨A, -, e, -⟩ := d.2.2
    have p0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have : ((N * N' : ℕ) : ℚ) • θ = ((N' : ℚ) / p ^ j) • queryKey A := by
      rw [e, smul_smul]; congr 1; push_cast; field_simp
    rw [this]
    exact PadicLevelBounds.AdelicCongruence.entry_bound_mono ((RationalPeriodMap.mul (v := padicVal l) w (PadicLevelBounds.AdelicCongruence.entry_bound_mono (PadicLevelBounds.AdelicCongruence.entry_bound_smul_int_matrix (l := l) ((N' : ℚ) / p ^ j) A) (s := 1) (by
      push_cast
      rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 lp), one_pow, div_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _)) one_pos.le one_pos.le).mul w' (by positivity) one_pos.le) (by simp)
  generalize W * toPadicSquareMatrix (((N * N' : ℕ) : ℚ) • θ) * W⁻¹ = T at sc hConj
  replace u : IsUnit (W.map P.j) := u.map P.j.mapMatrix
  have cr : ∀ f : Polynomial ℂ, (∀ a ∈ s, f.eval a = 0) → Polynomial.aeval (T.map P.j) f = 0 := fun f h => u.mul_left_eq_zero.1 (by
    rw [← (semiconjBy_aeval sc f).eq, dg.ext (M := Polynomial.aeval _ f) (N := 0) fun μ v e => ?_, mul_zero]
    obtain rfl | o := eq_or_ne v 0
    · rw [mulVec_zero, mulVec_zero]
    · exact (aeval_actsByEval _ f μ v e).trans (by simp [h μ ((s2 μ).2 (mem_spectrum_iff_exists_eigenvector2.2 ⟨v, o, e⟩))]))
  obtain ⟨e, e1, e2, e3⟩ := proj _ cr s1
  refine ⟨_, e, diagonalizable_of_separable_minpoly (generated_field_separation_holds (t := s) Function.injective_id (cr _ fun a m => by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero m (by simp))), e1, e3 P.O.toSubring b (fun a m => ⟨mem_of_isIntegral7 _ (hFrame a m),
      (b2 a m).imp fun _ h => ⟨mem_of_isIntegral7 _ h.1, h.2⟩⟩) fun r t => (P.int _).2 (hConj r t), fun χ => one_smul ℂ (e χ) ▸ e3 (Subfield.closure _).toSubring 1
      (fun a m => ⟨Subfield.subset_closure (.inr m), _, Subfield.inv_mem _ (prod_mem fun x k => sub_mem (Subfield.subset_closure (.inr m))
        (Subfield.subset_closure (.inr (Finset.mem_of_mem_erase k)))), (inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun x k =>
          sub_ne_zero.2 (Finset.ne_of_mem_erase k).symm)).symm⟩) (fun r t => Subfield.subset_closure (.inl ⟨_, rfl⟩)) χ, e2, fun A m B h => ?_⟩
  replace m := mem_adjoin_trans (inv_smul_smul₀ c0 (hMem8 θ) ▸ Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ (((N * N' : ℕ) : ℂ) • hMem8 θ)) _) m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m ⊢
  obtain ⟨f, rfl⟩ := m
  exact ⟨f, u.mul_right_cancel ((semiconjBy_aeval sc f).eq.symm.trans h.eq)⟩
variable {S : Scheme2} (coordWeight : BoundedIndexNonvanishingSubgroup) (ne : SpectrumCardAlgebraic) (unipotentCriterion_holds : UnipotentCriterion)
include coordWeight ne unipotentCriterion_holds
theorem exists_normal_subgroup_bound (D : Datum2) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ, ∀ {C : D.ThetaFamilyData} {k y} (R : CompatibleLAdicSystem C k y) (i : ℚ_[l] →+* ℂ) (G : Subgroup (hgLe2 k)),
    G ≤ K R (l ^ 2) → G.index ≠ 0 → ∃ g₁ ∈ G, ∃ N ≤ G, ∃ j, (∀ x ∈ N, g₁ * x * g₁⁻¹ ∈ N) ∧ N.index ≤ c * G.index ∧ G ⊓ K R (l ^ j) ≤ N ∧
      ∀ g ∈ N, ∀ τ ∈ K R (l ^ 2), ev R i τ ≤ ev R i (g₁ * g) := by
  obtain ⟨d, q⟩ := exists_poly_preserving_spectrum_lower (n := D.n) ne 1
  simp only [one_mul, sub_self, add_zero] at q
  refine (coordWeight (Fin D.n) l d 1).imp fun c h C k y R i G p hPCond => ?_
  obtain ⟨τ, u, v⟩ := exists_max_of_bounded (S := K R (l ^ 2)) (ev R i) (fun _ => spectrum_card_le_dimension _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hPCond τ
  obtain ⟨Q, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, ack_iterate_bound, e0, hGen15, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => coeffValLe_of_mem_kernel_prime_pow (p g.2)) inferInstance
    (by simp) fun _ => ⟨cartanForm_map_one, ⟨_, w⟩, complement_mul_add⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, hGen15 _ trivial fun u v => (coeffValLe_of_mem_kernel_prime_pow b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ ack_iterate_bound)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (ev_pow_eq i unipotentCriterion_holds u o).ge).trans (theta_structure_properties ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
variable (vanishing_of_lattice_translates : BoundedFrobeniusPrime → EffectiveBoundStatement) (hIndex2 : NumberFieldGaloisIndex) (main_step_holds : LocalAlignmentMatrices) (x : Ext S)
include vanishing_of_lattice_translates hIndex2 main_step_holds x
theorem ev_bound_transfer_all_primes {D U₀ y k η m} (s : Top.boundedSubspaceWithPrime D U₀) (hy : y ∈ project2 U₀) (R : CompatibleLAdicSystem (S.C D) k y) (i : ℚ_[3] →+* ℂ) (hi : (S.C D).Support2 k y)
    (hh : (S.C D).HasIntegralHeightBound k y η) (top : ∀ τ ∈ K R (3 ^ 2), ev R i τ ≤ m) (l : ℕ) [Fact l.Prime] (κ : ℚ_[l] →+* ℂ) :
    ∀ τ ∈ K R (l ^ 2), ev R κ τ ≤ m := fun τ hτ => by
  obtain ⟨r₀, _, r2, hundred_le_lam⟩ := x.hIgnore.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, hIgnore⟩ := x.hIgnore.2.1 D (unit_square_roots_finite_field s) r₀ r2
  obtain ⟨_, hRelation3⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, hrZeroCond, -, hRelation3⟩ := hRelation3 y k η hi hh
  obtain ⟨_, st⟩ := exists_normal_subgroup_bound coordWeight ne unipotentCriterion_holds D l
  obtain ⟨_, pl⟩ := exists_small_prime_frobenius_in_coset (vanishing_of_lattice_translates x.ar.2.1) hIndex2
  have := hi.2.1
  have hLPos := (Fact.out : l.Prime).pos
  have o : PolynomialAction (K R (l ^ 2 * (3 ^ 2 * r₀)) ⊓ (hgLe2 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (hgLe2 k)) := (kernel_open R (by positivity)).polynomialAction_inf
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, hMulLeftLe, ack_iterate_bound⟩ := st R κ _ (inf_le_left.trans (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _))) (o.stepIndex hIndex2)
  obtain ⟨k', _, o'⟩ := (o.polynomialAction_inf (kernel_open R (pow_pos hLPos j))).mono hMulLeftLe
  obtain ⟨r', r1, u⟩ := exists_inertia_bound_of_finiteDimensional hIndex2 (k ⊔ k')
  replace u := inertiaFixed_mono_dvd u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, b1, b2, first_index_card_le_two_pow_T, hNormPowBound2, -⟩ := pl k N g₁ _ a3 (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => fixing_antitone le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (fixing_antitone le_sup_right (u q O σ a b c d))
  have hStep16 := lt_prime_of_factorial_dvd w first_index_card_le_two_pow_T ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, rho_inv_mul_rho⟩ := mul_mem a1 (a2 b1)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, hIgnore, -⟩ := hIgnore p w y γ b2 (hundred_le_lam y hi.1 hy) ((mem_kernel_iff_sameValueAt (by omega) mk).1 (congruenceSubgroup_le_of_dvd ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (hNormPowBound2 ▸ mem_fixing_subgroup_iff2.1 rho_inv_mul_rho _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (hRelation3 p w (mt (fun d => (d.mul_right _).mul_left _) first_index_card_le_two_pow_T) (hNormPowBound2 ▸ mem_fixing_subgroup_iff2.1 (g₁ * g).2)) (hNormPowBound2 ▸ mk)
  have t := main_step_holds D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk hIgnore
  obtain ⟨W, -, hWidthBound, -, cube_apply_eq_zero, -⟩ := t l (by omega)
  obtain ⟨W', -, hWMem16, -, hWProp6, -⟩ := t 3 (by omega)
  refine (ack_iterate_bound g b1 τ hτ).trans ?_
  rw [← ev_pow_eq κ unipotentCriterion_holds (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 hIgnore.frob.1) one_pos), ev_pow_eq_of_conj _ hWidthBound cube_apply_eq_zero, ← ev_pow_eq_of_conj i hWMem16 hWProp6]
  exact top _ (pow_mem (congruenceSubgroup_le_of_dvd (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
omit coordWeight ne unipotentCriterion_holds vanishing_of_lattice_translates hIndex2 main_step_holds x in
theorem polynomial_growth_bound (I K a b b' c c' n : ℕ) : ∃ e : ℕ, ∀ X J d s t t' u p N N' B : ℝ, 2 ≤ X → 0 ≤ J → 0 ≤ d → 0 ≤ s + (t + (t' + u)) → 0 ≤ p →
    0 ≤ N → 0 ≤ N' → 0 ≤ B → J ≤ I → d ≤ X ^ 1 → s ≤ X ^ a → t ≤ X ^ b → t' ≤ X ^ b' → u ≤ K → p ≤ (J * d + (s + (t + (t' + u))) + 1 + 2) ^ c →
    N ≤ p ^ c' → N' ≤ p ^ c' → B ≤ (2 * (N * N')) ^ n → p * B ≤ X ^ e :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (pow_le_pow_mul5 (add_le_pow_succ_add x (add_le_pow_succ_add x (add_le_pow_succ_add x (mul_le_pow_add7 x (J.trans (natCast_le_pow_self3 x I)) d) (add_le_pow_succ_add x s (add_le_pow_succ_add x t (add_le_pow_succ_add x t' (u.trans (natCast_le_pow_self3 x K))))))
      (one_le_two.trans x')) x') c)
    mul_le_pow_add7 x p (B.trans (pow_le_pow_mul5 (mul_le_pow_add7 x x' (mul_le_pow_add7 x (N.trans (pow_le_pow_mul5 p c')) (N'.trans (pow_le_pow_mul5 p c')))) n))⟩
theorem tor (a2 : Siegel2.F.GaloisTransitivity) (log : GeometricPointStabilizers.LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (main_of_bounds : CentralizerSeparabilityBound) (mk : CompatibleSystemsExist) (size2 : LogarithmExistence) (sum_product_of_injective_placement : CoordinateDenominatorBound) (hSurj12 : poincareSeriesConvergence) (conditional_inputs_of_aux_inputs : LadicLieAlgebraProperties S)
    (gen : PrimeToPTorsionGeneration S) : ConditionalRationalTorsionBound S := fun D U₀ s => by
  obtain ⟨r₀, _, r2, hundred_le_lam⟩ := x.hIgnore.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, hIgnore⟩ := x.hIgnore.2.1 D (unit_square_roots_finite_field s) r₀ r2
  obtain ⟨c₀, hC0Spec⟩ := x.ar.2.2.1 D
  obtain ⟨c₁, hRelation3⟩ := x.ar.2.2.2.1 D
  obtain ⟨_, id⟩ := main_of_bounds D
  obtain ⟨_, hSurj12⟩ := hSurj12 D
  obtain ⟨a, st⟩ := exists_normal_subgroup_bound coordWeight ne unipotentCriterion_holds D 3
  obtain ⟨b, hBSpec⟩ := x_of_ground_relation_and_m x.hIgnore.2.2.2.2.2 (unit_square_roots_finite_field s)
  obtain ⟨cp, pl⟩ := exists_small_good_prime (vanishing_of_lattice_translates x.ar.2.1) hIndex2
  obtain ⟨i⟩ := (sum_product_of_injective_placement 3).1
  have hZetaMem := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := binaryEquiv F
  obtain ⟨r', r1, u'⟩ := exists_inertia_bound_of_finiteDimensional hIndex2 F
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  refine (polynomial_growth_bound (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀ (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c'
    (D.n ^ 2)).imp fun e h y hy k η hi' hh' p₀ => ?_
  obtain ⟨k₀, _, hDisc, hi, hh, hDegBound⟩ := hC0Spec y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have hFirst := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) hDisc
  generalize hX : finrank ℚ k + η + 2 = X at hDegBound ⊢
  have hTwoLeX : 2 ≤ X := by linarith
  have hSumLe : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 hFirst]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := hBSpec R _ _ hi hh M0 hSumLe ((natCast_le_pow_self3 hTwoLeX _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, hrZeroCond, hPowLe45, hRelation3⟩ := hRelation3 y k₀ _ hi hh
  have o : PolynomialAction (K R (3 ^ 2 * r₀) ⊓ (hgLe2 F).subgroupOf (hgLe2 k₀)) := (kernel_open R M0).polynomialAction_inf ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, hMulLeftLe, ack_iterate_bound, hGen15⟩ := st R i.j _ (inf_le_left.trans (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _))) (o.stepIndex hIndex2)
  have hDiscPos := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, b1, b2, first_index_card_le_two_pow_T, first_size_le_two_pow_T, hNormPowBound2, hFirstBound⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.polynomialAction_inf (kernel_open R (pow_pos three_pos j))).mono ack_iterate_bound) (inertiaFixed_mono_dvd (hIndex2 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      ack_iterate_bound ⟨⟨congruenceSubgroup_le_of_dvd (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        congruenceSubgroup_le_of_dvd (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have hStep16 := lt_prime_of_factorial_dvd w first_index_card_le_two_pow_T ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, rho_inv_mul_rho⟩ := mul_mem a1 (a2' b1)
  replace hGen15 := hGen15 g b1
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, hIgnore, -, ce, -⟩ := hIgnore p w y γ b2 (hundred_le_lam y hi.1 hy) ((mem_kernel_iff_sameValueAt (by omega) mk).1 (congruenceSubgroup_le_of_dvd (dvd_mul_left _ _) m1))
    (by omega) (hNormPowBound2 ▸ mem_fixing_subgroup_iff2.1 rho_inv_mul_rho _ hZetaMem) (hRelation3 p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) first_index_card_le_two_pow_T) (hNormPowBound2 ▸ mem_fixing_subgroup_iff2.1 σ.2)) (hNormPowBound2 ▸ mk)
  obtain ⟨θ, e1, e2, e3, ⟨n, n1, j', iSup_fin_two_eq_max⟩, n', sampleDegrees, hPeriod, hPeriodAux⟩ := ce x.ar.1
  obtain ⟨frobElement, -, g1, g2, ⟨_, -, hFrobFix⟩, -⟩ := hIgnore.frob
  have hFixed : realMatrix δ *ᵥ z = z := realSpan_le_iff (W := (realMatrix δ).mulVecLin.eqLocus .id).2 (fun a h => (realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (g2 a h))) hIgnore.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (realMatrix θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (map_mem_adjoin (Rat.castHom ℝ) e1) ((PadicLevelBounds.AdelicCongruence.isHom_intMatrixToReal (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) hFixed)).symm
  obtain ⟨sep, -⟩ := id z hIgnore.tor.1.1 θ n n' (p ^ j') e3.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((hScalarAction D).1 𝔱 δ (Submodule.ext fun b =>
      mem_centralizer_iff2.trans (hIgnore.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 hFrobFix.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) iSup_fin_two_eq_max hPeriod hPeriodAux
  obtain ⟨β, 𝒮, hBetaPos, hBetaLower, hBetaBound, hBetaAux⟩ := small a2 w.hp.1 (mem_periods_of_mem_domain hIgnore.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (realMatrix θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((PadicLevelBounds.AdelicCongruence.isHom_intMatrixToReal (Rat.castHom ℝ) e3.1).killingMatrix2 (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ iSup_fin_two_eq_max.2.1.isUnit.map _)))) sep iSup_fin_two_eq_max hPeriod hPeriodAux
  refine ⟨p, β, 𝒮, w.hp.1, first_size_le_two_pow_T, hBetaPos, ?_, hBetaBound, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hFirstBound
    refine h X _ _ _ _ _ _ _ _ _ _ hTwoLeX (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (hPowLe45.trans (pow_le_pow_mul5 hSumLe c₁))
      (Real.log_le_self (by positivity)) hFirstBound (by exact_mod_cast n1) (by exact_mod_cast sampleDegrees) hBetaLower
    exact_mod_cast hMulLeftLe.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (kernel_index_le R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (hIndex2 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := main_step_holds D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk hIgnore
  obtain ⟨W, -, hWidthBound, -, cube_apply_eq_zero, -⟩ := t l lp
  obtain ⟨W', -, hWMem16, -, hWProp6, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, hInitialBound, hValBound, v6⟩ := hBetaAux l P W lp hWidthBound.1.1 hWidthBound.2.1 hWidthBound.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (kernel_index_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := exists_pow_adjoin_ad_equiv size2 P log h
  rw [← pow_mul, ← pow_mul] at complement_mul_add theta_structure_properties
  replace complement_mul_add := mem_adjoin_trans (v6 _ (pow_mem (map_mem_adjoin (Rat.castHom ℂ) e2) _) _ (semiconjBy_pow_map P.j cube_apply_eq_zero (m * m'))) complement_mul_add
  have hApprox := spectrumCard_ad_le_of_ev_bound size2 P (ev_bound_transfer_all_primes coordWeight ne unipotentCriterion_holds vanishing_of_lattice_translates hIndex2 main_step_holds x s hy R i.j hi hh hGen15 l P.j)
  rw [← ev_pow_eq i.j unipotentCriterion_holds (congruenceSubgroup_le_of_dvd (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 frobElement) (mul_pos o o')), ev_pow_eq_of_conj _ hWMem16 hWProp6, ← ev_pow_eq_of_conj P.j hWidthBound cube_apply_eq_zero] at hApprox
  rw [← (conditional_inputs_of_aux_inputs D y k₀ l P hi).2.2 k hDisc inferInstance] at cartanForm_map_one hApprox
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := hSurj12 y hi.1
  obtain ⟨hu, hGen, -⟩ := conditional_inputs_of_aux_inputs D y k l P hi'
  obtain ⟨hAdjoint, hKAddTwo, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨hResult, hTrace, topGram, hFinal⟩ := exists_subalgebra_in_adjoin_ad hu hGen rfl hAdjoint hKAddTwo s1 s2 cartanForm_map_one (v1.of_dist_le2 complement_mul_add) fun b q => (hApprox b q).trans (spectrum_ncard_adjoin_le theta_structure_properties)
  exact ⟨ε, ⟨v2, v3, hResult, hTrace, topGram, fun s q => hValBound _ (mem_adjoin_trans complement_mul_add (hFinal s q))⟩, hInitialBound⟩
theorem top_result_of_auxiliary_inputs (a2 : Siegel2.F.GaloisTransitivity) (log : GeometricPointStabilizers.LogarithmExistence) (hScalarAction : CentralIdempotentDecomposition) (main_of_bounds : CentralizerSeparabilityBound) (mk : CompatibleSystemsExist) (w : WeylCompleteReducibility) (r : TraceFormReductiveCriterionAlgClosed) (fx : UniformConjugationBound) (size2 : LogarithmExistence) (pr : ChainPropagationBound)
    (lc : jacobsonEtaleLiftsUnderLocalization) (pl : CoordinateDenominatorBound) (hSurj12 : poincareSeriesConvergence) (re : NormalizerConjugation) (sp : ModPSpanWitness) (hFlatRep : GaloisTransportOfRealizations) (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (powAct : GaloisTransportOfLieDomains) (hFixed7 : GaloisTransportOfHomomorphisms) (t1 : StabilizerFixesCentralizerModLevel) (en : Top.boundedAffineSubspaceLift)
    (s0 : LinearGroup.SiegelModelExists) (hrZeroCond : factorial_power_intertwined_mod_subgroup S) (rk : GeometricPointStabilizers.LAdicLieSpanContains S) (hExtStab : E.uniformPeriodWitnessBound S) (a : modelDescentFromInputs S) (b : ladicLieAlgebraFromInputs S) (g : TorsionGenerationReduction S) (f : primitiveElementBoundFromInputs S) (c : ValuationCenterFromZeroFree S)
    (l : GradedFamilyReduction S) (e : kernelLevelFromProductAndThetaBounds S) : Top.DomainConstantBound S :=
  have a := a w pr hFlatRep hAuxInput13
  have b := b size2 powAct hFixed7 t1 hAuxInput13 en hrZeroCond
  have g := g w r fx size2 pl hSurj12 re sp hFlatRep s0 x.hIgnore.2.2.2.1 rk a b
  have t := tor coordWeight ne unipotentCriterion_holds vanishing_of_lattice_translates hIndex2 main_step_holds x a2 log hScalarAction main_of_bounds mk size2 pl hSurj12 b g
  e hSurj12 hExtStab (c pl hSurj12 t) (l pl hSurj12 re sp lc hAuxInput13 hExtStab a g t (f w pl g t))

end PureShimura2.BinaryPolynomial2.shift_invariant_of_le
