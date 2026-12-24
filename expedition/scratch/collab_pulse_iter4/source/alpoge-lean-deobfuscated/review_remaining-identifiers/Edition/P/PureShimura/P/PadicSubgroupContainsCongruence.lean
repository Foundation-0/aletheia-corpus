/- Reading edition
Shows a closed p-adic subgroup containing the unipotent one-parameter groups of a
Steinberg-type triple, and closed under contracting limits, contains a principal
congruence subgroup and has dense rational points.
-/

import P.PureShimura.P.PadicUnipotentOneParameterGroups

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.M
open Matrix Filter Topology PureShimura2.L PureShimura2.E PureShimura2.E.TorsionApproximation

theorem equivariant_of_uniformResidues {D : Datum2} {r M : ℕ} {τ : SquareMatrix D.n ℚ} (h : τ ∈ UniformResiduesBelowDepth D r M) : D.EquivariantBasisChanges D τ := h.2.1.elim fun _ d =>
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h.1⟩
def IsTranslationBound {V : Type} [AddCommGroup V] (b : V → V → V) (Z : Fin 3 → Fin 3 → V) : Prop := ∀ i j, i ≠ j →
  b (Z i j) (b (Z i j) (Z j i)) = -(Z i j + Z i j) ∧ ∀ k, k ≠ i → k ≠ j → b (Z i j) (Z j k) = Z i k ∧ b (Z i j) (Z i k) = 0 ∧ b (Z i j) (Z k j) = 0
structure hBetaLe5 (D : Datum2) {K : Type} [Field K] (Z : Fin 3 → Fin 3 → Vec2 D.n K) : Prop where
  rel : IsTranslationBound (ad D.L K · *ᵥ ·) Z
  all : ∀ W : Submodule K (Vec2 D.n K), Z 0 1 ∈ W → (∀ b, ∀ w ∈ W, ad D.L K b *ᵥ w ∈ W) → W = ⊤
theorem hBetaLe5.empty2 {D : Datum2} {K : Type} [Field K] [CharZero K] {Z : Fin 3 → Fin 3 → Vec2 D.n K} (h : hBetaLe5 D Z) {i j} (d : i ≠ j) :
    IsNilpotent (ad D.L K (Z i j)) := isNilpotent_ad_of_nonzero_weight (h := ad D.L K (Z i j) *ᵥ Z j i) two_ne_zero (mem_eigenspace_iff3.2 (by
  rw [ad_mul_vec_antisymm, show ad D.L K (Z i j) *ᵥ _ = _ from (h.rel i j d).1, neg_neg, Int.cast_ofNat, two_smul]))
theorem closed_subgroup_contains_congruence_and_dense (tau : KernelSquareTorsionApproximation) (derivation_kernel_of_local_constancy : DerivationKernelCondition) (D : Datum2) (r : ℕ) [hr : Fact r.Prime] {Z} (S : Subgroup (GL (Fin D.n) ℚ_[r])) (sp : W.isIrreducibleDatum D)
    (hPowLe45 : 3 < r) (mulVec_eq_zero_of_det_ne_zero : hBetaLe5 D Z) (cl : IsClosed (S : Set (GL (Fin D.n) ℚ_[r]))) (h1 : ∀ i j (d : i ≠ j) t, unipotent (mulVec_eq_zero_of_det_ne_zero.empty2 d) t ∈ S)
    (h2 : ∀ s ∈ S, ∀ Y (n : IsNilpotent (ad D.L _ Y)), Tendsto (fun m : ℕ => s ^ m * unipotent n 1 * (s ^ m)⁻¹) atTop (𝓝 1) → unipotent n 1 ∈ S) :
    (∃ j, ∀ γ ∈ D.level2 (3 * r ^ j), ∃ g ∈ S, g.1 = toPadicSquareMatrix (queryKey γ)) ∧ W.FrameworkConditions D ⊆ closure (W.realSquareMatrix '' {α ∈ UniformResiduesBelowDepth D r 3 | ∃ g ∈ S, g.1 = toPadicSquareMatrix α}) := by
  have e2 := (mulVec_eq_zero_of_det_ne_zero.rel 0 1 (by decide)).1
  have f2 := (mulVec_eq_zero_of_det_ne_zero.rel 1 0 (by decide)).1
  simp only [← two_smul ℚ_[r]] at e2 f2
  have hh := (ad_bracket_eq_commutator (L := D.L) (Z 0 1) (Z 1 0)).symm
  rw [ad_mul_vec_antisymm (Z 1 0) (Z 0 1), mulVec_neg, ← ad_mul_vec_antisymm] at f2
  generalize ad D.L ℚ_[r] (Z 0 1) *ᵥ Z 1 0 = h at e2 f2 hh
  rw [ad_mul_vec_antisymm, neg_inj] at e2
  obtain ⟨t, hA⟩ := (nilpotent_exp_identities_proof ℚ_[r] D.n _ _ _ (mulVec_eq_zero_of_det_ne_zero.empty2 (by decide)) (mulVec_eq_zero_of_det_ne_zero.empty2 (by decide)) hh).2 (by rw [← ad_bracket_eq_commutator, e2, ad_smul]) (by rw [← ad_bracket_eq_commutator, f2, ad_neg, ad_smul])
  have hEigenMem : Z 0 1 ∈ LaurentPoly (ad D.L _ h) 2 := mem_eigenspace_iff3.2 (by simpa using e2)
  have ex : ∀ u : ℚ_[r], u ≠ 0 → ∃ s ∈ S, harm D.L s.1 ∧ ∀ k, ∀ w ∈ LaurentPoly (ad D.L _ h) k, s.1 *ᵥ w = u ^ k • w := fun u u0 => by
    have a := h1 0 1 (by decide)
    have b := h1 1 0 (by decide)
    obtain ⟨s, s1, s2⟩ := exists_aut_scaling_eigenspaces t u0
    have key : ∀ g : SquareMatrix D.n ℚ_[r], (∀ k, ∀ w ∈ LaurentPoly (ad D.L _ h) k, g *ᵥ w = u ^ k • w) →
        harm D.L g ∧ ∀ k, ∀ w ∈ LaurentPoly (ad D.L _ h) k, g *ᵥ w = u ^ k • w := fun g e =>
      ⟨(matrix_ext_of_eigenspaces_top t fun k w m => (s2 k w m).trans (e k w m).symm : s = g) ▸ s1, e⟩
    exact ⟨_, mul_mem (mul_mem (mul_mem (a u) (b (-u⁻¹))) (a u)) (mul_mem (mul_mem (a (-1)) (b 1)) (a (-1))), key _ fun k w m => by
      simpa only [Units.val_mul, unipotent, adExp, ad_smul, neg_one_smul, one_smul, ad_neg] using hA u k w u0 (mem_eigenspace_iff3.1 m)⟩
  have hPowSmul : ∀ {s : SquareMatrix D.n ℚ_[r]} {u : ℚ_[r]} {w}, s *ᵥ w = u • w → ∀ i : ℕ, s ^ i *ᵥ w = u ^ i • w := fun {s u w} e i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ s, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
  have hN : ∀ Y ∈ {Y | ∃ m ≠ 0, Y ∈ LaurentPoly (ad D.L _ h) m}, IsNilpotent (ad D.L _ Y) ∧
      ∀ c : ℚ_[r], adExp D (c • Y) ∈ S.toSubmonoid.map (Units.coeHom _) := fun Y ⟨m, m0, w⟩ => ⟨isNilpotent_ad_of_nonzero_weight m0 w, fun c => by
    have n := isNilpotent_ad_smul (isNilpotent_ad_of_nonzero_weight m0 w) c
    obtain ⟨s, s0, s1, s2⟩ := ex (r ^ m) (zpow_ne_zero _ relativeMass)
    refine ⟨unipotent n 1, h2 s s0 _ n ((continuous_unipotentGL_and_zero n).2 ▸ (((continuous_unipotentGL_and_zero n).1.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := ((r : ℚ_[r]) ^ m) ^ m) (by
        rw [← _root_.zpow_mul, norm_zpow]; exact zpow_lt_one₀ hrZeroCond trace_duality_and_real_span (mul_self_pos.2 m0)))).congr fun i =>
          eq_mul_inv_of_mul_eq (Units.ext (mul_exp_eq_exp_mul_of_intertwine2 ?_ (isNilpotent_ad_smul n 1) (isNilpotent_ad_smul n _)).symm)), congrArg (adExp D) (one_smul _ _)⟩
    rw [one_smul, ← hPowSmul (s2 m _ (Submodule.smul_mem _ c w)), Units.val_pow_eq_pow_val]
    exact isAut_pow s1 i _⟩
  obtain ⟨ε, e0, hEpsBound⟩ := exists_finite_valuation_conditions D r _ _ hN (eq_top_of_contains_nonzero_weights t hEigenMem mulVec_eq_zero_of_det_ne_zero.all)
  have hClosureSub : ∀ g, Lie.isAutomorphismMatrix D.L g → FormAlgebra ε g 1 → ∃ u ∈ S, u.1 = g := fun g hLieMem d => ⟨hLieMem.1.unit, cl.closure_subset
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (hEpsBound g hLieMem d)), rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ γ ∈ D.level2 (3 * r ^ j), ∃ g ∈ S, g.1 = toPadicSquareMatrix (queryKey γ) := (eventually_norm_pow_mul_lt (l := r) 1 e0).exists.imp fun j d γ m => by
    obtain ⟨b, c⟩ := ((canonical_heights_holds3 D _).1 γ).1 m
    rw [show toPadicSquareMatrix (queryKey γ) = hgZero2 ℚ_[r] γ from LevelThreeApproximation.ratCast_intCast_eq_cast γ]
    refine hClosureSub _ ⟨IsUnit.of_mul_eq_one _ (cast_integral_matrix_inv_products γ).1, cast_matrix_intertwines_ad b⟩ fun p q => lt_of_le_of_lt ?_ d
    obtain ⟨k, e⟩ := c p q
    rw [show (hgZero2 ℚ_[r] γ - 1) p q = (r : ℚ_[r]) ^ j * (3 * k : ℤ) from
      (congrFun₂ ((map_sub (Int.castRingHom ℚ_[r]).mapMatrix γ.1 1).trans (by rw [map_one]; rfl)) p q).symm.trans
        ((congrArg Int.cast e).trans (by push_cast; ring)), norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (Padic.norm_int_le_one _) (by positivity)
  refine ⟨⟨j, hj⟩, ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := ex r relativeMass
  obtain ⟨a, c1, hEigen⟩ := reg2 (K := ℚ_[r]) D.mem h
  obtain ⟨τ, hTauMem, i, v, v', i0, fx, mollify, hTauAux10, coordWeight, hValBound, e1, cm⟩ := tau D r 3 s.1 a three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 hPowLe45.ne)
    ⟨s.isUnit, s1⟩ c1 (fun b m => ⟨(hEigen b m).1.elim fun k e => by simpa using s2 0 b (mem_eigen_zero_of_pow_mulVec_zero t k e), (hEigen b m).2⟩) _ (lt_min e0 one_pos)
  obtain ⟨v, mv, rfl⟩ := hClosureSub v mollify fun p q => (coordWeight p q).trans_le (min_le_left _ _)
  obtain ⟨-, -, hTorsion, -⟩ := exists_inverse_norm_le_one ((norm_lt_iff_entries one_pos).2 fun p q => (hValBound p q).trans_le (min_le_right _ _))
  obtain ⟨v', hVPrimeMem, rfl⟩ := hClosureSub v' hTauAux10 fun p q => (hValBound p q).trans_le (min_le_left _ _)
  replace e1 : (v * (s ^ i * v') * v⁻¹).1 = toPadicSquareMatrix τ := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, e1, mul_assoc]; rfl
  refine (derivation_kernel_of_local_constancy D (3 * r ^ j) τ sp (mul_pos three_pos (pow_pos hr.1.pos j)) (equivariant_of_uniformResidues hTauMem) fx fun fin => ?_).trans
    (closure_mono (Set.image_mono fun α m => ?_))
  · obtain ⟨N, hNPos, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
    have : (v * (s ^ i * v') * v⁻¹) ^ N = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, e1]
      exact (map_pow (Rat.castHom ℚ_[r]).mapMatrix τ N).symm.trans (by rw [e, map_one]; rfl))
    have c : Commute (s ^ i) v' := Commute.pow_left (Units.ext cm) i
    rw [conj_pow, conj_eq_one_iff, c.eq, c.symm.mul_pow, ← pow_mul] at this
    have k : v'.1 ^ N * s.1 ^ (i * N) = 1 := congrArg Units.val this
    have z : ‖(of fun p _ => Z 0 1 p : SquareMatrix D.n ℚ_[r])‖ ≤ ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ * ‖(of fun p _ => Z 0 1 p : SquareMatrix D.n ℚ_[r])‖ := by
      rw [← norm_smul, ← show s.1 ^ (i * N) * of (fun p _ => Z 0 1 p) = ((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N) • of fun p _ => Z 0 1 p from
        Matrix.ext fun p _ => congrFun (hPowSmul (s2 2 _ hEigenMem) (i * N)) p]
      refine (congrArg norm (by rw [← mul_assoc, k, one_mul])).trans_le (norm_mul_le_of_norm_le_one (g := v'.1 ^ N) ?_ _)
      exact (norm_pow_le' _ hNPos).trans (pow_le_one₀ (norm_nonneg _) hTorsion)
    have l1 : ‖((r : ℚ_[r]) ^ (2 : ℤ)) ^ (i * N)‖ < 1 := by
      rw [norm_pow, norm_zpow]; exact pow_lt_one₀ (by positivity) (zpow_lt_one₀ hrZeroCond trace_duality_and_real_span two_pos) (mul_pos i0 hNPos).ne'
    have z0 : (of fun p _ => Z 0 1 p : SquareMatrix D.n ℚ_[r]) = 0 := norm_le_zero_iff.1 (by_contra fun n => by nlinarith)
    have := mulVec_eq_zero_of_det_ne_zero.all ⊥ (_root_.funext fun p => congrFun₂ z0 p p) fun b w m => by rw [show w = 0 from m, mulVec_zero]; rfl
    exact sp.1 (_root_.funext fun p => absurd (congrFun (this.ge (x := 1) trivial) p) one_ne_zero)
  obtain ⟨⟨β, b, e⟩, g, c, d⟩ := (Submonoid.closure_le (S := (modular_uniform_below_budget r D 3 ⊓ S.toSubmonoid.map (Units.coeHom _)).comap (ratMatrixCastHom ℚ_[r]))).2 (by
    rintro _ (rfl | ⟨γ, g, rfl⟩)
    · exact ⟨⟨_, hTauMem, rfl⟩, _, S.mul_mem (S.mul_mem mv (S.mul_mem (S.pow_mem s0 i) hVPrimeMem)) (S.inv_mem mv), e1⟩
    · exact ⟨⟨_, intCast_mem_residues_of_congruence hr.1.pos (roundedWeight_le_scaled (dvd_mul_right 3 _) g), rfl⟩, hj γ g⟩) m
  exact ⟨Matrix.map_injective (Rat.cast_injective (α := ℚ_[r])) e ▸ b, g, c, d⟩

end PureShimura2.SubdataAndModularForms.M
