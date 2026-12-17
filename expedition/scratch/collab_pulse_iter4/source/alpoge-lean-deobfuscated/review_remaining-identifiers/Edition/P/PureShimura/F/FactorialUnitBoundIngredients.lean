/- Reading edition
Proves a sequence of explicit constant bounds for algebraic ingredients over local rings
where a factorial is invertible, deriving each from earlier unit bounds and admissibility.
-/

import P.SpecialPoints.F.FactorialUnitThresholds
import P.PureShimura.I.IntegralityOfUpperUnipotentEntries
import P.PureShimura.L.LocalFieldDecompositionAssembly
import P.PureShimura.T.TorusConjugationIntegralSubmonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.wittVariables : HoldsAt (AuxiliaryBounds · 3) HyperbolicityFromHeightBounds rfl := fun n l H σ R₀ hR sz => ⟨_, PureShimuraBounds2.FiniteGrowthAlgebra.killingDet_add_three_le σ sz (PureShimuraBounds2.FiniteGrowthAlgebra.ninety_nine_le_of_large hR), Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.hRelation3 le_rfl ok.scaleParameter
  have γ' := σ.hRelation3 le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (unipotent_map_subtype A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.change_support_weight_bound hS nd hs ((γ.unipotentRadical_eq_closure hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => mapMatrix_root _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.change_support_weight_bound hS nd hs (γ'.product_mem_and_invertible hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.rel : HoldsAt (AuxiliaryBounds · 3) BoundedSeminormKernelGenerators rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, c0, c1, c2⟩ := exists_cartan_unit_bound σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.scaleParameter
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨K_eq_G_top γ'.two, fun g h => ⟨γ'.mem_lieAut_of_mem_G h, G_entries_mem γ.two h, (γ'.G_le_units h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.root_mul_root hi, (σ.of_equiv2 i).imp fun _ a => a.1, fun ν u a => torusElt_mul_rootElt ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.mul_eq_smul_one_of_reverse hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (unipotent_map_subtype A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, mapMatrix_root _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.coordStepRel_spec hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.one2 γ'.toTaggedIndex (γ'.coordStepRel_spec d)⟩
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.smulIntCast : HoldsAt (AuxiliaryBounds · 4) FrobeniusProjectiveFiltration rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, c0, -, c2⟩ := exists_cartan_unit_bound σ sz hT.1
  obtain ⟨V, v0, hV⟩ := σ.exists_basis_of_localPowers
  have finiteness_branch_of_auxiliary_results := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, PureShimuraBounds2.FiniteGrowthAlgebra.det_scaled_bound σ sz hT.1 ‹_› hV, c0.trans_le finiteness_branch_of_auxiliary_results, fun _ R _ A ok => ?_⟩
  have γ := c2 _ finiteness_branch_of_auxiliary_results _ ok.scaleParameter
  have γ' := c2 _ finiteness_branch_of_auxiliary_results _ ok.unit'
  refine ⟨fun g hg => G_induction (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((K_eq_G_top γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, hNewTCondition⟩ := T_le_units b
    refine ⟨t, b, _, mul_mem (rootElt_mem_U (Ψ := Set.univ) hi trivial (mul_mem (G_entries_mem γ.two (T_le_G (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, torus_mul_rootElt t1, mul_assoc, mul_assoc, ← mul_assoc t', hNewTCondition, one_mul]
  obtain ⟨t, h, rfl⟩ := (torus_map_subtype A).ge ht
  refine (unipotent_map_subtype A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := exists_diagonal_of_mem_T ha
    obtain ⟨b, rfl⟩ := exists_diagonal_of_mem_T hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [tensorPow_pow, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← tensorPow_zsmul, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.scale2 ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← tensorPow_add]; exact mul_mem c d)
      (by simp [WeightedLieData.scale2]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [tensorPow_zsmul]; exact γ.torusElt_mem_U_of_roots (Ψ := Set.univ) d trivial trivial _
end PureShimura2.FiniteGrowthAlgebra
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.hundred_le_lam : HoldsAt (AuxiliaryBounds · 3) boundedCommonFieldExtension rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, c0, c1⟩ := exists_factorial_unit_bound σ sz hT.1
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ R _ ok ν g h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  exact ⟨⟨γ.hundred_le_lam h.2 h.1.exists_right_inv.choose_spec (fun _ _ a => (a trivial).elim) fun _ _ a => (a trivial).elim,
    fun ⟨u, a, u', b, m, c, d, e⟩ => d ▸ γ.hCardT a b c.1 e⟩, fun _ => γ.bigCell_decomposition_of_unit_lead δ⟩
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.isAut_unipotent_real : HoldsAt (AuxiliaryBounds · 7) domainAutomorphismProperties rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c1, _, c0, h1⟩ := exists_factorial_unit_bound σ sz hT.1
  obtain ⟨c2, _, h2⟩ := exists_control_unit_bound σ sz hT.1
  have := σ.finite_admissible.to_subtype
  choose D D' hD using fun w : {w | IsAdmissibleWeightPerm H w} => exists_integral_matched_pair σ sz hT.1 w.2
  obtain ⟨c, e0, e1, e2, e3⟩ : ∃ c, c ≤ AuxiliaryBounds R₀ 7 ∧ c1 ≤ c ∧ c2 ≤ c ∧ AuxiliaryBounds R₀ 6 ≤ c :=
    ⟨AuxiliaryBounds R₀ 6, by omega, by omega, by omega, le_rfl⟩
  refine ⟨c, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun _ => ⟨((Set.toFinite {w : {w | IsAdmissibleWeightPerm H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : SquareMatrix n k, MatchedBasic H w.1 g g'}).image fun w => D w c e3).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c e3 a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [smulIntCast, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : SquareMatrix n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = smulIntCast r d * k := fun d k => by
    rw [smulIntCast, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, K_eq_G_top γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c e3 a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.mem_lieAut_of_mem_G b).1, s.hm.mul (γ.mem_lieAut_of_mem_G b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, hWidthBound, s, s', s1, s2⟩ := (γ.map φ).exists_weyl_representative_of_homogeneous (δ.map φ) (h2 c e2 _ u) (homRep_map φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, hWidthBound⟩ c e3 ⟨_, _, u, _, _, s1⟩ R r hr
  have k1_2 := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.inv2 t.inv).mul h.2) (SecondAuxIndex.mul_inv_pair (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (MatchedBasic.model_hom_ext_of_projection (δ.map φ) hWidthBound.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, hWidthBound⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, k1_2, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', b1, b2, -⟩ := γ.G_le_units b
  have k2 := mul_mem k1_2 b1
  rw [mul_assoc, mul_assoc, b2, mul_one] at k2
  have hLower8 := (γ.map φ).weight_perm_mem_weyl (δ.map φ) (map_mem_group φ γ.two k2) (monomial_map φ ((t.mon.inv2 t.inv).mul (hD _ c e3 a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.weyl_eq_one_of_preserves_positive (SecondAuxIndex.ones_coweight_regular σ) hLower8 fun z p =>
    ⟨(σ.weyl_preserves_weights_and_lattice hLower8).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (hWidthBound.2.2 _)))⟩) y)
  rfl
end PureShimura2.FiniteGrowthAlgebra
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.bruhat_factorization : HoldsAt (AuxiliaryBounds · 4) BruhatDecomposition rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  classical
  obtain ⟨c, _, hc⟩ := exists_strong_unit_bound σ sz hT.1
  refine ⟨c + n ^ n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.bruhat_factorization (ones_coweight_regular σ) (ones_coweight_regular σ) hg
    exact ⟨u, a, s, weylRepresentativeSet.N γ.toTaggedIndex b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.mem_goodSet_of_mem_N a
    obtain ⟨b1, _, b2, -⟩ := γ.mem_goodSet_of_mem_N b
    exact γ.target_matches (isHomogeneous_of_mem γ.toTaggedIndex a1) (by simpa only [map_zero] using a2.isActiveSlot 0) b1 b2 p q e
  · obtain ⟨r, r1, r2⟩ := γ.exists_finite_coset_reps (Λ := Λ) (hc _ (by omega) _ ok.scaleParameter).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact weylRepresentativeSet.N γ.toTaggedIndex (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.mem_goodSet_of_mem_N hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.exists_decomp4 : HoldsAt (AuxiliaryBounds · 4) IwasawaDecomposition rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, hc⟩ := exists_strong_unit_bound σ sz hT.1
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.scaleParameter
  exact ⟨γ'.int hg, γ'.exists_decomp4 (ones_coweight_regular σ) hg⟩
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.boxTensor_statement : HoldsAt (AuxiliaryBounds · 4) TwistedCentralizerDenominatorBound rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, hc⟩ := exists_strong_unit_bound σ sz hT.1
  obtain ⟨c1, _, h1⟩ : ∃ c1 ≤ n, ∀ a, (H.wt a ⬝ᵥ 1).natAbs ≤ c1 := ⟨n, le_rfl, fun a => (PureShimuraBounds2.FiniteGrowthAlgebra.height_bound3 σ a).1.le⟩
  refine ⟨c + c1 + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.scaleParameter
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, k1_2, a3, rfl⟩ := γ'.exists_decomp4 (ones_coweight_regular σ) hg
  obtain ⟨t', b1, b2⟩ := T_le_units a2
  obtain ⟨u1, first_index_card_le_two_pow_T, hDegBound27⟩ := torus_mul_unipotent_eq b1 a1
  obtain ⟨v, hFactor32, hMulMem20⟩ := exists_inv_mem γ first_index_card_le_two_pow_T
  obtain ⟨k', hKPrimeMem, hKPrimeRelation⟩ := G_le_units γ a3
  obtain ⟨conjugatedU, c2, finiteness_branch_of_auxiliary_results⟩ := torus_mul_unipotent_eq hη first_index_card_le_two_pow_T
  have e1 : t' * (u * t * k1_2) = u1 * k1_2 := by rw [← mul_assoc, ← mul_assoc, hDegBound27, mul_assoc u1, mul_eq_one_comm.1 b2, mul_one]
  have e2 : v * conjugatedU * η = k1_2 * k * k' := by
    rw [mul_assoc, ← finiteness_branch_of_auxiliary_results, ← mul_one u1, ← hKPrimeRelation, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, torus_commute hη b1, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 hMulMem20, one_mul]
  obtain ⟨z, hzMem, hzSpec⟩ := exists_inv_mem γ (γ'.upper_torus_integral_split (mul_mem hFactor32 c2) hη (e2 ▸ G_entries_mem γ'.two (mul_mem (mul_mem a3 hk) hKPrimeMem))).1
  obtain ⟨e, -, rfl⟩ := mem_torus_iff.1 hη
  have p1 := γ'.conj_tensorPow_mem hd h hFactor32 hzMem (by
    rw [← mul_one (z * v * _), ← hMulMem20, ← mul_assoc, mul_assoc _ _ u1, finiteness_branch_of_auxiliary_results, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 hzSpec, one_mul])
  obtain ⟨v', p2, hStep16⟩ := exists_inv_mem γ p1
  have pi := tensorPow_mul_neg (H := H) 1 δ
  have e3 : H.scale2 1 δ * t' * (u * t * k1_2) = v' * H.scale2 1 δ * k1_2 := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.scale2 1 δ * u1), ← mul_eq_one_comm.1 hStep16, mul_assoc v', mul_assoc _ (H.scale2 (-1) δ),
      ← mul_assoc (H.scale2 (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 hMulMem20, mul_one]
  have q : ∀ {A B : SquareMatrix n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.scale2 ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := mul_apply_mem (mul_apply_mem (G_entries_mem γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.scale2 ν δ) fun s t => by
      rw [Matrix.smul_apply, WeightedLieData.scale2, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact uniformizer_zpow_mem hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (G_entries_mem γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (torusElt_mem_torus2 1 δ) b1, fun i j => ?_⟩
  rw [e3, inv_eq_right_inv (mul_inv_pair (mul_inv_pair (mul_eq_one_comm.1 hStep16) pi) hKPrimeRelation), ← mul_assoc k']
  exact ⟨q 1 h1 (upper_le_G p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) hKPrimeMem (upper_le_G p1) i j⟩
end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
open IsLocalRing
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.exists_factorial_admissible_bound {n l : ℕ} {H : WeightedLieData n l} (σ : Std H) {R₀ : ℕ} (hR : PureShimuraBounds2.ScaleAtLeast65536 R₀) (sz : Sc R₀ H.L) : ∃ c₀ ≤ 2 * AuxiliaryBounds R₀ 3, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → AdmissibleRing H R ∧ ∀ Λ, leviDecompProperty H R Λ := by
  obtain ⟨c1, _, h1⟩ := exists_strong_unit_bound σ sz (PureShimuraBounds2.FiniteGrowthAlgebra.ninety_nine_le_of_large hR)
  obtain ⟨c2, _ : c2 ≤ AuxiliaryBounds R₀ 3, -, h2⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.hundred_le_lam n l H σ R₀ hR sz
  refine ⟨c1 + c2, by omega, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (withinBounds_top_of_factorial (factorial_le_tensorPow (by omega) u)) ν g ⟨?_, isHomogeneous_of_mem γ.toTaggedIndex hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := G_le_units γ.toTaggedIndex hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
open PureShimuraBounds2.FiniteGrowthAlgebra (exists_factorial_admissible_bound)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.isActiveSlot : HoldsAt (AuxiliaryBounds · 4) orbitTransitivityUpToScale rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, hc⟩ := exists_factorial_admissible_bound σ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.scaleParameter
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  obtain ⟨ν, p, k, q, r⟩ := γ'.exists_dominant_coset_rep (isUniformizer_of_dvr d) hg
  obtain ⟨k', q', e⟩ := G_le_units γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', k1_2, hMulMem, r1⟩ => γ'.dominant_coweight_unique (isUniformizer_of_dvr d) (b Λ) p p' (mul_mem q hMulMem) (r.trans (mul_assoc k k1_2 _ ▸ SameCoset.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.boxTensor_cosetCountBound : HoldsAt (AuxiliaryBounds · 4) CosetCountBound rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  classical
  obtain ⟨c, _, hc⟩ := exists_factorial_admissible_bound σ hR sz
  refine ⟨c + n ^ n * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.scaleParameter
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  obtain ⟨ρ, τ⟩ := filteredWindow O.toSubring
  obtain ⟨s, nd, -, hs⟩ := exists_list_nodup_mem_iff (H := H) (affineLineGrading Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.exists_finite_coset_reps (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, hExponentSpec⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [hExponentSpec]
  have hZpowValEqPow : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let residueTuples : (Fin n → ℕ) → Type := fun e => ∀ i, fixedIntegralElements O ϖ ρ (e i)
  have hTupleCard : ∀ e, Nat.card (residueTuples e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [card_fixed_scaled_eq_residue_pow d τ, hq]
  haveI instFinite3 : ∀ e, Finite (residueTuples e) := fun e => Nat.finite_of_card_ne_zero (by rw [hTupleCard]; positivity)
  let cs : SquareMatrix n K → Set (SquareMatrix n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let cosetOfTuple : residueTuples e → Set (SquareMatrix n K) := fun ξ => cs (H.scale2 ν ϖ * F H s fun i => (ξ i).1)
  let ψ : residueTuples e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, residueTuples (e - Pi.single p.2.1 1)) → Set (SquareMatrix n K) := Sum.elim cosetOfTuple fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.scale2 ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (SquareMatrix n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.scale2 ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := group_le_map γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.leadingCoefficientSpace r1 r2 ν p
    obtain ⟨a, a1, a2, a3, hDecomp36, hRelation36⟩ := γ'.exists_iwasawa_reduction (isUniformizer_of_dvr d).mem (isUniformizer_of_dvr d).nu2 (isUniformizer_of_dvr d).isBetweenAt_of_affine (b Λ) τ nd hs hu hy
    have hScaledEntryMem : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← hZpowValEqPow (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, one_le_I_two, alpha_add_three_le_two_pow_I_two, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, hScaledEntryMem i⟩, trivial, ((coset_eq_iff_rel γ).2 hRelation36).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 one_le_I_two⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((coset_eq_iff_rel γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← hZpowValEqPow (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 one_le_I_two); have := one_le_I_two.2; omega)]
        exact hDecomp36 i alpha_add_three_le_two_pow_I_two
      · rw [Pi.single_eq_of_ne z]; exact hScaledEntryMem j
    · rw [map_mul, mul_assoc]; exact hRelation36.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : residueTuples e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => fixed_scaled_eq_zero_of_level_zero τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← hTupleCard, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn cosetOfTuple (fun ξ _ => hS ▸ ⟨_, ordered_product_mem (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      rootElt_mem_G (ne_zero_of_mem_level ((hs i).1 p)) ((hs i).1 p).1 (by rw [hZpowValEqPow (e1 i p)]; exact (ξ i).2.2), congrArg cs (coweight_mul_ordered_product _ _ _ _)⟩) (fun ξ _ eta _ f => ?_) fin
    have := ((coset_eq_iff_rel γ).1 f).mul (H.scale2 (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (tensorPow_mul_neg ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (canonical_coeffs_unique γ nd hs τ γ'.toTaggedIndex (z0 eta) (z0 ξ) (fun i => (eta i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, hTupleCard] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (residueTuples (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [hTupleCard, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.boxTensor_smallPointGapAndCounting : HoldsAt (AuxiliaryBounds · 5) SmallPointGapAndCounting rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _ : c ≤ AuxiliaryBounds R₀ 4, -, h⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.boxTensor_cosetCountBound n l H σ R₀ hR sz
  refine ⟨c + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ q d ⟨b, b1, b2⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, hStep16⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem b1 (natCast_mem _ _), by
    rw [← b2, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (hStep16.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)
end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
open PureShimuraBounds2.FiniteGrowthAlgebra (exists_factorial_admissible_bound)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.rank_four_ingredient_bound : HoldsAt (AuxiliaryBounds · 4) IwahoriFactorization rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, hc⟩ := exists_factorial_admissible_bound σ hR sz
  obtain ⟨N, _, hN⟩ : ∃ N, N = 3 * (n + 1) ^ n ∧ ∀ Λ (A : Type) [CommRing A] (B : Subring A), AdmissibleRing H B → ∀ g ∈ weylRepresentativeSet H Λ B,
    HasBoundedRootWord H B (IsAdmissibleRoot H B {i | H.wt i ∈ Λ}) N g := ⟨_, rfl, closure_generation_bound σ⟩
  refine ⟨c + N + 5 * n + 1, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.scaleParameter
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → HasBoundedRootWord H O.toSubring (IsAdmissibleRoot H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, hDecomp36, v', hRelation36, rfl⟩ := γ'.exists_bruhat_decomp_subring (b Λ) (ones_coweight_regular σ) (ones_coweight_regular σ) hg
    have p : ∀ {ν g}, g ∈ Upper H Λ O.toSubring ν → HasBoundedRootWord H O.toSubring (IsAdmissibleRoot H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .Upper γ'.toTaggedIndex h fun i p a q => ⟨ne_zero_of_mem_level p, p.1, q⟩
    exact ((p a1).mul rootData_mul_left (hN Λ K _ γ' s a2)).mul rootData_mul_left (((p a3).mul rootData_mul_left (.tor hDecomp36)).mul rootData_mul_left (p hRelation36))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show HasBoundedRootWord H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have hQMulClosed : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.eq_of_mutual_pairing_two (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (G_entries_mem γ'.two h s t) r1
    rw [WeightedLieData.scale2, WeightedLieData.scale2, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      zpow_mem_iff_nonneg hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := tensorPow_mul_neg (H := H) ν ϖ
  have hDotNuZero : ∀ v ∈ hPrimeCase Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (mem_kernel_lattice_iff.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ affineLineGrading Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : SameCoset H Λ O.toSubring (m * (u' * H.scale2 ν ϖ)) (H.scale2 ν ϖ) :=
    ((sameCoset_mul_tensorPow hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, G_mono inf_le_left a2, commute_torusElt_of_orthogonal a2 hDotNuZero ϖ⟩
  obtain ⟨hLower8, hWitnessMem, hMulEqOne⟩ := ((h1.symm γ).mul (H.scale2 (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := exists_list_nodup_mem_iff (H := H) (affineLineGrading Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := upper_eq_ordered_product γ'.toTaggedIndex nd hs a1
  rw [coweight_mul_ordered_product, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at hMulEqOne
  have hStep16 := coeff_mem_of_product_mem γ γ'.toTaggedIndex nd hs (fun i q => by rw [p2 i q, mul_zero]) (hMulEqOne ▸ G_entries_mem γ'.two hWitnessMem)
  refine ((((HasBoundedRootWord.F fun i q => ⟨ne_zero_of_mem_level ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ hStep16 i⟩).mono e fun _ _ => id).mul hQMulClosed
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (mem_kernel_lattice_iff.1 q.2.1).1, q.2.2, mul_mem (uniformizer_zpow_mem hϖ (by rw [hDotNuZero _ q.2.1]; omega)) q.2.2⟩)).mul hQMulClosed
    (.Upper γ'.toTaggedIndex a3 fun i p a q => ⟨ne_zero_of_mem_level p, p.1, q, mul_mem (uniformizer_zpow_mem hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.height_condition_of_subgroup_vanishing : HoldsAt (AuxiliaryBounds · 4) LocalStructureStatement rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, hc⟩ := exists_factorial_admissible_bound σ hR sz
  refine ⟨c + 5, by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, EntrywiseCongrMod (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.height_condition_of_subgroup_vanishing (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩
end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open PureShimuraBounds2.FiniteGrowthAlgebra (HoldsAt AuxiliaryBounds Sc lie_dimension_and_power_scale_bounds exists_cartan_unit_bound exists_factorial_unit_bound exists_strong_unit_bound exists_control_unit_bound exists_integral_matched_pair closure_generation_bound)
open Transfer4 (WeightedLieData)
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open PadicFrobeniusLift (isPrimrecApproximation InDoubleCoset)
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.boxTensor_boundedStatement : HoldsAt (AuxiliaryBounds · 5) PadicFrobeniusLift.CartanDoubleCosetRefinement rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, c0, h1⟩ := exists_factorial_unit_bound σ sz hT.1
  obtain ⟨c', _ : c' ≤ AuxiliaryBounds R₀ 4, -, h2⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.isActiveSlot n l H σ R₀ hR sz
  refine ⟨c + c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ hUniformizer ok μ ν b m hWidthBound hHyp => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.scaleParameter
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, InDoubleCoset H Λ O.toSubring ϖ ν (H.scale2 ν' ϖ) → HasBoundedDuplicationModel H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, InDoubleCoset H Λ O.toSubring ϖ ν g → ∃ η, HasBoundedDuplicationModel H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        InDoubleCoset H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, k1_2, k', k2, rfl⟩
      obtain ⟨η, a, d⟩ := σ.hermitianDomain2 Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.exists_weyl_rep_conj_torusElt a
      obtain ⟨s', mulVec_eq_zero_of_det_ne_zero, hMapEq54, -⟩ := γ'.G_le_units s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, SecondAuxIndex.dotProduct_one_pos q z⟩, _, mul_mem k1_2 s1, _,
        mul_mem mulVec_eq_zero_of_det_ne_zero k2, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, hMapEq54, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.scale2 ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ hUniformizer (ok.le le_add_self) _ (T_le_G (SecondAuxIndex.torusElt_mem_torus2 ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := hUniformizer
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.mul_le_scaled_pow_add_comm (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, hDecomp36⟩ := nb (-ν) _ hHyp
  have hConjMem : H.scale2 ν ϖ * k * H.scale2 (-ν) ϖ ∈ stabilizerMonoid H ν Λ O.toSubring ϖ :=
    isConjIntegral_iff.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, torusElt_neg_mul, mul_one]⟩
  obtain ⟨r, r1, r2, hRSpec⟩ := γ'.conjIntegral_exists_inv hConjMem
  have hRelation36 : r * b * H.scale2 ν ϖ = H.scale2 (ν + μ') ϖ * y := by
    rw [← tensorPow_add, ← one_mul (_ * y), ← hRSpec, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.scale2 (-ν) ϖ), ← mul_assoc (H.scale2 (-ν) ϖ),
      torusElt_neg_mul, one_mul, mul_assoc _ k, ← mul_assoc k, ← hDecomp36, ← mul_assoc (H.scale2 ν ϖ), ← mul_assoc (H.scale2 ν ϖ), SecondAuxIndex.tensorPow_mul_neg, one_mul]
  obtain ⟨μ'', b1, t, b2, z, first_index_card_le_two_pow_T, hDegBound27⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, k1_2, k', k2, rfl⟩ := hWidthBound
    exact ⟨_, mul_mem r1.1 k1_2, k', k2, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ stabilizerMonoid H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.scale2 η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.scale2 ν ϖ = H.scale2 (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.conjIntegral_exists_inv p
    obtain ⟨-, y', theta_mem_projective_cone, y2⟩ := isConjIntegral_iff.1 t1
    refine ⟨_, mul_mem theta_mem_projective_cone a3, ?_⟩
    rw [sub_eq_neg_add, ← tensorPow_add, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← hRelation36, e]
    simp only [← mul_assoc t', ← mul_assoc (H.scale2 (-η) ϖ), t2, torusElt_neg_mul, one_mul]
  obtain ⟨y', theta_mem_projective_cone, y2⟩ := q b2 hDegBound27
  obtain ⟨y'', hY2Spec, hY2Mem, -⟩ := γ'.G_le_units theta_mem_projective_cone
  obtain ⟨s, s1, s2⟩ := γ.exists_weyl_rep_conj_torusElt (σ.weylConjugate_restrict (Λ := Λ) (ν := ν + μ') (σ.weight_pairing_transfer (p := (· ≤ 1)) a1.symm m1) (σ.weight_pairing_transfer (p := (· ≤ 1)) b1.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, first_index_card_le_two_pow_T, y'', hY2Spec, by rw [y2, mul_assoc, hY2Mem, mul_one]⟩))
  obtain ⟨s', mulVec_eq_zero_of_det_ne_zero, hMapEq54, -⟩ := γ'.G_le_units (G_mono inf_le_left s1)
  have hFactor32 : r * b = t * s * H.scale2 μ' ϖ * (s' * z) := by rw [hDegBound27, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, hMapEq54, one_mul]
  have hMulMem20 := mul_mem b2 (G_kernel_le_conjIntegral s1)
  exact ⟨μ', _, _, _, γ.exists_weyl_rep_conj_torusElt a1, hConjMem, hMulMem20, isConjIntegral_iff.2 ⟨mul_mem mulVec_eq_zero_of_det_ne_zero first_index_card_le_two_pow_T, by simpa only [add_sub_cancel_right] using q hMulMem20 hFactor32⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← hFactor32, ← mul_assoc, r2, one_mul]⟩
open Polynomial in
theorem _root_.PureShimuraBounds2.FiniteGrowthAlgebra.exists_equivariant_bound : HoldsAt (AuxiliaryBounds · 5) PadicFrobeniusLift.PolynomialDeformationToTorus rfl := fun n l H σ R₀ hR sz => by
  have hT := lie_dimension_and_power_scale_bounds hR sz
  obtain ⟨c, _, c0, h1⟩ := exists_factorial_unit_bound σ sz hT.1
  obtain ⟨c', _ : c' ≤ AuxiliaryBounds R₀ 4, -, h2⟩ := PureShimuraBounds2.FiniteGrowthAlgebra.rank_four_ingredient_bound n l H σ R₀ hR sz
  refine ⟨c + 2 * c', by beta_reduce; omega, by omega, ?_⟩
  clear hT
  refine And.right (a := True) ⟨trivial, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have hOneSubX : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : SquareMatrix n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ stabilizerMonoid H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, G_kernel_le_conjIntegral (T_le_G ?_)⟩
    exact (add_bound_le_pow fun ν u a b => Submonoid.mem_comap.2 (mapMatrix_tensorPow C ν u ▸ torusElt_mem_T ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, hStep16, hPHom⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, b1, b2, first_index_card_le_two_pow_T, hDegBound27⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, mapMatrix_root _ t2, b2]; simp [mul_assoc], by rw [map_mul, mapMatrix_root _ t2, first_index_card_le_two_pow_T]; simp [rootElt_zero],
      mul_mem (rootElt_mem_conjIntegral p1 p2 (mul_mem (cm _ hStep16) hOneSubX) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ hPHom) hOneSubX)) hDegBound27⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : SquareMatrix n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, coeff_operator_eigen_eq, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := b1 a j
    rw [List.length_cons]; omega
end PureShimura2.FiniteGrowthAlgebra
