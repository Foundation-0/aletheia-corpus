/- Reading edition
Studies how field automorphisms σ act on transported root vectors P·eⱼ, showing nonzero
comparison entries of P⁻¹·σ(P) form a symmetric, transitive matching of roots and fix
integral weight vectors.
-/

import P.PureShimura.F.FrameMatricesAndBracketMorphisms
import P.PureShimura.C.CongruenceTorsionApproximation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A LatticeModel Complex Filter Topology
open Transfer4 (WeightedLieData)
variable {D : Datum2} {l : ℕ} {𝔱 : RationalSubspace D.n} {H : WeightedLieData D.n l} {P : SquareMatrix D.n ℂ} {σ τ : IsIntegralAutomorph} {i j k o o' : Fin D.n} {x : Vec2 D.n ℂ}

variable (P σ i j) in
abbrev UniformPowerComparison : Prop := (P⁻¹ * P.map σ) i j ≠ 0
variable (P x) in
def GaloisFixedImage : Prop := ∀ σ : IsIntegralAutomorph, S σ (P *ᵥ x) = P *ᵥ x
theorem galois_fixes_basis_vector2 : S σ (basisVec3 j) = basisVec3 j := funext fun i => show σ (basisVec3 j i) = _ by by_cases e : i = j <;> simp [e]
theorem weight_vector_unique (s : Std H) {ν h h'} (a : FiniteCoords H ν h) (b : FiniteCoords H ν h') : h = h' :=
  sub_eq_zero.1 (cartan_eq_zero_of_simple_coords s (sub_mem a.1 b.1) fun i _ _ => by rw [map_sub, a.2, b.2, sub_self])
theorem cartan_coord_galois_comm (c : x ∈ zeroWeightSpace H) : diagEntryForm H i (S σ x) = σ (diagEntryForm H i x) := smul_left_injective ℂ (basis_vec_ne_zero (i := i)) (by
  simp only [← bracket_cartan_basis (galois_preserves_zero_weight σ c)]
  rw [← galois_fixes_basis_vector2 (σ := σ), ← galoisMap_bracket, bracket_cartan_basis c, galoisMap_smul])
theorem galois_fixes_weight_vector (s : Std H) {ν h} (a : FiniteCoords H ν h) : S σ h = h := weight_vector_unique s ⟨galois_preserves_zero_weight σ a.1, fun i => by rw [cartan_coord_galois_comm a.1, a.2, map_intCast]⟩ a
namespace termModel
variable (d : termModel D 𝔱 H P)
include d
theorem slotDegree (σ x) : S σ (P *ᵥ x) = P *ᵥ (P⁻¹ * P.map σ) *ᵥ S σ x := by rw [← mulVec_mulVec, d.mulVec_inv_mulVec, galoisMap_mulVec]
theorem transported_basis_ne_zero : P *ᵥ basisVec3 j ≠ 0 := fun z => basis_vec_ne_zero (by rw [← d.affineLineGrading (basisVec3 _), z, mulVec_zero])
theorem inj : Function.Injective P.mulVec := mulVec_injective_of_isUnit d.un
theorem poly_indep_of_linear_indep {c : ℂ} (e : S σ (P *ᵥ basisVec3 j) = c • P *ᵥ basisVec3 i) : UniformPowerComparison P σ i j := fun z => galoisMap_ne_zero (σ := σ) d.transported_basis_ne_zero (by
  have := congrFun (d.inj ((d.slotDegree σ _).symm.trans (e.trans (mulVec_smul _ _ _).symm))) i
  rw [galois_fixes_basis_vector2, mulVec_single_one, col_apply, z] at this
  rw [e, show c = 0 by simpa using this.symm, zero_smul])
theorem galois_image_basis_eq_smul (r : UniformPowerComparison P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ basisVec3 j) = (P⁻¹ * P.map σ) i j • P *ᵥ basisVec3 i := by
  rw [d.slotDegree, galois_fixes_basis_vector2, (d.sj σ).mapVector r ((d.sj σ).weight_ne_zero_of_entry r f), mulVec_smul]
theorem exists_comparable_index (σ j) : ∃ i, UniformPowerComparison P σ i j := by
  by_contra! f
  exact galoisMap_ne_zero (σ := σ) (d.transported_basis_ne_zero (j := j)) (by rw [d.slotDegree, galois_fixes_basis_vector2, show _ *ᵥ basisVec3 j = 0 from funext fun i => by simpa using f i, mulVec_zero])
theorem comparison_target_unique (r : UniformPowerComparison P σ i j) (r' : UniformPowerComparison P σ k j) (f : H.wt j ≠ 0) : i = k := H.one _ _ ((d.sj σ).weight_eq_of_nonzero_entries r r' rfl) ((d.sj σ).weight_ne_zero_of_entry r f)
theorem comparison_entry_trans (r : UniformPowerComparison P σ i j) (r' : UniformPowerComparison P τ j k) (f : H.wt k ≠ 0) : UniformPowerComparison P (τ.trans σ) i k := d.poly_indep_of_linear_indep (by
  rw [← galoisMap_galoisMap, d.galois_image_basis_eq_smul r' f, galoisMap_smul, d.galois_image_basis_eq_smul r ((d.sj τ).weight_ne_zero_of_entry r' f), smul_smul])
theorem comparison_entry_symm (r : UniformPowerComparison P σ i j) (f : H.wt j ≠ 0) : UniformPowerComparison P σ.symm j i := d.poly_indep_of_linear_indep (c := (σ.symm ((P⁻¹ * P.map σ) i j))⁻¹) (by
  rw [← galoisMap_symm_galoisMap σ (P *ᵥ basisVec3 j), d.galois_image_basis_eq_smul r f, galoisMap_smul, inv_smul_smul₀ ((map_ne_zero _).2 r)])
theorem comparison_diag_of_fixed (e : P.map σ = P) : UniformPowerComparison P σ j j := by simp [UniformPowerComparison, e, d.ignoreExtra]
theorem galoisFixed_of_rat (a : Vec2 D.n ℚ) : GaloisFixedImage P (P⁻¹ *ᵥ permutationTags (countable_algebraicClosure_rat a)) := fun σ => by rw [d.mulVec_inv_mulVec, ← LT.ratToComplex_eq_ofReal]; exact LT.galois_ratToComplex σ a
theorem invariant_coord_galois_eq (a : GaloisFixedImage P x) (c : x ∈ zeroWeightSpace H) (r : UniformPowerComparison P σ i j) : σ (diagEntryForm H j x) = diagEntryForm H i x := by
  rw [← cartan_coord_galois_comm c, (d.sj σ).partitionEntropy (galois_preserves_zero_weight σ c) r, d.inj ((d.slotDegree σ x).symm.trans (a σ))]
theorem galois_image_invariant_component (a : GaloisFixedImage P x) (r : UniformPowerComparison P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ (x j • basisVec3 j)) = P *ᵥ (x i • basisVec3 i) := by
  obtain ⟨V, w⟩ := (d.sj σ).exists_shift
  rw [mulVec_smul, galoisMap_smul, d.galois_image_basis_eq_smul r f, smul_smul, mulVec_smul, ← congrFun (d.inj ((d.slotDegree σ x).symm.trans (a σ))) i, mul_comm]
  exact congrArg (· • _) (Finset.sum_eq_single (f := fun b => (P⁻¹ * P.map σ) i b * σ (x b)) j (fun b _ u => mul_eq_zero_of_left (not_not.1 fun z => u
    (H.one _ _ ((w _ _ r).trans (w _ _ z).symm) f).symm) _) fun u => (u (Finset.mem_univ _)).elim).symm
theorem torus_coord_star_eq_neg {y} (m : y ∈ project2 𝔱) : star (diagEntryForm H j (P⁻¹ *ᵥ permutationTags y)) = -diagEntryForm H j (P⁻¹ *ᵥ permutationTags y) :=
  (LT.fiberPerm D.mem (ofReal_injective2 ((ofReal_ad_mulVec _ _).trans ((M.complexSpan_bracket_eq_zero d.hundred_le_lam _ (M.mem_degreeBlock d.hundred_le_lam.1.2.2) _ (M.mem_degreeBlock m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 d.transported_basis_ne_zero (by
      conv_lhs => rw [← d.mulVec_inv_mulVec (permutationTags y)]
      rw [← bracket_apply, ← d.rational_period_map, bracket_cartan_basis (d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock m)), mulVec_smul])
theorem comparison_with_opposite_weight (f : H.wt j ≠ 0) (e : H.wt j + H.wt k = 0) : UniformPowerComparison P powAct k j := by
  obtain ⟨i, r⟩ := d.exists_comparable_index powAct j
  obtain ⟨y, m, -, u⟩ := reg2 d.σ
  have := M.degreeBlock_le2 (W := LinearMap.eqLocus (diagEntryForm H k ∘ₗ P⁻¹.mulVecLin) (diagEntryForm H i ∘ₗ P⁻¹.mulVecLin)) (fun t b => by
    have c := d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock (cast_mem_realSpan b))
    rw [LT.ratToComplex_eq_ofReal]
    exact (coord_neg_of_weights_sum_zero d.σ c e).trans ((d.torus_coord_star_eq_neg (cast_mem_realSpan b)).symm.trans (d.invariant_coord_galois_eq (d.galoisFixed_of_rat t) c r))) ((d.isActiveSlot y).2 m)
  rwa [H.one _ _ (u k i (by simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, d.affineLineGrading] using this)) (SecondAuxIndex.wt_ne_zero_of_add_eq_zero e f)]
theorem exists_torus_element_regular : ∃ a ∈ 𝔱, ∀ o, H.wt o ≠ 0 → diagEntryForm H o (P⁻¹ *ᵥ permutationTags (countable_algebraicClosure_rat a)) ≠ 0 := by
  obtain ⟨y, m, u, -⟩ := reg2 d.σ
  obtain ⟨a, b⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun o : {o // H.wt o ≠ 0} =>
    LinearMap.ker (((diagEntryForm H o.1 ∘ₗ P⁻¹.mulVecLin).restrictScalars ℚ) ∘ₗ LT.hLowBound3 _ ∘ₗ 𝔱.subtype)) fun o z => u o.1 o.2 (by
      have := M.degreeBlock_le2 (W := LinearMap.ker (diagEntryForm H o.1 ∘ₗ P⁻¹.mulVecLin)) (fun t b => LinearMap.mem_ker.2 (LinearMap.congr_fun (LinearMap.ker_eq_top.1 z) ⟨t, b⟩ :)) ((d.isActiveSlot y).2 m)
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, d.affineLineGrading] using this)
  exact ⟨a, a.2, fun o f z => b ⟨o, f⟩ (LinearMap.mem_ker.2 (show diagEntryForm H o (P⁻¹ *ᵥ LT.hLowBound3 _ a.1) = 0 by rwa [LT.ratToComplex_eq_ofReal]))⟩
variable {s : Finset (Fin D.n)} {op m ν h}
theorem relfinrank_bounds_of_orbit_card (selectionMatrix : ∀ o, H.wt o ≠ 0 → ∃ W, SupportingConsequences D.L W ∧ P *ᵥ basisVec3 o ∈ W ∧ ∀ σ, (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧
      S σ (P *ᵥ basisVec3 o) = c • P *ᵥ basisVec3 o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ basisVec3 o)) z = 0) (r : CommutingSl2Family H ∅ op m ν h) (f : H.wt k ≠ 0) :
    ∃ s, CommutingSl2Family H s op m ν h ∧ k ∈ s ∧ ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, UniformPowerComparison P σ a k := by
  classical
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ, SecondAuxIndex.IsRegularCoweight H ⊤ ρ ∧ 0 < H.wt k ⬝ᵥ ρ := (SecondAuxIndex.ones_coweight_regular d.σ k f (AddSubgroup.mem_top _)).lt_or_gt.elim
    (fun a => ⟨_, (SecondAuxIndex.ones_coweight_regular d.σ).neg2, by rwa [dotProduct_neg, neg_pos]⟩) fun a => ⟨_, SecondAuxIndex.ones_coweight_regular d.σ, a⟩
  have cl : ∀ a b, (∃ σ, UniformPowerComparison P σ a k) → b = a ∨ b = op a → ∃ σ, UniformPowerComparison P σ b k := fun a b ⟨σ, u⟩ e => e.elim (fun e => ⟨σ, e ▸ u⟩) fun e =>
    have g := (d.sj σ).weight_ne_zero_of_entry u f
    ⟨_, d.comparison_entry_trans (d.comparison_with_opposite_weight g (e ▸ (r.coordStepRel_spec a g).of_equiv2)) u f⟩
  have pm : ∀ a b, H.wt a ≠ 0 → b = a ∨ b = op a → H.wt b = H.wt a ∨ H.wt b = -H.wt a := fun a b g e =>
    e.imp (congrArg _) fun e : b = op a => e ▸ (r.coordStepRel_spec a g).neg2
  refine ⟨Finset.univ.filter fun o => (∃ σ, UniformPowerComparison P σ o k) ∧ 0 < H.wt o ⬝ᵥ ρ, ⟨r.σ, r.coordStepRel_spec, r.co, fun o u => SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero (Finset.mem_filter.1 u).2.2.ne',
    fun o u o' u' ne a b v hEa eb' => ?_⟩, by simpa [r2] using ⟨_, d.comparison_diag_of_fixed (σ := .refl ℂ) rfl⟩, fun a =>
      ⟨fun ⟨o, u, e⟩ => cl o a (Finset.mem_filter.1 u).2.1 e, fun ⟨σ, u⟩ => ?_⟩⟩
  · obtain ⟨-, u, p⟩ := Finset.mem_filter.1 u
    obtain ⟨-, u', p'⟩ := Finset.mem_filter.1 u'
    obtain ⟨σ, hSigma⟩ := cl o a u hEa
    obtain ⟨τ, ub⟩ := cl o' b u' eb'
    have g := (d.sj τ).weight_ne_zero_of_entry ub f
    have t := d.comparison_entry_trans hSigma (d.comparison_entry_symm ub f) g
    obtain ⟨W, hW, hWSpec, hTernary⟩ := selectionMatrix b g
    rcases hTernary (τ.symm.trans σ) with ⟨c, z, e, w⟩ | w
    · obtain rfl := d.comparison_target_unique t (d.poly_indep_of_linear_indep w) g
      have e' : H.wt a = H.wt b ∨ H.wt a = -H.wt b := e.imp (congrArg _) eq_neg_of_add_eq_zero_right
      refine (ne (H.one _ _ (Or.resolve_right (b := H.wt o = -H.wt o') ?_ fun q => ?_) (SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero p.ne'))).elim
      · rcases pm _ _ (SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero p.ne') hEa with e1 | e1 <;> rcases pm _ _ (SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero p'.ne') eb' with e2 | e2 <;>
          simpa [e1, e2, neg_eq_iff_eq_neg, or_comm] using e'
      · rw [q, neg_dotProduct] at p; omega
    · have := w _ (bracket_antisymm (P *ᵥ basisVec3 b) (P *ᵥ v) ▸ neg_mem (hW _ _ hWSpec))
      rw [d.galois_image_basis_eq_smul t g, map_smul, LinearMap.smul_apply, ← d.rational_period_map, ← d.rational_period_map] at this
      exact d.inj (((smul_eq_zero.1 this).resolve_left t).trans (mulVec_zero _).symm)
  · have g := (d.sj σ).weight_ne_zero_of_entry u f
    have c := r.coordStepRel_spec a g
    rcases (r1 a g (AddSubgroup.mem_top _)).lt_or_gt with e | e
    · exact ⟨op a, Finset.mem_filter.2 ⟨Finset.mem_univ _, cl a _ ⟨σ, u⟩ (.inr rfl), by rwa [c.neg2, neg_dotProduct, neg_pos]⟩,
        .inr (H.one _ _ (by rw [(r.coordStepRel_spec _ c.wt_ne_zero_right).neg2, c.neg2, neg_neg]) g)⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨σ, u⟩, e⟩, .inl rfl⟩
variable (r : CommutingSl2Family H s op m ν h)
include r
theorem galois_action_on_coords {x₀ y : Vec2 D.n ℂ} (a₀ : GaloisFixedImage P x₀) (c : x₀ ∈ zeroWeightSpace H) (a : GaloisFixedImage P y) (u : o ∈ s) (u' : o' ∈ s) (e : UniformPowerComparison P σ o' o ∨ UniformPowerComparison P σ (op o') o) :
    S σ (P *ᵥ (diagEntryForm H o x₀ • h o)) = P *ᵥ (diagEntryForm H o' x₀ • h o') ∧
    S σ (P *ᵥ (y o • basisVec3 o + y (op o) • basisVec3 (op o))) = P *ᵥ (y o' • basisVec3 o' + y (op o') • basisVec3 (op o')) ∧
    σ (diagEntryForm H o x₀) ^ 2 = diagEntryForm H o' x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = m o' / 2 * y o' * y (op o') := by
  have c0 := r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)
  have k : ∀ {a b μ ν' h'}, LocalPowers H a b μ ν' → FiniteCoords H ν' h' → UniformPowerComparison P σ a o → S σ (P *ᵥ (diagEntryForm H o x₀ • h o)) = P *ᵥ (diagEntryForm H a x₀ • h') ∧
      S σ (P *ᵥ (y o • basisVec3 o + y (op o) • basisVec3 (op o))) = P *ᵥ (y a • basisVec3 a + y b • basisVec3 b) ∧
      σ (diagEntryForm H o x₀) ^ 2 = diagEntryForm H a x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = μ / 2 * y a * y b := fun {a' b μ ν' h'} c1 co e => by
    have hSAct : S σ (P *ᵥ h o) = P *ᵥ h' := by rw [d.slotDegree, galois_fixes_weight_vector d.σ (r.co o), (d.sj σ).mulVec_local_eq e c1 c0 co (r.co o)]
    have hInj := d.galois_image_invariant_component a e c0.coroot2
    have hInjCompose := d.galois_image_invariant_component a ((d.sj σ).of_equiv2 e c1.coroot2 c1.of_equiv2 c0.of_equiv2) c0.wt_ne_zero_right
    have hLie := galoisMap_bracket (L := D.L) σ (P *ᵥ (y o • basisVec3 o)) (P *ᵥ (y (op o) • basisVec3 (op o)))
    simp only [hInj, hInjCompose, ← d.rational_period_map _ _, map_smul (B H.L), map_smul (B H.L _), LinearMap.smul_apply, r.hEq6 u, root_bracket_eq_coroot d.σ c1 co, smul_smul] at hLie
    rw [mulVec_smul, galoisMap_smul, hSAct, ← mulVec_smul] at hLie
    have hCongr := congrArg (diagEntryForm H a') (d.inj hLie)
    rw [map_smul, map_smul, co.2, c1.two] at hCongr
    refine ⟨by rw [mulVec_smul, galoisMap_smul, hSAct, d.invariant_coord_galois_eq a₀ c e, mulVec_smul], by rw [mulVec_add, map_add, hInj, hInjCompose, mulVec_add],
      by rw [d.invariant_coord_galois_eq a₀ c e], ?_⟩
    convert smul_left_injective ℂ (by norm_num) hCongr using 1
    exacts [congrArg _ (by ring), by ring]
  have c1 := r.coordStepRel_spec o' (r.mem_roots_map_of_eval_eq_zero o' u')
  refine e.elim (k c1 (r.co o')) fun e => ?_
  have := k c1.symm (h' := -h o') ⟨neg_mem (r.co o').1, fun i => by rw [map_neg, (r.co o').2, dotProduct_neg, Int.cast_neg]⟩ e
  rwa [coord_neg_of_weights_sum_zero d.σ c c1.of_equiv2, neg_smul_neg, neg_sq, add_comm (y (op o') • _), mul_right_comm _ (y (op o'))] at this
theorem eventually_exists_domain_perturbation {a₀} {y : Vec2 D.n ℂ} (m₀ : a₀ ∈ 𝔱) (n₀ : ∀ o ∈ s, diagEntryForm H o (P⁻¹ *ᵥ permutationTags (countable_algebraicClosure_rat a₀)) ≠ 0) (a : GaloisFixedImage P y) : ∀ᶠ ε : ℝ in 𝓝 0,
    ∃ y₁ ∈ D.X, ∃ z : Fin D.n → ℂ, (∀ o ∈ s, z o ^ 2 = diagEntryForm H o (P⁻¹ *ᵥ permutationTags (countable_algebraicClosure_rat a₀)) ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      permutationTags y₁ = P *ᵥ (P⁻¹ *ᵥ permutationTags D.y₀ + ∑ o ∈ s, (diagEntryForm H o (P⁻¹ *ᵥ permutationTags D.y₀) / 2) •
        ((z o)⁻¹ • (diagEntryForm H o (P⁻¹ *ᵥ permutationTags (countable_algebraicClosure_rat a₀)) • h o + (ε * y o) • basisVec3 o + (ε * y (op o)) • basisVec3 (op o)) - h o)) := by
  have c := d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock (cast_mem_realSpan m₀))
  have i0 := fun o => d.torus_coord_star_eq_neg (j := o) (cast_mem_realSpan m₀)
  have hX := d.galoisFixed_of_rat a₀
  generalize P⁻¹ *ᵥ permutationTags (countable_algebraicClosure_rat a₀) = x₀ at *
  have t := fun o u => d.galois_action_on_coords r hX c a u u (.inr (d.comparison_with_opposite_weight (r.mem_roots_map_of_eval_eq_zero o u) (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).of_equiv2))
  choose! K hK using fun o u => real_ceiling_bound (t o u).1
  choose! R hR using fun o u => real_ceiling_bound (t o u).2.1
  choose! w hw using fun o u => conj_eq_iff_real.1 (show starRingEnd ℂ (m o / 2 * y o * y (op o) / diagEntryForm H o x₀ ^ 2) = _ by
    rw [map_div₀, map_pow]; exact congrArg₂ _ (t o u).2.2.2 (t o u).2.2.1)
  choose b hb using fun o => conj_eq_iff_real.1 (show starRingEnd ℂ (diagEntryForm H o (P⁻¹ *ᵥ permutationTags D.y₀) / diagEntryForm H o x₀) = _ by
    rw [map_div₀, starRingEnd_apply, starRingEnd_apply, i0, d.torus_coord_star_eq_neg d.hundred_le_lam.1.2.2, neg_div_neg_eq])
  let f : ℝ → Vec2 D.n ℝ := fun ε => D.y₀ + ∑ o ∈ s, (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)
  have hFZero : f 0 = D.y₀ := by simp [f]
  have cf : ∀ ε, (∀ o, 0 < 1 + ε ^ 2 * w o) → ContinuousAt f ε := fun ε p => continuousAt_const.add (tendsto_finset_sum _ fun o _ => by
    have := (Real.sqrt_pos.2 (p o)).ne'
    exact show ContinuousAt (fun ε : ℝ => (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)) ε by fun_prop (disch := assumption))
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ o, 0 < 1 + ε ^ 2 * w o := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simp)
  have k : ∀ ε : ℝ, (∀ o, 0 < 1 + ε ^ 2 * w o) → (∀ o ∈ s, (diagEntryForm H o x₀ * √(1 + ε ^ 2 * w o)) ^ 2 = diagEntryForm H o x₀ ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      permutationTags (f ε) = P *ᵥ (P⁻¹ *ᵥ permutationTags D.y₀ + ∑ o ∈ s, (diagEntryForm H o (P⁻¹ *ᵥ permutationTags D.y₀) / 2) •
        ((diagEntryForm H o x₀ * √(1 + ε ^ 2 * w o))⁻¹ • (diagEntryForm H o x₀ • h o + (ε * y o) • basisVec3 o + (ε * y (op o)) • basisVec3 (op o)) - h o)) := fun ε p =>
    ⟨fun o u => by
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (p o).le, (div_eq_iff (pow_ne_zero 2 (n₀ o u))).1 (hw o u)]; push_cast; ring, by
      rw [mulVec_add, d.mulVec_inv_mulVec, mulVec_sum, show permutationTags (f ε) = permutationTags D.y₀ + ∑ o ∈ s, (b o / 2 : ℂ) • ((√(1 + ε ^ 2 * w o) : ℂ)⁻¹ •
        (permutationTags (K o) + (ε : ℂ) • permutationTags (R o)) - permutationTags (K o)) from funext fun i => by simp [f, permutationTags]]
      refine congrArg _ (Finset.sum_congr rfl fun o u => ?_)
      have := n₀ o u
      have : (√(1 + ε ^ 2 * w o) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (p o)).ne'
      simp only [hK o u, hR o u, (div_eq_iff (n₀ o u)).1 (hb o), mulVec_add, mulVec_sub, mulVec_smul]
      match_scalars <;> field_simp⟩
  obtain ⟨δ, δ0, e2⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and ((cf 0 fun o => by simp).eventually (hFZero ▸ E.TorsionApproximation.eventually_posDef_near_period D.mem)))
  refine eventually_of_mem (Metric.ball_mem_nhds 0 δ0) fun ε u => ⟨f ε, ?_, _, k ε (e2 ε u).1⟩
  refine ((convex_ball 0 δ).isPreconnected.image f fun ε u => (cf ε (e2 ε u).1).continuousWithinAt).subset_connectedComponentIn
    ⟨0, Metric.mem_ball_self δ0, hFZero⟩ ?_ ⟨ε, u, rfl⟩
  rintro _ ⟨ε, u, rfl⟩
  obtain ⟨p, q⟩ := e2 ε u
  obtain ⟨g, g1, g2⟩ := r.liftArgumentPerm (A := ⊤) (Ψ := Set.univ) (diagEntryForm H · x₀) (ε * y ·) (fun o => diagEntryForm H o x₀ * √(1 + ε ^ 2 * w o)) fun o v =>
    have := Real.sqrt_pos.2 (p o)
    ⟨trivial, trivial, mul_ne_zero (n₀ o v) (ofReal_ne_zero.2 this.ne'), by
      rw [← mul_add_one]; exact mul_ne_zero (n₀ o v) (by exact_mod_cast (add_pos this one_pos).ne'),
      ((k ε p).1 o v).trans (by ring), trivial, trivial⟩
  have hEquiv := (exists_factorial_bound2 d.σ).1.mem_lieAut_of_mem_G (U_le_G (Λ := ⊤) g1)
  have lm := (d.rational_period_map.mul (bracket_morphism_iff_ad.2 hEquiv.2)).mul (d.rational_period_map.inv2 d.r)
  refine ⟨Matrix.map_injective ofReal_injective (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ from ?_), q⟩
  rw [map_pow, map_neg, show ofRealHom.mapMatrix (ad D.L ℝ (f ε)) = _ from (ad_complexify _).symm, (k ε p).2,
    ← g2 _ (d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock d.hundred_le_lam.1.2.2)), mulVec_mulVec, mulVec_mulVec]
  refine ext_iff_mulVec.2 fun v => ?_
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((d.un.mul hEquiv.1).mul (IsUnit.of_mul_eq_one _ d.ignoreExtra)) v
  simp only [pow_three, ← mulVec_mulVec _ (ad _ _ _), neg_mulVec, ← bracket_apply, ← lm _ _, M.finiteness_branch_of_auxiliary_results, mulVec_neg]
end termModel
theorem embed2 {s op m ν h} (r : CommutingSl2Family H s op m ν h) {P' : SquareMatrix D.n ℂ} (a : RationalPeriodMap H.L D.L P) (e : P * P' = 1) (ζ : Fin D.n → ℂˣ)
    (k : ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ, S σ (P *ᵥ h o) = ((ε : ℤ) : ℂ) • P *ᵥ h o' ∧ σ (ζ o) = (ζ o' ^ (ε : ℤ)).1) :
    (P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P').map σ =
      P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P' := by
  choose! f f1 ε f2 hCombined3 using k
  have t : ∀ o ∈ s, ∀ i j, (P' * P.map σ) i j ≠ 0 → H.wt j ⬝ᵥ ν o = ε o * H.wt i ⬝ᵥ ν (f o) := fun o u i j z => Int.cast_injective (α := ℂ) (by
    have := bracket_morphism_iff_ad.1 ((a.inv2 e).mul (a.map σ)) (h o)
    rw [← mulVec_mulVec, ← galois_fixes_weight_vector (σ := σ) r.σ (r.co o), ← galoisMap_mulVec, f2 o u, galois_fixes_weight_vector r.σ (r.co o), mulVec_smul, mulVec_mulVec, mul_eq_one_comm.1 e,
      one_mulVec, ad_smul, ad_eq_diagonal_of_cartan (r.co _).1, ad_eq_diagonal_of_cartan (r.co _).1, ← diagonal_smul] at this
    simpa only [(r.co _).2, Pi.smul_apply, smul_eq_mul, Int.cast_mul] using mul_diagonal_comm_iff.1 this i j z)
  have e' : P.map σ * P'.map σ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have inj : ∀ o ∈ s, ∀ o' ∈ s, f o = f o' → o = o' := fun o u o' u' z => by_contra fun ne => by
    obtain ⟨i, b⟩ := SecondAuxIndex.exists_ne_zero_of_mul_eq_one (g := P' * P.map σ) (g' := P'.map σ * P) (by
      rw [mul_assoc, ← mul_assoc (P.map σ), e', one_mul, mul_eq_one_comm.1 e]) o
    have t1 := t o u i o b
    have t2 := t o' u' i o b
    rw [r.weight_dot_eq_of_entry_ne_zero u u' ne, ← z] at t2
    rw [(r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).two, (mul_eq_zero.1 t2.symm).resolve_left (ε o').ne_zero] at t1
    omega
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (P.map σ), ← e, mul_assoc P, mul_assoc P, mul_diagonal_comm_iff.2 fun i j z => ?_,
    mul_assoc, mul_assoc, mul_assoc, e', mul_one, mul_assoc]
  simp only [Units.coe_prod, map_prod]
  refine Finset.prod_bij (fun o _ => f o) f1 inj (fun b u => ?_) fun o u => ?_
  · obtain ⟨o, v, z⟩ := Finset.surj_on_of_inj_on_of_card_le (fun o _ => f o) f1 (fun o o' u u' => inj o u o' u') le_rfl b u
    exact ⟨o, v, z.symm⟩
  · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hCombined3 o u, ← Units.val_zpow_eq_zpow_val, ← _root_.zpow_mul, t o u i j z, ← mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
