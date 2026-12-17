/- Reading edition
Characterizes bracket-preserving matrices through adjoint intertwining, describes frame
matrices by surjectivity and weight conditions, and shows frames compatible with a torus
yield compatible projections.
-/

import P.PureShimura.T.TermModelAndLocalLiftHypotheses
import P.PureShimura.C.ComplexifiedCartanSpanStructure
import P.PureShimura.G.GaloisDensityAndEigenvectorLemmas
import P.Siegel.C.ComplexAutomorphismToolkit
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A LatticeModel Complex
open Transfer4 (WeightedLieData)
open SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt)
variable {n N m l l₀ : ℕ} {L : LieLattice2 n} {L' : LieLattice2 N} {L'' : LieLattice2 m} {Q : Matrix (Fin N) (Fin n) ℂ}

theorem exists_rat_of_galois_fixed {c : ℂ} (h : ∀ σ : IsIntegralAutomorph, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := PureShimura2.scaleFactor5.SpecialPointStructure.rational_of_galois_fixed (Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence) h
variable (L L' Q) in
def RationalPeriodMap : Prop := ∀ x y, Q *ᵥ B L x y = B L' (Q *ᵥ x) (Q *ᵥ y)
theorem bracket_morphism_iff_ad : RationalPeriodMap L L' Q ↔ ∀ x, Q * ad L ℂ x = ad L' ℂ (Q *ᵥ x) * Q := forall_congr' fun x =>
  (ext_iff_mulVec.trans (forall_congr' fun y => by rw [bracket_apply, bracket_apply, mulVec_mulVec, mulVec_mulVec])).symm
theorem RationalPeriodMap.mul {Q' : Matrix (Fin m) (Fin N) ℂ} (a : RationalPeriodMap L' L'' Q') (b : RationalPeriodMap L L' Q) : RationalPeriodMap L L'' (Q' * Q) := fun x y => by
  rw [← mulVec_mulVec, b, a, mulVec_mulVec, mulVec_mulVec]
theorem RationalPeriodMap.map (a : RationalPeriodMap L L' Q) (σ : IsIntegralAutomorph) : RationalPeriodMap L L' (Q.map σ) := fun x y => by
  rw [← galoisMap_galoisMap_symm σ x, ← galoisMap_galoisMap_symm σ y, ← galoisMap_bracket, ← galoisMap_mulVec, ← galoisMap_mulVec, ← galoisMap_mulVec, a, galoisMap_bracket]
theorem RationalPeriodMap.inv2 {L' : LieLattice2 n} {P P' : SquareMatrix n ℂ} (a : RationalPeriodMap L L' P) (e : P * P' = 1) : RationalPeriodMap L' L P' := fun x y => by
  rw [← one_mulVec (B L _ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a, mulVec_mulVec x, mulVec_mulVec y, e, one_mulVec, one_mulVec]
theorem galois_preserves_zero_weight {H : WeightedLieData N l} {x} (σ : IsIntegralAutomorph) (h : x ∈ zeroWeightSpace H) : S σ x ∈ zeroWeightSpace H := fun i f => (congrArg σ (h i f)).trans (map_zero σ)
theorem IsCompatibleProjection.map {H : WeightedLieData N l} {H₀ : WeightedLieData n l₀} (q : IsCompatibleProjection H H₀ Q) (σ : IsIntegralAutomorph) : IsCompatibleProjection H H₀ (Q.map σ) :=
  ⟨q.σ, q.σ₀, bracket_morphism_iff_ad.1 (RationalPeriodMap.map q.monoElt σ), fun v => let ⟨w, e⟩ := q.mulVec_surjective (S σ.symm v); ⟨S σ w, by rw [← galoisMap_mulVec, e, galoisMap_galoisMap_symm]⟩,
    fun x h => by rw [← galoisMap_galoisMap_symm σ x, ← galoisMap_mulVec]; exact galois_preserves_zero_weight σ (q.isActiveSlot _ (galois_preserves_zero_weight _ h))⟩
theorem IsCompatibleDerivation.map {π} (h : IsCompatibleDerivation L π) (σ : IsIntegralAutomorph) : IsCompatibleDerivation L (π.map σ) := fun x => ext_iff_mulVec.2 fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← bracket_apply, ← bracket_apply, ← galoisMap_galoisMap_symm σ x, ← galoisMap_galoisMap_symm σ y, ← galoisMap_bracket, ← galoisMap_mulVec, ← galoisMap_mulVec, h.r, galoisMap_bracket]
theorem IsCompatibleDerivation.powAct {π P P' : SquareMatrix n ℂ} {L' : LieLattice2 n} (h : IsCompatibleDerivation L π) (a : RationalPeriodMap L L' P) (e : P * P' = 1) : IsCompatibleDerivation L' (P * π * P') :=
  fun x => ext_iff_mulVec.2 fun y => by
    simp only [← mulVec_mulVec, ← bracket_apply]
    rw [a.inv2 e, h.r, a, mulVec_mulVec x, e, one_mulVec]
theorem term_model_exists : TermModelForAllData := fun D C g => by
  obtain ⟨σ, u, -, hm, c⟩ := g.model_bound_of_growth_and_coordinates
  have e := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u)
  rw [M.span_real_image_eq_complexSpan] at c
  have k : ∀ x, g.P₀ *ᵥ x ∈ degreeBlock g.𝔱 ↔ x ∈ zeroWeightSpace g.H₀ := fun x => ⟨fun a => mem_cartan_of_centralizes2 σ fun h b => mulVec_injective_of_isUnit u (by
    rw [bracket_morphism_iff_ad.2 hm, M.complexSpan_bracket_eq_zero g.hundred_le_lam _ (c h b) _ a, mulVec_zero]), c x⟩
  refine ⟨g.hundred_le_lam, σ, u, hm, k, fun τ => ⟨σ, σ, bracket_morphism_iff_ad.1 (((bracket_morphism_iff_ad.2 hm).inv2 e).mul ((bracket_morphism_iff_ad.2 hm).map τ)), mulVec_surjective_iff_isUnit.2
    ((IsUnit.of_mul_eq_one_right _ e).mul (u.map τ.toRingHom.mapMatrix)), fun x a => (k _).1 ?_⟩⟩
  rw [mulVec_mulVec, ← mul_assoc, e, one_mul, ← galoisMap_galoisMap_symm τ x, ← galoisMap_mulVec]
  exact M.complexSpan_galois_stable τ (c _ (galois_preserves_zero_weight _ a))

variable {D : Datum2} {s : LatticeModel.TaggedSlotIndex} {y y' : Vec2 D.n ℝ} {E : Matrix (Fin s.s.N) (Fin D.n) ℂ} {g : SquareMatrix s.s.N ℂ}
variable (s y E) in
structure Frame2 : Prop where
  mulVec_surjective : Function.Surjective E.mulVec
  lm : RationalPeriodMap D.L s.H.L E
  ker : ∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.complexAdjoint y' *ᵥ x = 0
  rk : (E * D.bracket2 y).rank = s.s.m
  up : ∀ x, E *ᵥ D.bracket2 y *ᵥ x ∈ supportedOn2 s.H ℂ (positiveHalfspace s.μ) ∧ E *ᵥ (1 - D.pm y) *ᵥ x ∈ supportedOn2 s.H ℂ (positiveHalfspace (-s.μ))ᶜ
theorem frame_iff_frame_matrix : normProduct.Frame s.s y E ↔ Frame2 s y E := by
  have r : E.rank = s.s.N ↔ Function.Surjective E.mulVec :=
    ⟨fun h => LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (by simp))),
      fun h => by rw [Matrix.rank, LinearMap.range_eq_top.2 h]; simp⟩
  have v : ∀ (A : SquareMatrix D.n ℂ) a, E a ᵥ* A = 0 ↔ ∀ x, (E *ᵥ A *ᵥ x) a = 0 := fun A a =>
    dotProduct_eq_zero_iff.symm.trans (forall_congr' fun x => by rw [← dotProduct_mulVec]; rfl)
  have hWidthBound : ∀ a, s.s.w a ≠ 2 ↔ s.H.wt a ∉ positiveHalfspace s.μ := fun a => by
    have := s.hH.2.2 a; have := (s.s.w a).2
    simp only [positiveHalfspace, Set.mem_setOf_eq, Ne, Fin.ext_iff]; omega
  have periodVector3 : ∀ a, s.s.w a = 0 ↔ s.H.wt a ∉ (positiveHalfspace (-s.μ))ᶜ := fun a => by
    have := s.hH.2.2 a
    simp only [positiveHalfspace, Set.mem_compl_iff, Set.mem_setOf_eq, Fin.ext_iff, dotProduct_neg]; omega
  have hVecMulIff : ∀ a, E a ᵥ* D.pm y = E a ↔ E a ᵥ* (1 - D.pm y) = 0 := fun a => by rw [vecMul_sub, vecMul_one, sub_eq_zero, eq_comm]
  simp only [normProduct.Frame, r, ← s.hH.2.1, ← bracket_morphism_iff_ad, hWidthBound, periodVector3, hVecMulIff, v]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun x => ⟨fun i f => (e i).1 f x, fun i f => (e i).2 f x⟩⟩,
    fun f => ⟨f.1, f.2, f.3, f.4, fun i => ⟨fun a x => (f.5 x).1 i a, fun a x => (f.5 x).2 i a⟩⟩⟩
theorem Frame2.mul (f : Frame2 s y E) (a : Lie.isAutomorphismMatrix s.H.L g) (r : (g * E * D.bracket2 y').rank = s.s.m)
    (u : ∀ x, (g * E) *ᵥ D.bracket2 y' *ᵥ x ∈ supportedOn2 s.H ℂ (positiveHalfspace s.μ) ∧ (g * E) *ᵥ (1 - D.pm y') *ᵥ x ∈ supportedOn2 s.H ℂ (positiveHalfspace (-s.μ))ᶜ) : Frame2 s y' (g * E) :=
  ⟨fun v => by
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 a.1 v
    obtain ⟨w, rfl⟩ := f.mulVec_surjective w
    exact ⟨w, (mulVec_mulVec _ _ _).symm⟩, (bracket_morphism_iff_ad.2 a.2).mul f.lm, fun x => by
      rw [← f.ker, ← mulVec_mulVec, (mulVec_injective_of_isUnit a.1).eq_iff' (mulVec_zero _)], r, u⟩
theorem Frame2.powAct (f : Frame2 s y E) (a : Lie.isAutomorphismMatrix s.H.L g) {G G' : SquareMatrix D.n ℂ} (b : PureShimura2.L.harm D.L G) (e : G * G' = 1) (c : permutationTags y' = G *ᵥ permutationTags y)
    (k : g * E = E * G') : Frame2 s y' (g * E) := by
  have t : G' * D.complexAdjoint y' = D.complexAdjoint y * G' := by rw [Datum2.complexAdjoint, b.inv2 e, c, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; rfl
  have t2 : G' * D.complexAdjoint y' ^ 2 = D.complexAdjoint y ^ 2 * G' := SemiconjBy.pow_right t 2
  have p1 : G' * D.bracket2 y' = D.bracket2 y * G' := by simp [Datum2.bracket2, mul_add, add_mul, t, t2]
  have p2 : G' * (1 - D.pm y') = (1 - D.pm y) * G' := by simp [Datum2.pm, mul_sub, sub_mul, t, t2]
  refine f.mul a (by
    rw [k, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse e), f.rk]) fun x => ?_
  rw [k, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec x G', mulVec_mulVec x G', p1, p2, ← mulVec_mulVec, ← mulVec_mulVec]
  exact f.up _
theorem frame_projection_entries {H : WeightedLieData N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (f : RationalPeriodMap D.L H.L E) {z} (e : E *ᵥ (-I • permutationTags y) = z) (c : z ∈ zeroWeightSpace H) (x a) :
    (E *ᵥ D.bracket2 y *ᵥ x) a = (diagEntryForm H a z + diagEntryForm H a z ^ 2) / 2 * (E *ᵥ x) a ∧
      (E *ᵥ (1 - D.pm y) *ᵥ x) a = (2 + diagEntryForm H a z - diagEntryForm H a z ^ 2) / 2 * (E *ᵥ x) a := by
  have k : ∀ x, (E *ᵥ D.complexAdjoint y *ᵥ x) a = I * diagEntryForm H a z * (E *ᵥ x) a := fun x => by
    rw [mul_assoc, ← bracket_cartan_apply c, ← e, ← f, map_smul, LinearMap.smul_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    simp [bracket_apply, Datum2.complexAdjoint]
  simp only [Datum2.bracket2, Datum2.pm, sq, neg_mulVec, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, one_mulVec, mulVec_neg, mulVec_sub,
    mulVec_add, mulVec_smul, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k]
  exact ⟨by linear_combination (-(diagEntryForm H a z + diagEntryForm H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I,
    by linear_combination (-(diagEntryForm H a z - diagEntryForm H a z ^ 2) / 2 * (E *ᵥ x) a) * I_mul_I⟩
theorem Frame2.co (f : Frame2 s y E) (c : E *ᵥ (-I • permutationTags y) ∈ zeroWeightSpace s.H) : FiniteCoords s.H s.μ (E *ᵥ (-I • permutationTags y)) := by
  generalize e : E *ᵥ (-I • permutationTags y) = z at *
  have k : ∀ a, (s.H.wt a ⬝ᵥ s.μ ≤ 0 → diagEntryForm s.H a z + diagEntryForm s.H a z ^ 2 = 0) ∧ (s.H.wt a ⬝ᵥ s.μ < 0 → diagEntryForm s.H a z = -1) := fun a => by
    obtain ⟨x, u⟩ := f.mulVec_surjective (basisVec3 a)
    obtain ⟨p1, p2⟩ := frame_projection_entries f.lm e c x a
    rw [u, show basisVec3 a a = 1 from Pi.single_eq_same _ _] at p1 p2
    have : s.H.wt a ⬝ᵥ s.μ ≤ 0 → diagEntryForm s.H a z + diagEntryForm s.H a z ^ 2 = 0 := fun b => by linear_combination 2 * (f.up x).1 a b.not_gt - 2 * p1
    exact ⟨this, fun b => by linear_combination (f.up x).2 a (not_not.2 (not_mem_positiveHalfspace_neg_iff.not_right.2 b.not_ge)) - p2 + this b.le / 2⟩
  refine ⟨c, fun a => ?_⟩
  obtain ⟨b, u⟩ := SecondAuxIndex.of_equiv2 s.hH.1 a
  have v := k b
  rw [SecondAuxIndex.dotProduct_neg_of_add_eq_zero u, coord_neg_of_weights_sum_zero s.hH.1 c u] at v
  have := s.hH.2.2 a
  have := (s.s.w a).2
  rcases lt_trichotomy (s.H.wt a ⬝ᵥ s.μ) 0 with t | t | t
  · rw [(k a).2 t, show s.H.wt a ⬝ᵥ s.μ = -1 by omega]; simp
  · rw [t, Int.cast_zero]; linear_combination (k a).1 t.le / 2 - v.1 (by omega) / 2
  · rw [show s.H.wt a ⬝ᵥ s.μ = 1 by omega, Int.cast_one]; linear_combination -v.2 (by omega)

variable {𝔱 : RationalSubspace D.n} {H₀ : WeightedLieData D.n l₀} {P : SquareMatrix D.n ℂ}
namespace termModel
variable (d : termModel D 𝔱 H₀ P)
include d
theorem r : P * P⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 d.un)
theorem ignoreExtra : P⁻¹ * P = 1 := mul_eq_one_comm.1 d.r
theorem mulVec_inv_mulVec (x) : P *ᵥ P⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, d.r, one_mulVec]
theorem affineLineGrading (x) : P⁻¹ *ᵥ P *ᵥ x = x := by rw [mulVec_mulVec, d.ignoreExtra, one_mulVec]
theorem rational_period_map : RationalPeriodMap H₀.L D.L P := bracket_morphism_iff_ad.2 d.hm
theorem inv_mulVec_mem_zeroWeight {x} (h : x ∈ degreeBlock 𝔱) : P⁻¹ *ᵥ x ∈ zeroWeightSpace H₀ := (d.isActiveSlot _).1 ((d.mulVec_inv_mulVec x).symm ▸ h)
theorem hyPos (c : ℂ) : c • permutationTags D.y₀ ∈ degreeBlock 𝔱 := Submodule.smul_mem _ _ (M.mem_degreeBlock d.hundred_le_lam.1.2.2)
theorem mulVec_surjective (f : Frame2 s y E) : Function.Surjective (E * P).mulVec := fun v =>
  let ⟨w, e⟩ := f.mulVec_surjective v; ⟨P⁻¹ *ᵥ w, by rw [← mulVec_mulVec, d.mulVec_inv_mulVec, e]⟩
theorem compatible_projection_of_frame (f : Frame2 s y E) (c : ∀ a ∈ 𝔱, IsZeroWeightSupported s.H (E *ᵥ permutationTags (countable_algebraicClosure_rat a))) : IsCompatibleProjection s.H H₀ (E * P) :=
  ⟨s.hH.1, d.σ, bracket_morphism_iff_ad.1 (f.lm.mul d.rational_period_map), d.mulVec_surjective f, fun x a => mulVec_mulVec x E P ▸
    M.degreeBlock_le2 (W := (zeroWeightSpace s.H).comap E.mulVecLin) (fun t b => LT.ratToComplex_eq_ofReal t ▸ c t b) ((d.isActiveSlot x).2 a)⟩
theorem mulVec_mem_zero_weight {H : WeightedLieData N l} {E : Matrix (Fin N) (Fin D.n) ℂ} (q : IsCompatibleProjection H H₀ (E * P)) {x} (h : x ∈ degreeBlock 𝔱) : E *ᵥ x ∈ zeroWeightSpace H := by
  rw [← d.mulVec_inv_mulVec x, mulVec_mulVec]; exact q.isActiveSlot _ (d.inv_mulVec_mem_zeroWeight h)
theorem binaryEquiv (nil : IntegralSemisimpleConjugacy) (f : Frame2 s D.y₀ E) {b : Fin s.l → _} (hb : ∀ k, s.H.wt (b k) = Pi.single k 1) : ∃ g ∈ G s.H ⊤ (⊤ : Subring ℂ),
    Frame2 s D.y₀ (g * E) ∧ IsCompatibleProjection s.H H₀ (g * E * P) ∧ ∃ t : Fin s.l → _, ∀ k, (g * E * P) (b k) (t k) = 1 := by
  have σ := s.hH.1
  have γ := (exists_factorial_bound2 σ).1
  obtain ⟨k, hK, q⟩ := exists_cartan_surjection_conj nil σ d.σ (bracket_morphism_iff_ad.1 (f.lm.mul d.rational_period_map)) (d.mulVec_surjective f)
  rw [← Matrix.mul_assoc] at q
  have c := d.mulVec_mem_zero_weight q (d.hyPos (-I))
  have lm := (bracket_morphism_iff_ad.2 (γ.mem_lieAut_of_mem_G hK).2).mul f.lm
  have hSurj : ∀ v, ∃ x, (k * E) *ᵥ x = v := fun v => let ⟨x, e⟩ := q.mulVec_surjective v; ⟨P *ᵥ x, (mulVec_mulVec _ _ _).trans e⟩
  have p := frame_projection_entries lm rfl c
  have hCoordMem : ∀ a, diagEntryForm s.H a ((k * E) *ᵥ (-I • permutationTags D.y₀)) ∈ ({0, 1, -1} : Set ℂ) := fun a => by
    obtain ⟨x, e⟩ := hSurj (basisVec3 a)
    obtain ⟨m, u, v⟩ := LT.norm_charpoly_root_le D.mem (x := P *ᵥ basisVec3 (q.row a).choose) (fun z => basis_vec_ne_zero (by rw [← d.affineLineGrading (basisVec3 _), z, mulVec_zero])) (by
      rw [← d.mulVec_inv_mulVec (permutationTags _), ← bracket_apply, ← d.rational_period_map, bracket_cartan_basis (d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock d.hundred_le_lam.1.2.2)), mulVec_smul])
    rw [← d.mulVec_inv_mulVec (-I • _), mulVec_mulVec, ← q.partitionEntropy (d.inv_mulVec_mem_zeroWeight (d.hyPos _)) (q.row a).choose_spec, mulVec_smul, map_smul, v, smul_eq_mul, ← mul_assoc]
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by rw [abs_le] at u; omega
    all_goals simp
  generalize (k * E) *ᵥ (-I • permutationTags D.y₀) = z at *
  obtain ⟨ν, v⟩ := exists_weight_vector σ c fun a => by
    rcases hCoordMem a with t | t | t
    exacts [⟨0, by simpa using t⟩, ⟨1, by simpa using t⟩, ⟨-1, by simpa using t⟩]
  replace hCoordMem : ∀ a, s.H.wt a ⬝ᵥ ν = 0 ∨ s.H.wt a ⬝ᵥ ν = 1 ∨ s.H.wt a ⬝ᵥ ν = -1 := fun a => by
    have := hCoordMem a
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact_mod_cast this
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine s.μ
  obtain ⟨ρ', hRho, hRhoAux, -⟩ := σ.refine ν
  obtain ⟨k', hkAddTwo, e⟩ := SecondAuxIndex.G_le_units γ.toTaggedIndex hK
  obtain ⟨u, u1, w, ⟨hWidthBound, ω, periodVector3, -⟩, u', hU, rfl⟩ := γ.bruhat_decomposition (fun a b _ => r1 a b) (fun a b _ => hRho a b) hkAddTwo
  obtain ⟨x, x1, e1⟩ := SecondAuxIndex.exists_inv_mem γ.toTaggedIndex u1
  obtain ⟨x', hLeMul, e2⟩ := SecondAuxIndex.exists_inv_mem γ.toTaggedIndex hU
  have hX := mem_stabilizers_of_nonneg_graded (γ.U_le_heightSubmodule (C := natSmulCancels s.μ) (fun a _ b => r2 a b.2) x1).2
  have y2 := mem_stabilizers_of_nonneg_graded (γ.U_le_heightSubmodule (C := natSmulCancels ν) (fun a _ b => hRhoAux a b.2) hLeMul).2
  have key : ∀ a b, x' *ᵥ (k * E) *ᵥ a = (k * E) *ᵥ b → (w * k * E) *ᵥ a = x *ᵥ E *ᵥ b := fun a b t => by
    rw [← one_mulVec (E *ᵥ b), ← mul_eq_one_comm.1 e, ← mulVec_mulVec _ _ k, mulVec_mulVec b, ← t, mulVec_mulVec _ _ x', mul_assoc _ u', e2,
      mul_one, mulVec_mulVec _ x, ← mul_assoc, mul_eq_one_comm.1 e1, one_mul, mulVec_mulVec, Matrix.mul_assoc]
  have a1 := γ.mem_lieAut_of_mem_G (mul_mem hWidthBound hK)
  have f1 : Frame2 s D.y₀ (w * k * E) := f.mul a1 (by
    rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a1.1), f.rk]) fun a => by
      obtain ⟨b, t⟩ := hSurj (x' *ᵥ (k * E) *ᵥ D.bracket2 D.y₀ *ᵥ a)
      obtain ⟨b', t'⟩ := hSurj (x' *ᵥ (k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a)
      have m := y2.1 ((k * E) *ᵥ D.bracket2 D.y₀ *ᵥ a) fun i j => by
        rcases hCoordMem i with o | o | o <;> simp [(p a i).1, v, o, positiveHalfspace] at j ⊢
      have m' := y2.2 ((k * E) *ᵥ (1 - D.pm D.y₀) *ᵥ a) fun i j => by
        rcases hCoordMem i with o | o | o <;> simp [o, positiveHalfspace] at j
        norm_num [(p a i).2, v, o]
      rw [key _ (D.bracket2 D.y₀ *ᵥ b) (funext fun i => by
          have := m i
          rw [(p b i).1, t]
          rcases hCoordMem i with o | o | o <;> simp_all only [positiveHalfspace, Set.mem_setOf_eq] <;> norm_num at this ⊢ <;> exact this),
        key _ ((1 - D.pm D.y₀) *ᵥ b') (funext fun i => by
          have := m' i
          rw [(p b' i).2, t']
          rcases hCoordMem i with o | o | o <;> simp_all only [positiveHalfspace, Set.mem_setOf_eq, Set.mem_compl_iff, dotProduct_neg] <;> norm_num at this ⊢ <;>
            exact this)]
      exact ⟨hX.1 _ (f.up b).1, hX.2 _ (f.up b').2⟩
  have hQMul := q.mul (γ.mem_lieAut_of_mem_G hWidthBound) (mem_stabilizer_iff_entries_zero.2 fun a b i j => periodVector3 a b fun o => i (by rw [o, show s.H.wt b = 0 from j, map_zero]; rfl))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at hQMul
  choose t ht using hQMul.row
  obtain ⟨v', hInvUnit⟩ : ∃ v : Fin s.l → ℂˣ, ∀ j, v j * (w * k * E * P) (b j) (t (b j)) = 1 :=
    ⟨fun j => (Units.mk0 _ (ht (b j)))⁻¹, fun j => inv_mul_cancel₀ (ht (b j))⟩
  have t1 := SecondAuxIndex.torusElement_mem_torus (H := s.H) v'
  have a2 := γ.mem_lieAut_of_mem_G (T_le_G (Λ := ⊤) t1)
  have hMemT : ∀ T, torusElement2 s.H v' ∈ PrimeFieldClosure2 s.H ℂ T := fun T => mem_stabilizer_iff_entries_zero.2 fun a b i j =>
    diagonal_apply_ne _ fun o => i (o ▸ j)
  refine ⟨_, mul_mem (T_le_G t1) (mul_mem hWidthBound hK), ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ P]
  refine ⟨f1.mul a2 (by rw [Matrix.mul_assoc, rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a2.1), f1.rk]) fun a => ?_,
    hQMul.mul a2 (hMemT _), t ∘ b, fun j => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec _ (torusElement2 _ _)]
    exact ⟨hMemT _ _ (f1.up a).1, hMemT _ _ (f1.up a).2⟩
  · rw [torusElement2, diagonal_mul, hb, SecondAuxIndex.unitPow_single]
    exact hInvUnit j
theorem tor {g g' : SquareMatrix D.n ℂ} (a : RationalPeriodMap D.L D.L g) (e : g * g' = 1) (f : ∀ x ∈ degreeBlock 𝔱, g *ᵥ x = x) : ∃ u, g * P = P * torusElement2 H₀ u := by
  have h := bracket_morphism_iff_ad.1 ((d.rational_period_map.inv2 d.r).mul (a.mul d.rational_period_map))
  obtain ⟨y, m, -, r⟩ := reg2 d.σ
  obtain ⟨u, -, k⟩ := SecondAuxIndex.mem_torus_iff.1 ((exists_factorial_bound2 d.σ).2.tor (A := ⊤) h (g' := P⁻¹ * (g' * P)) (by
    rw [mul_assoc, mul_assoc, ← mul_assoc P, d.r, one_mul, ← mul_assoc g, e, one_mul, d.ignoreExtra]) (fun i j z => by_contra fun o => z
      (sub_eq_zero.2 (r _ _ ((mul_diagonal_comm_iff (d₀ := (diagEntryForm H₀ · y)) (d := (diagEntryForm H₀ · y))).1 (by
        rw [← ad_eq_diagonal_of_cartan m, h, ← mulVec_mulVec, ← mulVec_mulVec, f _ ((d.isActiveSlot y).2 m), d.affineLineGrading]) i j o).symm))) fun _ => trivial)
  exact ⟨u, by rw [← k, ← mul_assoc, d.r, one_mul]⟩
end termModel

end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
