/- Reading edition
Transports vectors, brackets, Killing forms and level data along field isomorphisms
coordinatewise, and extracts simple Killing factors and nilpotent witnesses used to derive
segment outputs for non-abelian weights.
-/

import P.PureShimura.M.MinusculeRepresentationSpectra
import P.PureShimura.F.FrobeniusValuationsOnComplexNumbers
import P.PureShimura.E.EquivariantProjectionLatticeLift
import P.PureShimura.P.PeriodRepresentationAlongDomain

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LT.A.K
open Matrix PureShimura2.L PureShimura2.Lie Complex Module
open PureShimura2.GeometricPointStabilizers (centralizerSet wt integerAdjointEigenspaceSum lieNormalizer SupportingConsequences center2 IsOptimalLieSubalgebra PrimitiveProjectionPairStatement)
variable {n : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ}

section
variable {K K' : Type} [Field K] [Field K'] (τ : K ≃+* K') {U V : centralizerSet n K} {a h x y : Vec2 n K}
def mapSemilinear : Vec2 n K →ₛₗ[τ.toRingHom] Vec2 n K' :=
  ⟨⟨fun x => τ ∘ x, fun _ _ => funext fun _ => map_add τ _ _⟩, fun _ _ => funext fun _ => map_mul τ _ _⟩
theorem coordMap_symm_apply (x : Vec2 n K) : mapSemilinear τ.symm (mapSemilinear τ x) = x := funext fun _ => τ.symm_apply_apply _
theorem coordMap_apply_symm (x : Vec2 n K') : mapSemilinear τ (mapSemilinear τ.symm x) = x := funext fun _ => τ.apply_symm_apply _
theorem coordMap_surjective2 : Function.Surjective (mapSemilinear (n := n) τ) := fun x => ⟨_, coordMap_apply_symm τ x⟩
theorem coordMap_eq_zero_iff : mapSemilinear τ x = 0 ↔ x = 0 := ⟨fun e => by rw [← coordMap_symm_apply τ x, e, map_zero], fun e => by rw [e, map_zero]⟩
theorem coordMap_mulVec (M : SquareMatrix n K) (x : Vec2 n K) : mapSemilinear τ (M *ᵥ x) = M.map τ *ᵥ mapSemilinear τ x := funext fun i =>
  show τ ((M *ᵥ x) i) = (M.map τ *ᵥ τ ∘ x) i by simp [mulVec, dotProduct]
theorem ad_coordMap (x : Vec2 n K) : ad L K' (mapSemilinear τ x) = (ad L K x).map τ := Matrix.ext fun i j =>
  show ad L K' (τ ∘ x) i j = _ by simp [ad, Matrix.sum_apply]
theorem ad_coordMap_mulVec (x y : Vec2 n K) : ad L K' (mapSemilinear τ x) *ᵥ mapSemilinear τ y = mapSemilinear τ (ad L K x *ᵥ y) := by rw [coordMap_mulVec, ad_coordMap]
theorem killing_coordMap (x y : Vec2 n K) : killingForm2 L (mapSemilinear τ x) (mapSemilinear τ y) = τ (killingForm2 L x y) :=
  show (τ ∘ x) ⬝ᵥ killingMatrix2 L K' *ᵥ (τ ∘ y) = τ (x ⬝ᵥ killingMatrix2 L K *ᵥ y) by simp [killingMatrix2, mulVec, dotProduct]
theorem coordMap_mem_zeroWeight (m : x ∈ integerAdjointEigenspaceSum L h) : mapSemilinear τ x ∈ integerAdjointEigenspaceSum L (mapSemilinear τ h) := Submodule.mem_comap.1 (weightSum_le_of_eigen _ (fun i _ v e => Submodule.mem_comap.2
  (mem_fullWeight_iff.2 (mem_weightSum_of_eigen (i := i) trivial (by rw [ad_coordMap_mulVec, e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])))) (mem_fullWeight_iff.1 m))
theorem coordMap_mem_zeroWeight_iff : mapSemilinear τ x ∈ integerAdjointEigenspaceSum L (mapSemilinear τ h) ↔ x ∈ integerAdjointEigenspaceSum L h := ⟨fun m => by simpa only [coordMap_symm_apply] using coordMap_mem_zeroWeight τ.symm m, coordMap_mem_zeroWeight τ⟩
theorem SameCharpolyInReps.map (e : SameCharpolyInReps L x y) : SameCharpolyInReps L (mapSemilinear τ x) (mapSemilinear τ y) := fun m ρ k => by
  obtain ⟨φ, f⟩ : ∃ φ : Vec2 n K →ₗ[K] SquareMatrix m K, ∀ v, φ v = τ.symm.toRingHom.mapMatrix (ρ (mapSemilinear τ v)) :=
    ⟨⟨⟨fun v => τ.symm.toRingHom.mapMatrix (ρ (mapSemilinear τ v)), fun u v => by simp only [map_add]⟩, fun c v => Matrix.ext fun i j =>
      show τ.symm (ρ (mapSemilinear τ (c • v)) i j) = c * τ.symm (ρ (mapSemilinear τ v) i j) by
        rw [map_smulₛₗ, map_smul]; exact (map_mul τ.symm _ _).trans (congrArg (· * _) (τ.symm_apply_apply c))⟩, fun _ => rfl⟩
  have := e m φ fun u v => by rw [f, f, f, monoElt, ← ad_coordMap_mulVec, ← monoElt, k, map_sub, map_mul, map_mul]
  rw [f, f, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, charpoly_map, charpoly_map] at this
  exact Polynomial.map_injective _ τ.symm.injective this
variable (L U V a) in
structure isDefinedAtLevel (ε : SquareMatrix n K) : Prop where
  pr : ∀ x, ε *ᵥ x ∈ U ∧ (x ∈ U → ε *ᵥ x = x) ∧ ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y
  min : ∀ W : centralizerSet n K, (∀ x y, y ∈ W → ad L K x *ᵥ y ∈ W) → ∀ w, w ∈ W → w ∈ U → w = 0 ∨ ∀ x, x ∈ U → x ∈ W
  le : (∀ x, x ∈ V → x ∈ U) ∧ (¬ ∀ x, x ∈ U → x ∈ V) ∧ a ∈ U ∧ ∀ x y, x ∈ V → y ∈ V → ad L K x *ᵥ y ∈ V
  nd : ∀ x, x ∈ V → (∀ y, y ∈ V → killingForm2 L x y = 0) → x = 0
  exists_fourth_roots : ∀ x, (ad L K a *ᵥ ad L K a *ᵥ x = 0 → ad L K a *ᵥ x = 0) ∧
    ∀ y, x ∈ U → ad L K a *ᵥ x = 0 → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0
  hMaxSpectrum : ∀ x, x ∈ V → (∀ y, y ∈ V → ad L K a *ᵥ y = 0 → ad L K x *ᵥ y = 0) → ad L K a *ᵥ x = 0
  sp : ∀ W : centralizerSet n K, (∀ s, s ∈ V → ad L K a *ᵥ s = 0 → (∀ v, v ∈ integerAdjointEigenspaceSum L s) → s ∈ W) → ∀ x, x ∈ V → ad L K a *ᵥ x = 0 → x ∈ W
theorem isDefinedAtLevel.map {ε : SquareMatrix n K} (p : isDefinedAtLevel L U V a ε) : isDefinedAtLevel L (U.comap (mapSemilinear τ.symm)) (V.comap (mapSemilinear τ.symm)) (mapSemilinear τ a) (ε.map τ) := by
  refine ⟨?_, fun W => ?_, ?_, ?_, ?_, ?_, fun W => ?_⟩ <;>
    simp only [(coordMap_surjective2 τ).forall, Submodule.mem_comap, ad_coordMap_mulVec, ← coordMap_mulVec τ ε, coordMap_symm_apply, coordMap_eq_zero_iff, killing_coordMap, coordMap_mem_zeroWeight_iff, map_eq_zero]
  exacts [fun x => ⟨(p.pr x).1, fun m => congrArg _ ((p.pr x).2.1 m), fun y => congrArg _ ((p.pr x).2.2 y)⟩,
    p.min (W.comap (mapSemilinear τ)), p.le, p.nd, p.exists_fourth_roots, p.hMaxSpectrum, p.sp (W.comap (mapSemilinear τ))]
theorem isDefinedAtLevel.monoElt {ε : SquareMatrix n K} (p : isDefinedAtLevel L U V a ε) (x y : Vec2 n K) : ad L K (ε *ᵥ x) *ᵥ y = ε *ᵥ ad L K x *ᵥ y := by
  rw [ad_mul_vec_antisymm, ← (p.pr y).2.2, ad_mul_vec_antisymm x, mulVec_neg]
theorem isDefinedAtLevel.mulVec_ad_eq {ε : SquareMatrix n K} (p : isDefinedAtLevel L U V a ε) (x y : Vec2 n K) : ε *ᵥ ad L K x *ᵥ y = ad L K (ε *ᵥ x) *ᵥ ε *ᵥ y := by
  rw [p.monoElt, (p.pr x).2.2, (p.pr x).2.2, (p.pr _).2.1 (p.pr y).1]
theorem isDefinedAtLevel.id2 {ε : SquareMatrix n K} (p : isDefinedAtLevel L U V a ε) : IsAdStable L U := fun x y m => by rw [← (p.pr y).2.1 m, ← (p.pr x).2.2]; exact (p.pr _).1
variable (L U V a) in
def SegmentOutputs : Prop := ∃ x, x ∈ V ∧ ad L K a *ᵥ x = 0 ∧ (¬ ∀ v, v ∈ U → v ∈ integerAdjointEigenspaceSum L x) ∧ ∃ W : centralizerSet n K, (∀ v, v ∈ W → v ∈ U ∧ v ∈ integerAdjointEigenspaceSum L x) ∧
  (∀ u v, u ∈ V → v ∈ W → ad L K u *ᵥ v ∈ W) ∧ ∃ z, z ∈ W ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z)
theorem SegmentOutputs.map (o : SegmentOutputs L (U.comap (mapSemilinear τ.symm)) (V.comap (mapSemilinear τ.symm)) (mapSemilinear τ a)) : SegmentOutputs L U V a := by
  simp only [SegmentOutputs, (coordMap_surjective2 τ).forall, (coordMap_surjective2 τ).exists, Submodule.mem_comap, ad_coordMap_mulVec, coordMap_symm_apply, coordMap_eq_zero_iff, coordMap_mem_zeroWeight_iff] at o
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n, W, hWidthBound, hEntryBound20, z, hOneLeZ2, dvd_of_hat_eq_zero, hXSpec⟩ := o
  exact ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n, W.comap (mapSemilinear τ), hWidthBound, hEntryBound20, z, hOneLeZ2, dvd_of_hat_eq_zero, (IsNilpotent.map_iff τ.mapMatrix.injective).1 (by rwa [ad_coordMap] at hXSpec)⟩
variable [CharZero K] [IsAlgClosed K] (hIndexJ : J ∈ periodPoints2 L)
include hIndexJ
theorem exists_nilpotent_of_nonzero_bracket (s : ∀ v ∈ V, ad L K x *ᵥ v ∈ V) (m : x ∈ V) (m' : y ∈ V) (d : ad L K x *ᵥ y ≠ 0) :
    ∃ z, z ∈ V ∧ ¬ z = 0 ∧ IsNilpotent (ad L K z) := by
  have hEigenNilp : ∀ (w v : Vec2 n K) (μ : K), μ ≠ 0 → ad L K w *ᵥ v = μ • v → IsNilpotent (ad L K v) := fun w v μ m e =>
    ad_nilpotent_of_positive_weights (h := μ⁻¹ • w) (mem_weightSum_of_eigen (i := 1) one_pos (by rw [ad_smul, smul_mulVec, e, inv_smul_smul₀ m, Int.cast_one, one_smul]))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, μ, e⟩ := exists_eigenvector_in_invariant (A := ad L K x) (W := V.map (ad L K x).mulVecLin)
    (by rintro _ ⟨u, g, rfl⟩; exact ⟨_, s u g, rfl⟩) ⟨y, m', rfl⟩ d
  rw [mulVecLin_apply] at u0 e
  by_cases k : IsNilpotent (ad L K x)
  · exact ⟨x, m, fun z => d (by rw [z, ad_zero, zero_mulVec]), k⟩
  refine ⟨_, s u u1, u0, (eq_or_ne μ 0).elim (fun z => isNilpotent_ad_of_killing_orth hIndexJ (N := K ∙ x) (fun v f => ?_) fun w f => ?_) fun z => hEigenNilp x _ μ z e⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 f
    rw [mulVec_smul, ad_swap_eq_zero (e.trans (by rw [z, zero_smul])), smul_zero]; exact zero_mem _
  · obtain ⟨t, g⟩ := Submodule.mem_span_singleton.1 (f x (Submodule.mem_span_singleton_self x))
    obtain rfl : t = 0 := by_contra fun z => k (hEigenNilp w x t z g.symm)
    rw [← neg_eq_zero, ← killing_ad_mulVec_left, ad_swap_eq_zero (g.symm.trans (zero_smul K x)), zero_dotProduct]
theorem exists_level_projection {ε : SquareMatrix n K} (e1 : ε * ε = ε) (e2 : ∀ a, ε * ad L K a = ad L K a * ε) (e3 : SupportingConsequences L (LinearMap.range ε.mulVecLin))
    (haMem14 : a ∈ LinearMap.range ε.mulVecLin) (H : IsOptimalLieSubalgebra L (LinearMap.range ε.mulVecLin) U a h V) :
    ∃ c, isDefinedAtLevel L (LinearMap.range ε.mulVecLin) V c ε ∧ ∀ x, x ∈ center2 L (LinearMap.range ε.mulVecLin) a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := by
  classical
  have pr : ∀ x, ε *ᵥ x ∈ LinearMap.range ε.mulVecLin ∧ (x ∈ LinearMap.range ε.mulVecLin → ε *ᵥ x = x) ∧
      ∀ y, ε *ᵥ ad L K x *ᵥ y = ad L K x *ᵥ ε *ᵥ y := fun x => ⟨⟨x, rfl⟩, fun ⟨y, e⟩ => by
    rw [← e, mulVecLin_apply, mulVec_mulVec, e1], fun y => by rw [mulVec_mulVec, e2, mulVec_mulVec]⟩
  generalize LinearMap.range ε.mulVecLin = I at *
  obtain ⟨⟨-, -, v1, v2, s⟩, -, nd, sp, tor, it⟩ := H
  have i := normalizer_eq_top_iff_ideal.1 e3.prop.2
  obtain ⟨_, ⟨b, hbMem, rfl⟩, hMaxSpectrum⟩ := Set.exists_max_image ((fun b => (spectrum K (ad L K b)).ncard) '' (I ⊓ LinearMap.ker (bracketBilin L a) : centralizerSet n K))
    id ((Set.finite_le_nat (Fintype.card (Fin n))).subset (by
      rintro _ ⟨b, -, rfl⟩
      refine (Set.ncard_le_ncard (t := (ad L K b).charpoly.roots.toFinset) fun μ f => Multiset.mem_toFinset.2 ((Polynomial.mem_roots
        (charpoly_monic _).ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 f))).trans ?_
      rw [Set.ncard_coe_finset, ← charpoly_natDegree_eq_dim (ad L K b)]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))) ⟨_, 0, zero_mem _, rfl⟩
  obtain ⟨c, c1, c2, hcSpec⟩ := exists_jordan_semisimple_part hIndexJ b
  have hAdCA : ad L K c *ᵥ a = 0 := ad_eq_zero_of_mem_adjoin hIndexJ c1 (ad_swap_eq_zero hbMem.2)
  have hAux := mem_of_ad_mem_adjoin hIndexJ i hbMem.1 c1
  obtain ⟨M, m1, rho_inv_mul_rho⟩ := (diagonalizable_of_separable_minpoly sp).exists_iterated_contraction
  have k : ∀ x ∈ I, ad L K a *ᵥ x = 0 → ad L K c *ᵥ x = 0 → x ∈ adjoinCentralizer L I c := fun x f g g' => by
    obtain ⟨t, t1, -, t2⟩ := exists_semisimple_component hIndexJ i c2 (subalg := I ⊓ LinearMap.ker (bracketBilin L a)) inf_le_left ⟨hAux, ad_swap_eq_zero hAdCA⟩ (fun y f =>
      (hMaxSpectrum _ ⟨y, f, rfl⟩).trans_eq (congrArg Set.ncard (Set.ext fun μ => by
        simp only [mem_spectrum_iff_isRoot_charpoly, (sameCharpoly_of_nilpotent_commuting hIndexJ (ad_eq_zero_of_mem_adjoin hIndexJ c1 (ad_mulVec_self b)) hcSpec).ad]))) (fun y f => ⟨i c y f.1,
      show ad L K a *ᵥ ad L K c *ᵥ y = 0 by
        rw [base_scale_input, ad_swap_eq_zero hAdCA, show ad L K a *ᵥ y = 0 from f.2, ad_zero, zero_mulVec, mulVec_zero, add_zero]⟩) x
      (Submodule.mem_sup_left ⟨f, g⟩) g'
    rwa [sub_eq_zero.1 (killing_nondegenerate_on_ideal hIndexJ i _ (sub_mem f t1.1) fun y o => ?_)]
    rw [killing_symm2, ← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), map_add, LinearMap.add_apply, t2 _ (Submodule.mem_sup_left
      ⟨sub_mem o (diagonal_equalizer_stable m1 (i a) _ (i a y o)), (rho_inv_mul_rho y).1⟩), (rho_inv_mul_rho y).2, killingForm_ad_skew2, mulVec_sub, g, ad_swap_eq_zero (ad_eq_zero_of_mem_adjoin hIndexJ t1.2 hAdCA)]
    simp
  have ac : ∀ x, ad L K c *ᵥ x = 0 → ad L K a *ᵥ x = 0 := fun x => ad_eq_zero_of_mem_adjoin hIndexJ (k a haMem14 (ad_mulVec_self a) hAdCA).2
  have q : ∀ x, x ∈ center2 L I a ↔ x ∈ V ∧ ad L K c *ᵥ x = 0 := fun x => ⟨fun f => ⟨((tor x).1 f).1, ad_swap_eq_zero (ad_eq_zero_of_mem_adjoin hIndexJ f.2 (ad_swap_eq_zero hAdCA))⟩,
    fun f => (tor x).2 ⟨f.1, ac x f.2⟩⟩
  obtain ⟨N, -, hNEq⟩ := c2.inv2 0
  simp only [zero_smul, sub_zero] at hNEq
  exact ⟨c, ⟨pr, fun W f w g g' => (em _).imp_right fun z x o => (e3.le_of_le (y := W ⊓ I) ⟨fun e => z (e.le ⟨g, g'⟩),
    normalizer_eq_top_iff_ideal.2 fun x y e => ⟨f x y e.1, i x y e.2⟩⟩ inf_le_right o).1, ⟨fun x f => (v1 f).1, fun f => v2 (le_antisymm
      (v1.trans inf_le_left) f), hAux, fun x y f g => s x f y g⟩, nd, fun x => ⟨fun f => by rw [← hNEq, f, mulVec_zero],
    fun y f g => ad_eq_zero_of_mem_adjoin hIndexJ (k x f (ac x g) g).2⟩, fun x f g => ((q x).1 ((tor x).2 ⟨f, ad_swap_eq_zero (g a
      ((tor a).1 ⟨haMem14, Algebra.self_mem_adjoin_singleton K _⟩).1 hAdCA)⟩)).2, fun W f x g g' => Submodule.span_le.2
    (fun t o => f t ((q t).1 o.1).1 ((q t).1 o.1).2 (Submodule.eq_top_iff'.1 o.2)) (it ((q x).2 ⟨g, g'⟩))⟩, q⟩
end

section
open LieAlgebra
variable (hIndexJ : J ∈ periodPoints2 L) {U V : centralizerSet n ℂ} {a : Vec2 n ℂ} {ε : SquareMatrix n ℂ} (p : isDefinedAtLevel L U V a ε)
include hIndexJ p
theorem exists_simple_killing_factor {w : Vec2 n ℂ} (ne : ε *ᵥ w ≠ 0) : ∃ (G : Type) (_ : LieRing G) (_ : LieAlgebra ℂ G) (_ : FiniteDimensional ℂ G)
    (_ : IsSimple ℂ G) (_ : IsKilling ℂ G) (j : G →ₗ[ℂ] Vec2 n ℂ) (π : Vec2 n ℂ →ₗ[ℂ] G), (∀ x, π (j x) = x) ∧ (∀ v, j (π v) = ε *ᵥ v) ∧
      (∀ x y, j ⁅x, y⁆ = PureShimura2.ad L ℂ (j x) *ᵥ j y) ∧ ∀ x y, killingForm ℂ G x y = killingForm2 L (j x) (j y) := by
  letI := LT.hModLoc L ℂ
  letI := LT.la L ℂ
  have := isKilling_of_period L ℂ hIndexJ
  let G : LieIdeal ℂ (Vec2 n ℂ) := ⟨U, fun {x y} => p.id2 x y⟩
  let π : Vec2 n ℂ →ₗ[ℂ] G := ε.mulVecLin.codRestrict U fun x => (p.pr x).1
  have hPiId : ∀ x : G, π x = x := fun x => Subtype.ext ((p.pr _).2.1 x.2)
  have hBracketCompat : ∀ x y, π (PureShimura2.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => Subtype.ext (p.mulVec_ad_eq x y)
  have hCenterZero : ∀ x : G, (∀ y : G, ⁅x, y⁆ = 0) → x.1 = 0 := fun x f => eq_zero_of_central_in_ideal hIndexJ p.id2 x.2 fun y g => congrArg Subtype.val (f ⟨y, g⟩)
  have : IsSimple ℂ G := ⟨fun N => or_iff_not_imp_left.2 fun z => by
    obtain ⟨w, hWidthBound, hwNeZero⟩ : ∃ w ∈ N, w ≠ 0 := by simpa [LieSubmodule.eq_bot_iff] using z
    refine eq_top_iff.2 fun x _ => hPiId x ▸ (p.min (N.toSubmodule.comap π) (fun x y f => show π _ ∈ N by
      rw [hBracketCompat]; exact N.lie_mem f) w (show π _ ∈ N by rwa [hPiId]) w.2).resolve_left (fun f => hwNeZero (Subtype.ext f)) x x.2,
    fun f => ne (hCenterZero (π _) (f.trivial _))⟩
  exact ⟨G, inferInstance, inferInstance, inferInstance, this, Top.U.lieIdeal_isKilling G, U.subtype, π, hPiId, fun _ => rfl, fun _ _ => rfl,
    fun x y => (LinearMap.congr_fun₂ (G.killingForm_eq ℂ _) x y).trans (killingForm_eq_killingMatrix L ℂ _ _)⟩
theorem spectrum_cube_eq_self (σ : IsIntegralAutomorph) {c : ℂ} (e : c ∈ spectrum ℂ (PureShimura2.ad L ℂ (ε *ᵥ S σ (-I • permutationTags J)))) : c ^ 3 = c := by
  obtain ⟨v, v0, g⟩ := mem_spectrum_iff_exists_eigenvector2.1 e
  have t : ∀ v, B L (-I • permutationTags J) (B L (-I • permutationTags J) (B L (-I • permutationTags J) v)) = B L (-I • permutationTags J) v := fun v => by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [bracket_apply, bracket_apply, bracket_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three' (PureShimura2.ad L ℂ _), ad_complex_cube hIndexJ, neg_mulVec, neg_mul_neg, I_mul_I]; module
  have t := congrArg (fun w => ε *ᵥ S σ w) (t (S σ.symm v))
  simp only [galoisMap_bracket, galoisMap_galoisMap_symm] at t
  rw [bracket_apply, bracket_apply, bracket_apply, p.mulVec_ad_eq, p.mulVec_ad_eq, ← p.monoElt, g, mulVec_smul, g, mulVec_smul, mulVec_smul, g, smul_smul, smul_smul] at t
  exact (pow_three' c).trans (smul_left_injective ℂ v0 t)
theorem segment_outputs_of_nonabelian (hModLoc : NormalizedKillingSubalgebraExists) (hFinMod : DefiningMatrixHeightBound) {E r} {A : Matrix (Fin r) (Fin r) ℤ} (P : RationalSlTwoFrame L J E A ⊤) (cm : IsSpecialPoint E)
    (add7 : ¬ Ab A (Set.range P.μ)) {σ₀ : IsIntegralAutomorph} (u : P.μ σ₀ ≠ 0) (ne : ∀ i, ε *ᵥ P.e i ≠ 0)
    (e : ∀ σ, ∃ x, x ∈ V ∧ PureShimura2.ad L ℂ a *ᵥ x = 0 ∧ SameCharpolyInReps L (ε *ᵥ S σ (-I • permutationTags J)) x) : SegmentOutputs L U V a := by
  obtain ⟨G, _, _, _, _, _, j, π, hFirstCond, hJPi, hBracket, hLieHom⟩ := exists_simple_killing_factor hIndexJ p (ne ⟨0, P.isActiveSlot.2⟩)
  have inj : Function.Injective j := Function.LeftInverse.injective hFirstCond
  have hJZeroIff : ∀ x, j x = 0 ↔ x = 0 := fun x => map_eq_zero_iff j inj
  have hJMemU : ∀ x, j x ∈ U := fun x => by rw [← hFirstCond x, hJPi]; exact (p.pr _).1
  have hJSurjU : ∀ v ∈ U, ∃ x, j x = v := fun v f => ⟨π v, (hJPi v).trans ((p.pr v).2.1 f)⟩
  have hBracketCompat : ∀ x y, π (PureShimura2.ad L ℂ x *ᵥ y) = ⁅π x, π y⁆ := fun x y => inj (by rw [hBracket, hJPi, hJPi, hJPi, p.mulVec_ad_eq])
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ G, ∀ x, x ∈ H ↔ PureShimura2.ad L ℂ a *ᵥ j x = 0 := ⟨⟨LinearMap.ker (bracketBilin L a ∘ₗ j), fun {x y} f g =>
    show PureShimura2.ad L ℂ a *ᵥ j ⁅x, y⁆ = 0 by rw [hBracket, (p.exists_fourth_roots (j x)).2 (j y) (hJMemU x) f g, mulVec_zero]⟩, fun _ => Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LieSubalgebra ℂ G, ∀ x, x ∈ W ↔ j x ∈ V := ⟨⟨V.comap j, fun {x y} f g =>
    show j ⁅x, y⁆ ∈ V by rw [hBracket]; exact p.le.2.2.2 _ _ f g⟩, fun _ => Iff.rfl⟩
  have hi : ∀ x, x ∈ W ⊓ H ↔ j x ∈ V ∧ PureShimura2.ad L ℂ a *ᵥ j x = 0 := fun x => by rw [LieSubalgebra.mem_inf, hW, hH]
  obtain ⟨k, ⟨b⟩⟩ := exists_basis2 (H := H) (fun x f y g => (hJZeroIff _).1 ((hBracket x y).trans ((p.exists_fourth_roots _).2 _ (hJMemU x) ((hH x).1 f) ((hH y).1 g))))
    fun y f => by
      obtain ⟨c, rfl⟩ := hJSurjU a p.le.2.2.1
      exact (hH y).2 ((p.exists_fourth_roots _).1 (by rw [← hBracket, ← hBracket, f c ((hH c).2 (ad_mulVec_self _)), map_zero]))
  have hMemIff : ∀ x v, v ∈ adIntEigenspaceSum x ↔ j v ∈ integerAdjointEigenspaceSum L (j x) := fun x v => ⟨fun f => Submodule.mem_comap.1 (iSup_le (a := (integerAdjointEigenspaceSum L (j x)).comap j)
    (fun i w g => Submodule.mem_comap.2 (mem_fullWeight_iff.2 (mem_weightSum_of_eigen (i := i) trivial (by
      rw [← hBracket, ← map_smul]; exact congrArg j (End.mem_eigenspace_iff.1 g))))) f), fun f => by
    rw [← hFirstCond v]
    exact Submodule.mem_comap.1 (weightSum_le_of_eigen _ (fun i _ w g => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i
      (End.mem_eigenspace_iff.2 (by rw [ad_apply, ← hFirstCond x, ← hBracketCompat, g, map_smul])))) (mem_fullWeight_iff.1 f))⟩
  have e' : ∀ σ, ∃ x ∈ W ⊓ H, SameCharpolyInReps L (ε *ᵥ S σ (-I • permutationTags J)) (j x) := fun σ => by
    obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := e σ
    obtain ⟨x, rfl⟩ := hJSurjU x (p.le.1 x x1)
    exact ⟨x, (hi x).2 ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux⟩, cubic_constant_bound_le_n⟩
  choose x x1 cubic_constant_bound_le_n using e'
  have sp : ∀ σ c, c ∈ spectrum ℂ (PureShimura2.ad L ℂ (j (x σ))) ↔ c ∈ spectrum ℂ (PureShimura2.ad L ℂ (ε *ᵥ S σ (-I • permutationTags J))) := fun σ c => by
    simp only [mem_spectrum_iff_isRoot_charpoly, (cubic_constant_bound_le_n σ).ad]
  choose μ m1 rho_inv_mul_rho base_ad_cube_mul_vec using fun σ => exists_weights_of_cube_eq b ⟨x σ, (x1 σ).2⟩ fun c y hcy f =>
    spectrum_cube_eq_self hIndexJ p σ ((sp σ c).1 (mem_spectrum_iff_exists_eigenvector2.2 ⟨j y, mt (hJZeroIff y).1 hcy, by rw [← hBracket, f, map_smul]⟩))
  have nd : ∀ σ, μ σ ∈ realizedDominantWeights b W := fun σ => ⟨m1 σ, _, x1 σ, rho_inv_mul_rho σ⟩
  have red : IntegralChangeOfBasis H W := by
    refine ⟨fun y f g => (hJZeroIff y).1 (p.nd _ ((hW y).1 f) fun z o => ?_), fun y f g => (hH y).2 (p.hMaxSpectrum _ ((hW y).1 f) fun z o o' => ?_),
      fun y f => ?_⟩
    · obtain ⟨z, rfl⟩ := hJSurjU z (p.le.1 z o)
      exact (hLieHom y z).symm.trans (g z ((hW z).2 o))
    · obtain ⟨z, rfl⟩ := hJSurjU z (p.le.1 z o)
      rw [← hBracket, g z ((hi z).2 ⟨o, o'⟩), map_zero]
    · rw [← hFirstCond y]
      refine Submodule.mem_comap.1 (p.sp _ (fun z o o' g => ?_) _ ((hi y).1 f).1 ((hi y).1 f).2)
      obtain ⟨z, rfl⟩ := hJSurjU z (p.le.1 z o)
      rw [Submodule.mem_comap, hFirstCond]
      exact Submodule.subset_span ⟨(hi z).2 ⟨o, o'⟩, Submodule.eq_top_iff'.2 fun v => (hMemIff z v).2 (g _)⟩
  obtain ⟨y, hyMem, hyNeZero, s, s1, s2, hsSpec, hsBound⟩ := hModLoc G H k b W red (fun z => p.le.2.1 fun y f => by
      obtain ⟨y, rfl⟩ := hJSurjU y f
      exact (hW y).1 (z.ge (LieSubalgebra.mem_top y))) ⟨_, nd σ₀.symm, fun z => u (funext fun i => by
      obtain ⟨v, v0, g⟩ := mem_spectrum_iff_exists_eigenvector2.1 ((sp σ₀.symm (P.μ σ₀ i)).2 (mem_spectrum_iff_exists_eigenvector2.2 ⟨_, ne i, by
        rw [← p.mulVec_ad_eq, ← bracket_apply, (spliceComm P cm σ₀ i).1, mulVec_smul]⟩))
      rw [← hFirstCond (x _), hJPi, p.monoElt, ← hJPi, hBracketCompat, hFirstCond, base_ad_cube_mul_vec _ z, map_zero] at g
      exact Int.cast_eq_zero.1 ((smul_eq_zero.1 g.symm).resolve_right v0))⟩ fun ⟨ϖ, w, t⟩ => by
      obtain ⟨l, ρ, r1, r2, hRhoSpec⟩ := exists_faithful_rep_spectral_gap b hFinMod w
      have hRhoBracket : ∀ u v, (ρ ∘ₗ π) (PureShimura2.ad L ℂ u *ᵥ v) = (ρ ∘ₗ π) u * (ρ ∘ₗ π) v - (ρ ∘ₗ π) v * (ρ ∘ₗ π) u := fun u v =>
        (congrArg ρ (hBracketCompat u v)).trans (r1 _ _)
      refine add7 (weights_ab_of_rep P cm (ρ ∘ₗ π) (fun u v => (hRhoBracket u v).symm) (fun i z => ne i ((hJPi _).symm.trans ((hJZeroIff _).2 (r2 _ z)))) u fun σ => ?_)
      have f := hRhoSpec _ (x1 σ).2 _ (rho_inv_mul_rho σ) (t _ (nd σ))
      have g := cubic_constant_bound_le_n σ l _ hRhoBracket
      rw [← hJPi, LinearMap.comp_apply, LinearMap.comp_apply, hFirstCond, hFirstCond] at g
      simpa only [AuxiliaryBounds, mem_spectrum_iff_isRoot_charpoly, ← g, LinearMap.comp_apply] using f
  obtain ⟨z, w, d⟩ : ∃ z w : s, ⁅z, w⁆ ≠ 0 := by
    by_contra! c
    exact s1 ((LieSubalgebra.eq_bot_iff s).2 fun z f => congrArg Subtype.val ((IsKilling.ker_killingForm_eq_bot ℂ s).le
      (x := ⟨z, f⟩) (LinearMap.ext fun w => by
        rw [killingForm_apply_apply, show LieAlgebra.ad ℂ s _ = 0 from LinearMap.ext (c _)]; simp)))
  refine ⟨j y, ((hi y).1 hyMem).1, ((hi y).1 hyMem).2, fun f => hyNeZero (Submodule.eq_top_iff'.2 fun v => (hMemIff y v).2 (f _ (hJMemU v))),
    s.toSubmodule.map j, ?_, ?_, exists_nilpotent_of_nonzero_bracket hIndexJ ?_ ⟨_, z.2, rfl⟩ ⟨_, w.2, rfl⟩ fun f => d (Subtype.ext ((hJZeroIff _).1 ((hBracket _ _).trans f)))⟩
  · rintro _ ⟨v, f, rfl⟩
    exact ⟨hJMemU v, (hMemIff y v).1 (hsBound f)⟩
  · rintro u _ f ⟨v, g, rfl⟩
    obtain ⟨u, rfl⟩ := hJSurjU u (p.le.1 u f)
    exact ⟨_, (s.mem_normalizer_iff _).1 (hsSpec ((hW u).2 f)) v g, hBracket u v⟩
  · rintro _ ⟨v, g, rfl⟩
    exact ⟨_, s.lie_mem z.2 g, hBracket _ v⟩
end

variable {D : Datum2}
open scoped Matrix.Norms.Operator in
theorem same_charpoly_exp_conj {Z : Vec2 D.n ℂ} (e : ad D.L ℂ Z ^ 3 = 0) (v : Vec2 D.n ℂ) : SameCharpolyInReps D.L (D.e2 Z *ᵥ v) v := fun m ρ k => by
  have z : monoElt D.L ℂ Z (monoElt D.L ℂ Z (monoElt D.L ℂ Z v)) = 0 := by
    rw [monoElt, monoElt, monoElt, mulVec_mulVec, mulVec_mulVec, ← pow_three', e, zero_mulVec]
  have := ode_mem_invariant (ρ Z) (φ := fun t : ℂ => ρ v + t • ρ (monoElt D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • ρ (monoElt D.L ℂ Z (monoElt D.L ℂ Z v))) fun t =>
    ((((hasDerivAt_id' t).smul_const _).const_add _).fun_add (((hasDerivAt_pow 2 t).const_mul (2 : ℂ)⁻¹).smul_const _)).congr_deriv (by
      have a := k Z (monoElt D.L ℂ Z (monoElt D.L ℂ Z v))
      rw [z, map_zero] at a
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) k Z v + t • k Z (monoElt D.L ℂ Z v) + ((2 : ℂ)⁻¹ * t ^ 2) • a)
  simp only [one_smul, one_pow, mul_one, zero_smul, zero_pow two_ne_zero, mul_zero, add_zero] at this
  rw [← this, charpoly_mul_comm, ← mul_assoc, mul_eq_one_comm.1 (exp_neg_mul_exp ℂ (ρ Z)), one_mul, Datum2.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, map_add, map_add, map_smul]; rfl
theorem same_charpoly_domain_points {x y : Vec2 D.n ℝ} (a : x ∈ D.X) (b : y ∈ D.X) : SameCharpolyInReps D.L (-I • permutationTags y) (-I • permutationTags x) := by
  obtain ⟨v, c, rfl⟩ := (hermitianDomain_complexModel_eq_image (mem_periods_of_mem_domain b)).1.le ((component_eq_domain b).ge a)
  refine (sameCharpoly_of_positive_shift (y := -I • (permutationTags y + I • residue_partition_sum_mem D.L y v)) (h := I • permutationTags y) (mem_of_ad_kernel le_rfl (by
    rw [ad_smul, smul_mulVec, mulVec_smul, ad_mulVec_self, smul_zero, smul_zero])) ?_).symm.trans (sameCharpoly_of_positive_shift (mem_of_ad_kernel le_rfl (ad_mulVec_self _)) ?_)
  · rw [← smul_sub, add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_weightSum_of_eigen (i := 1) one_pos ?_))
    rw [ad_smul, smul_mulVec, show ad D.L ℂ (permutationTags y) *ᵥ _ = _ from residue_eigen_negI c.1, smul_smul]; simp
  · rw [← smul_sub, ← neg_sub]
    refine Submodule.smul_mem _ _ (neg_mem (mem_weightSum_of_eigen (i := 1) one_pos ?_))
    rw [ad_smul, smul_mulVec, show ad D.L ℂ (permutationTags _) *ᵥ _ = _ from cayley_shift_eigen (mem_periods_of_mem_domain b) c, smul_smul]; simp

theorem primitive_projection_pair_holds (l1 : Siegel2.coefficientNorm2) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) (fix_advice : boundedFullFrameExists) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (hFinMod : DefiningMatrixHeightBound) (hModLoc : NormalizedKillingSubalgebraExists) : PrimitiveProjectionPairStatement := by
  intro D l _ ε U a haMem14 h V y hy hVSpec hStep ⟨e1, e2, e3⟩ H ht
  obtain ⟨J, hFirstCond, E, r, A, cm, P, -⟩ := fix_advice D.n D.L D.y₀ D.mem ⟨Nat.pos_of_ne_zero fun z => hVSpec.1
    (funext fun i => (Fin.cast z i).elim0), hVSpec.2⟩
  have hIndexJ := mem_periods_of_mem_domain hFirstCond
  obtain ⟨hNotLeft, add7⟩ := not_or.1 fun f => hStep (((cast_val_of_dvd _ _ J hIndexJ E r A P cm).1 f).imp fun g => Exists.imp fun m ⟨c⟩ =>
    Top.U.periodRepresentation_of_mem_domain l1 on c ((component_eq_domain hFirstCond).ge (mem_connectedComponentIn D.mem)))
  obtain ⟨σ₀, u⟩ := Top.U.exists_weight_coord_ne_zero P hIndexJ hNotLeft
  obtain ⟨c, p, q⟩ := exists_level_projection hIndexJ e1 e2 e3 haMem14 H
  obtain ⟨τ, i, ne⟩ : ∃ (τ : GeometricPointStabilizers.isPrimrecApproximation l ≃+* ℂ) (i : Fin r), ε.map τ *ᵥ P.e i ≠ 0 := by
    obtain ⟨τ⟩ := PureShimura2.E.CompletionExtension.nonempty_ringEquiv_complex (p := l)
    by_contra! z
    have p' := p.map τ.symm
    refine p'.le.2.1 fun x f => ?_
    rw [← (p'.pr x).2.1 f, show ε.map τ.symm *ᵥ x = 0 from gen P (W := LinearMap.ker (ε.map τ.symm).mulVecLin)
      (fun v _ w (g : ε.map τ.symm *ᵥ w = 0) => ((p'.pr v).2.2 w).trans (by rw [g, mulVec_zero])) (fun σ i =>
        (coordMap_eq_zero_iff σ.symm).1 ((galoisMap_mulVec σ.symm _ _).trans (by rw [galoisMap_symm_galoisMap]; exact z (τ.symm.trans σ.symm) i))) (Top.U.mem_degreeBlock_top x)]
    exact zero_mem _
  have p' := p.map τ
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n, W, hWidthBound, hEntryBound20, z, hPointMem⟩ := (segment_outputs_of_nonabelian hIndexJ p' hModLoc hFinMod P cm add7 u (Set.eq_univ_iff_forall.1 (P.isActiveSlot.1.con
    {i | ε.map τ *ᵥ P.e i ≠ 0} ⟨i, ne⟩ fun i f j g z => smul_ne_zero (Int.cast_ne_zero (α := ℂ).2 g) f (by
      rw [← mulVec_smul, ← (degree_blockSum_ge P).he, bracket_apply, bracket_apply, ← p'.monoElt, ← p'.monoElt, z, ad_zero, zero_mulVec, ad_zero, zero_mulVec]))) fun σ => by
    obtain ⟨s, Z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := ht (σ.trans τ.symm)
    obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := hKernelStep _ D.L _ _ ⟨J, hIndexJ⟩ e3 U a haMem14 h V H _ dvd_of_hat_eq_zero
    have k : ∀ t : List (SquareMatrix D.n ℂ), (∀ M ∈ t, ∀ v, SameCharpolyInReps D.L (M *ᵥ v) v) → SameCharpolyInReps D.L (t.prod *ᵥ (-I • permutationTags y)) (-I • permutationTags J) := fun t => by
      induction t with
      | nil => exact fun _ => by rw [List.prod_nil, one_mulVec]; exact same_charpoly_domain_points hFirstCond hy
      | cons M t ih =>
        intro f
        rw [List.prod_cons, ← mulVec_mulVec]
        exact (f M List.mem_cons_self _).trans (ih fun N g => f N (List.mem_cons_of_mem _ g))
    have f := SameCharpolyInReps.map τ scaled_C_zero_add_beta_le_C_zero_aux
    rw [coordMap_mulVec, show ∀ v : Vec2 D.n ℂ, mapSemilinear τ (σ.trans τ.symm ∘ v) = mapSemilinear σ v from fun v => coordMap_apply_symm τ _] at f
    exact ⟨mapSemilinear τ x, Submodule.mem_comap.2 (by rw [coordMap_symm_apply]; exact ((q x).1 x1).1), by rw [ad_coordMap_mulVec, ((q x).1 x1).2, map_zero],
      SameCharpolyInReps.trans (fun m ρ g => (((k _ (List.forall_mem_ofFn_iff.2 fun i => same_charpoly_exp_conj (hOneLeZ2 i))).map σ) m (ρ ∘ₗ (ε.map τ).mulVecLin)
        fun v w => (congrArg ρ (p'.mulVec_ad_eq v w)).trans (g _ _)).symm) f⟩).map τ
  exact ⟨x, (q x).2 ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux⟩, cubic_constant_bound_le_n, W, hWidthBound, fun v f => mem_normalizer_iff4.2 fun w => hEntryBound20 v w f, z, hPointMem⟩

end PureShimura2.LT.A.K
