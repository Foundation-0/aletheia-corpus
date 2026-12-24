/- Reading edition
Characterizes weight lower triangular matrices as block triangular, builds an equivalence
relation from them, and proves Frobenius invariance and coset manipulation results for
local integral group elements.
-/

import P.PureShimura.L.LocalIntegralityAndWittActions
import P.PureShimura.A.AdmissibleConjugatorsAndAdelicClosure
import P.PureShimura.I.IsogenyCollisionStatements
import P.PureShimura.B.BruhatDecompositionViaMonomialElements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
section
variable {n l : ℕ} {H : Transfer4.WeightedLieData n l} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : SquareMatrix n R}
theorem mem_cone_iff : isWeightTriangular H μ g ↔ g.BlockTriangular fun i => OrderDual.toDual (H.wt i ⬝ᵥ μ) := ⟨fun h i j a => h i j a, fun h _ _ a => h a⟩
theorem isWeightTriangular.mul (h : isWeightTriangular H μ g) (h' : isWeightTriangular H μ g') : isWeightTriangular H μ (g * g') := mem_cone_iff.2 ((mem_cone_iff.1 h).mul (mem_cone_iff.1 h'))
theorem isWeightTriangular.inv2 (h : isWeightTriangular H μ g) (u : IsUnit g) : isWeightTriangular H μ g⁻¹ :=
  haveI := u.invertible
  mem_cone_iff.2 (blockTriangular_inv_of_blockTriangular (mem_cone_iff.1 h))
theorem isWeightTriangular.map {R' : Type} [CommRing R'] (h : isWeightTriangular H μ g) (f : R →+* R') : isWeightTriangular H μ (g.map f) := fun i j a =>
  (congrArg f (h i j a)).trans (map_zero f)
theorem mul_inv_and_inv_mul (u : IsUnit g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)⟩
theorem map_inv' {R' : Type} [CommRing R'] (u : IsUnit g) (f : R →+* R') : g⁻¹.map f = (g.map f)⁻¹ :=
  (inv_eq_right_inv (by rw [← Matrix.map_mul, (mul_inv_and_inv_mul u).1, Matrix.map_one _ (map_zero f) (map_one f)])).symm
variable (H μ) in
def RightTriangularEquivalent (g g' : SquareMatrix n R) : Prop := IsUnit g ∧ ∃ k, IsUnit k ∧ isWeightTriangular H μ k ∧ g' = g * k
theorem RightTriangularEquivalent.u (h : RightTriangularEquivalent H μ g g') : IsUnit g' := let ⟨a, _, b, _, e⟩ := h; e ▸ a.mul b
theorem RightTriangularEquivalent.symm (h : RightTriangularEquivalent H μ g g') : RightTriangularEquivalent H μ g' g := let ⟨_, k, b, c, e⟩ := h
  ⟨h.u, k⁻¹, isUnit_nonsing_inv_iff.2 b, c.inv2 b, by rw [e, Matrix.mul_assoc, (mul_inv_and_inv_mul b).1, Matrix.mul_one]⟩
theorem RightTriangularEquivalent.trans {g''} (h : RightTriangularEquivalent H μ g g') (h' : RightTriangularEquivalent H μ g' g'') : RightTriangularEquivalent H μ g g'' :=
  let ⟨a, k, b, c, e⟩ := h
  let ⟨_, k', b', c', e'⟩ := h'
  ⟨a, k * k', b.mul b', c.mul c', by rw [e', e, Matrix.mul_assoc]⟩
theorem RightTriangularEquivalent.of_dist_le2 (u : IsUnit g) (u' : IsUnit g') (h : isWeightTriangular H μ (g⁻¹ * g')) : RightTriangularEquivalent H μ g g' :=
  ⟨u, _, (isUnit_nonsing_inv_iff.2 u).mul u', h, by rw [← Matrix.mul_assoc, (mul_inv_and_inv_mul u).1, Matrix.one_mul]⟩
theorem RightTriangularEquivalent.f (h : RightTriangularEquivalent H μ g g') : isWeightTriangular H μ (g⁻¹ * g') := by
  obtain ⟨a, k, -, c, rfl⟩ := h
  rwa [← Matrix.mul_assoc, (mul_inv_and_inv_mul a).2, Matrix.one_mul]
theorem RightTriangularEquivalent.left {a} (h : RightTriangularEquivalent H μ g g') (u : IsUnit a) : RightTriangularEquivalent H μ (a * g) (a * g') :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨u.mul b, k, c, d, by rw [e, Matrix.mul_assoc]⟩
theorem RightTriangularEquivalent.map {R' : Type} [CommRing R'] (h : RightTriangularEquivalent H μ g g') (f : R →+* R') : RightTriangularEquivalent H μ (g.map f) (g'.map f) :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨b.map f.mapMatrix, k.map f, c.map f.mapMatrix, d.map f, by rw [e, Matrix.map_mul]⟩
theorem hasHomogeneousRepresentation_map4 {R' : Type} [CommRing R'] {Lt : LieLattice2 n} (h : L.harm Lt g) (f : R →+* R') : L.harm Lt (g.map f) := fun y => by
  have e : ∀ x, (ad Lt R x).map f = ad Lt R' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.ad_sum, L.ad_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (·.map f) (h (Pi.single i 1))
  have s : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun j => by simp [Pi.single_apply, apply_ite f]
  simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ f ∘ Pi.single i 1 from
    funext (RingHom.map_mulVec f g _), s] at this
  rw [mulVec_smul, L.ad_smul, L.ad_smul, mul_smul_comm, smul_mul_assoc, this]
theorem isUnit_of_mem_group (σ : FiniteGrowthAlgebra.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : SquareMatrix n F} (h : g ∈ FiniteGrowthAlgebra.G H Λ A) : IsUnit g :=
  IsUnit.of_mul_eq_one _ (inv_mem_and_mul_inv σ h).2.1
theorem map_mem_torus2 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ FiniteGrowthAlgebra.T H ⊤) : g.map φ ∈ FiniteGrowthAlgebra.T H ⊤ :=
  (FiniteGrowthAlgebra.add_bound_le_pow fun ν u _ _ => Submonoid.mem_comap.2 ((FiniteGrowthAlgebra.mapMatrix_tensorPow φ ν u).symm ▸ FiniteGrowthAlgebra.torusElt_mem_T ν trivial trivial) :
    FiniteGrowthAlgebra.T H ⊤ ≤ (FiniteGrowthAlgebra.T H ⊤).comap φ.mapMatrix) h
theorem blockExpr_normalizer_torus_twist (σ : FiniteGrowthAlgebra.Std H) {w t : SquareMatrix n ℂ} (hw : w ∈ FiniteGrowthAlgebra.N H Λ ⊤) (ht : t ∈ FiniteGrowthAlgebra.T H ⊤) (τ : ℂ →+* ℂ) : RightTriangularEquivalent H μ w (t * w.map τ) := by
  obtain ⟨c, hc⟩ := FiniteGrowthAlgebra.SecondAuxIndex.exists_factorial_threshold σ
  obtain ⟨-, ω, m, -⟩ := (hc c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).mem_goodSet_of_mem_N hw
  have u := isUnit_of_mem_group σ hw.1
  refine .of_dist_le2 u ((isUnit_of_mem_group σ (Λ := Λ) (FiniteGrowthAlgebra.T_le_G ht)).mul (u.map τ.mapMatrix)) fun i j a => ?_
  exact FiniteGrowthAlgebra.SecondAuxIndex.WittMultiIndex.mul_mem_zeroBlock_of_symm (w := ω) ((FiniteGrowthAlgebra.SecondAuxIndex.torus_weight_preserving ht).mul fun a b f => (congrArg τ (m a b f)).trans (map_zero τ)) (m.inv2 (mul_inv_and_inv_mul u).1) i j
    fun e => by rw [sub_eq_zero.1 e] at a; exact a.false
theorem isUnit_exp2 {Z : Vec2 n ℂ} (h : ActiveKeysBounded H μ Λ Z) : IsUnit (ex H Z) := by
  have h1 : ∀ i j, ad H.L ℂ Z i j ≠ 0 → H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ := fun i j e => by
    rw [ad, Matrix.sum_apply] at e
    obtain ⟨k, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    rw [H.inducedMap k j i fun z => e (by simp [z]), add_dotProduct, (h k (left_ne_zero_of_mul e)).1]
    omega
  have h2 : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : SquareMatrix n ℂ) i j := fun i j e => by
    have a : ad H.L ℂ Z i j = 0 := by_contra fun z => (h1 i j z).not_ge e
    have b : (ad H.L ℂ Z ^ 2) i j = 0 := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by_contra fun z =>
        ((h1 _ _ (left_ne_zero_of_mul z)).trans (h1 _ _ (right_ne_zero_of_mul z))).not_ge e
    simp [ex, a, b]
  have h3 : (ex H Z).BlockTriangular fun i => H.wt i ⬝ᵥ μ := fun i j a =>
    (h2 i j a.le).trans (one_apply_ne fun e => by rw [e] at a; exact a.false)
  rw [isUnit_iff_isUnit_det, h3.det, Finset.prod_eq_one fun a _ => ?_]
  · exact isUnit_one
  rw [show (ex H Z).toSquareBlock _ a = 1 from Matrix.ext fun i j => (h2 _ _ (j.2.trans i.2.symm).le).trans (by
    simp [Matrix.one_apply, Subtype.ext_iff]), det_one]
end
section
variable {p : ℕ} {e : Loc p} {Λ : FiniteGrowthAlgebra.AuxVar2 e.l} {b h h' : SquareMatrix e.s.N e.K}
theorem frobenius_pow_preserves_integers (k : ℕ) : ∀ a ∈ e.W.toSubring, (e.σ ^ k : e.K ≃+* e.K).toRingHom a ∈ e.W.toSubring := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact fun a h => pow_succ e.σ k ▸ ih _ (e.frobeniusOnValuationRing ⟨a, h⟩).2
theorem frobenius_symm_preserves_integers : ∀ a ∈ e.W.toSubring, e.σ.symm.toRingHom a ∈ e.W.toSubring := fun a h => (e.hMemIff14 _).2 (by
  refine ((e.v.fr _).1.symm.trans (congrArg e.v.ν (e.hK.1 (e.σ.symm a)).symm)).trans_le ?_
  rw [e.σ.apply_symm_apply]
  exact (e.hMemIff14 _).1 h)
theorem cocharacter_map_frobenius : (e.H.scale2 e.μ e.ϖ).map e.σ = e.H.scale2 e.μ e.ϖ := (FiniteGrowthAlgebra.mapMatrix_tensorPow e.σ.toRingHom e.μ e.ϖ).trans
  (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))
theorem twisted_preserves_condition (hb : b ∈ FiniteGrowthAlgebra.G e.H Λ ⊤) (σb : b.map e.σ = b) (x : e.modularRelationBound Λ e.μ b h) (N : ℕ) : e.modularRelationBound Λ e.μ b (e.iteratedTwist b N h) := by
  induction N with
  | zero => exact x
  | succ N ih =>
    obtain ⟨a, k, c, k', c', d⟩ := ih
    have m := fun {g} => map_mem_group2 (H := e.H) (Λ := Λ) (g := g) two_ne_zero.isUnit (e.σ ^ 1 : e.K ≃+* e.K).toRingHom (frobenius_pow_preserves_integers 1)
    rw [pow_one] at m
    refine ⟨mul_mem hb (map_mem_group2 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) a), _, m c, _, m c', ?_⟩
    have := congrArg (·.map e.σ) d
    simp only [Matrix.map_mul, σb, cocharacter_map_frobenius] at this
    rw [Loc.iteratedTwist, Matrix.mul_inv_rev, Matrix.mul_assoc _ b⁻¹, (inv_mem_and_mul_inv e.hH.1 hb).2.2, Matrix.mul_one, Matrix.map_mul, σb,
      ← Matrix.mul_assoc]
    exact (map_inv' (isUnit_of_mem_group e.hH.1 a) e.σ.toRingHom ▸ this :)
theorem exists_coset_standard_form (x : e.modularRelationBound Λ e.μ b h) : ∃ h' ∈ FiniteGrowthAlgebra.G e.H Λ ⊤, e.sameIntegralCoset h h' ∧
    ∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.scale2 e.μ e.ϖ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have m := map_mem_group2 two_ne_zero.isUnit e.σ.symm.toRingHom frobenius_symm_preserves_integers (inv_mem_and_mul_inv e.hH.1 c').1
  refine ⟨_, mul_mem a (G_mono2 le_rfl le_top m), ⟨_, G_mono2 le_top le_rfl m, rfl⟩, _, mul_mem (inv_mem_and_mul_inv e.hH.1 m).1 c, ?_⟩
  rw [Matrix.map_mul, show (k'⁻¹.map e.σ.symm.toRingHom).map e.σ = k'⁻¹ from Matrix.ext fun _ _ => e.σ.apply_symm_apply _,
    Matrix.mul_inv_rev, Matrix.mul_assoc _ h⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k'⁻¹, d, Matrix.mul_assoc _ k',
    (inv_mem_and_mul_inv e.hH.1 c').2.1, Matrix.mul_one, Matrix.mul_assoc]
theorem Loc.sameIntegralCoset.symm (x : e.sameIntegralCoset h h') : e.sameIntegralCoset h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (inv_mem_and_mul_inv e.hH.1 a).1, by rw [b, Matrix.mul_assoc, (inv_mem_and_mul_inv e.hH.1 a).2.1, Matrix.mul_one]⟩
theorem Loc.sameIntegralCoset.trans {h''} (x : e.sameIntegralCoset h h') (y : e.sameIntegralCoset h' h'') : e.sameIntegralCoset h h'' :=
  let ⟨k, a, b⟩ := x
  let ⟨k', a', b'⟩ := y
  ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem Loc.sameIntegralCoset.ultrafilterProd {f : ℕ} (x : e.sameIntegralCoset h (h.map (e.σ ^ f : e.K ≃+* e.K))) (i : ℕ) :
    e.sameIntegralCoset h (h.map (e.σ ^ (f * i) : e.K ≃+* e.K)) := by
  induction i with
  | zero => exact ⟨1, one_mem _, (Matrix.mul_one h).symm⟩
  | succ i ih =>
    obtain ⟨k, a, b⟩ := x
    refine ih.trans ⟨_, map_mem_group2 two_ne_zero.isUnit _ (frobenius_pow_preserves_integers (f * i)) a, ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact (congrArg (·.map (e.σ ^ (f * i) : e.K ≃+* e.K)) b).trans Matrix.map_mul
theorem conj_map_pow_mem_torus {ϱ : SquareMatrix e.s.N ℂ} (u : IsUnit ϱ) {τ : ℂ ≃+* ℂ} (x : ϱ⁻¹ * ϱ.map τ ∈ FiniteGrowthAlgebra.T e.H ⊤) (i : ℕ) :
    ϱ⁻¹ * ϱ.map (τ ^ i : ℂ ≃+* ℂ) ∈ FiniteGrowthAlgebra.T e.H ⊤ := by
  induction i with
  | zero => exact (show ϱ⁻¹ * ϱ = 1 from (mul_inv_and_inv_mul u).2).symm ▸ one_mem _
  | succ i ih =>
    have := mul_mem x (map_mem_torus2 τ.toRingHom ih)
    rw [Matrix.map_mul, map_inv' u, Matrix.mul_assoc, ← Matrix.mul_assoc (ϱ.map τ),
      show ϱ.map τ * (ϱ.map τ.toRingHom)⁻¹ = 1 from (mul_inv_and_inv_mul (u.map τ.toRingHom.mapMatrix)).1, Matrix.one_mul] at this
    rw [pow_succ']
    exact this
theorem diag_entry_near_one {ϱ : SquareMatrix e.s.N ℂ} (u : IsUnit ϱ) {j : SquareMatrix e.s.N e.K} (t : e.isFixedTorusConjugate ϱ j) (s : e.S ((j - 1) ^ e.s.N)) (i) :
    e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1 := by
  obtain ⟨d, hd⟩ := FiniteGrowthAlgebra.exists_diagonal_of_mem_T t.2
  let f := (powAct (mul_inv_and_inv_mul u).2 (mul_inv_and_inv_mul u).1).comp e.K.subtype.mapMatrix
  have h1 : e.C ((j - 1) ^ e.s.N) * ϱ = ϱ * diagonal ((d - 1) ^ e.s.N) := by
    rw [← diagonal_pow, show diagonal (d - 1) = diagonal d - 1 from (diagonal_sub d 1).symm, ← hd,
      show ϱ⁻¹ * e.C j * ϱ = f j from rfl, ← map_one f, ← map_sub, ← map_pow, show f _ = ϱ⁻¹ * e.C _ * ϱ from rfl,
      Matrix.mul_assoc, ← Matrix.mul_assoc, (mul_inv_and_inv_mul u).1, Matrix.one_mul]
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (ϱ k i)) ⟨i, Finset.mem_univ i⟩
  obtain ⟨k', h0⟩ := FiniteGrowthAlgebra.SecondAuxIndex.exists_ne_zero_of_mul_eq_one (mul_inv_and_inv_mul u).1 i
  have h2 : 0 < e.w.V.valuation (ϱ k i) := ((Valuation.pos_iff _).2 h0).trans_le (hk k' (Finset.mem_univ _))
  have h3 : e.w.V.valuation ((e.C ((j - 1) ^ e.s.N) * ϱ) k i) < e.w.V.valuation (ϱ k i) := by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ h2.ne' fun l _ => ?_
    exact (e.w.V.valuation.map_mul _ _).trans_lt
      ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.lowerTail.2 (s k l))))
  rw [h1, mul_diagonal, map_mul, mul_lt_iff_lt_one_right h2, Pi.pow_apply, map_pow] at h3
  rw [hd, diagonal_apply_eq]
  exact e.lowerTail.1 (not_le.1 fun a => h3.not_ge (one_le_pow₀ a))
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p}
theorem FieldInequalityAt.survives {P : CoordinateFamily e} {c x h} (a : FieldInequalityAt P c x h) (g) : FieldInequalityAt (P.survives g) c x (e.C g * h) := by
  obtain ⟨a1, a2, Q, ⟨d, c, α, hk, e1, e2, e3⟩, k, E₀, on, hInvMulEqOne⟩ := a
  exact ⟨a1, a2, Q.survives g, ⟨d, c, α, hk, e1, e2, (Matrix.mul_assoc _ _ _).trans (congrArg _ e3)⟩, k, E₀, on,
    (congrArg _ hInvMulEqOne).trans (Matrix.mul_assoc _ _ _).symm⟩
theorem Eq.rfl' (P : CoordinateFamily e) : Eq P P := ⟨1, Nat.coprime_one_left p, 1, absoluteHeight_self, (rational_action_one _).symm, by rw [adelic_map_one, Matrix.one_mul],
  by rw [rat_cast_single_one, Matrix.mul_one]⟩
theorem rel_self_of_heightBound {P : CoordinateFamily e} {c x h} (a : FieldInequalityAt P c x h) : HasBoundedDuplicationModel (e.v.σ ^ 0) P P := by
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨c, x, x, h, a, a, fun _ => rfl, P.y, fun _ => 1, 1, P.E, (C.one _ hy _ _).2 ⟨1, one_mem _, by simp [act2],
    fun _ _ i j => by simp⟩, fun M _ _ => congruentMod_iff_entry_bounds.2 fun q => ?_, (Matrix.one_mul P.a).symm ▸ Eq.rfl' P⟩
  rw [show normProduct.queryKey (1 : SquareMatrix D.n ℤ) = 1 from K.castIntMatrix_one, adelic_map_one]
  exact entry_bound_sub_self (norm_nonneg _)

omit [Fact p.Prime] in
theorem pass (good : unipotentGrowth) (grp : compatibleLevelsExist) (red : AdaptedPolynomialBasis) (formRelation_main_properties : tubeRelationProperties) (galoisConjugation_of_inputs : galoisConjugationProperties) (additional_joint_input_proof : OrderDiscriminantBound) (weight4 : SmallPointChartReduction) (exists_homogeneous_form2 : PrimeSubsetSelection) : FrobeniusStepStatement :=
    fun D C g hGCond => by
  obtain ⟨cG, hG, good⟩ := good g.toTaggedSlotIndex
  obtain ⟨c1, -, grp⟩ := grp D C g hGCond
  obtain ⟨c2, -, red⟩ := red D C g hGCond
  obtain ⟨finiteness_branch_of_auxiliary_results, -, formRelation_main_properties⟩ := formRelation_main_properties D C g hGCond
  obtain ⟨slotConst, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D C g hGCond
  obtain ⟨widthConst, -, additional_joint_input_proof⟩ := additional_joint_input_proof D C g hGCond
  obtain ⟨powerConst, -, weight4⟩ := weight4 D C g hGCond
  obtain ⟨lowerConst, -, exists_homogeneous_form2⟩ := exists_homogeneous_form2 D C g hGCond
  obtain ⟨totalConst, hTotalConstEq⟩ : ∃ totalConst, totalConst = c1 + c2 + finiteness_branch_of_auxiliary_results + slotConst + widthConst + powerConst + lowerConst + cG + 3 := ⟨_, rfl⟩
  have hk : 0 < cG * totalConst := Nat.mul_pos hG (by omega)
  have le : totalConst ≤ cG * (cG * totalConst) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * totalConst), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y hYBox Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, hLeftData, powAct, _⟩ stageCost t1 t2 hB => ?_⟩
  have hScaledBound := coordWeight_mul_dvd (p := p) (c := cG) hk
  generalize cG * (cG * totalConst) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, hReduction⟩ := red p e eg (by omega)
  obtain ⟨n1, hStepSpec⟩ := formRelation_main_properties p e eg (by omega)
  replace galoisConjugation_of_inputs := galoisConjugation_of_inputs p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, hfPos, f1, f2, hfSpec⟩, hGoodSpec, levelProduct⟩ := good p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex eg) (by omega) Λ b ϱ B stageCost t1 t2 hB
  have hb : b ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := stageCost
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (G_mono2 le_rfl le_top a) (FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T _ trivial trivial))) (G_mono2 le_rfl le_top a')
  obtain ⟨Q, y⟩ := hYBox.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨G_mono2 le_top le_rfl a, k, G_mono2 le_top le_rfl c, k', G_mono2 le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero (by omega)) (inv_mem_and_mul_inv σ hW).1 i k))
  obtain ⟨h'', hYMem, s1⟩ := hYBox.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, hkBound, hkSpec⟩ := exists_coset_standard_form (twisted_preserves_condition hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := additional_joint_input_proof p e eg (by omega) Λ Q h'' b h hYMem (s1.symm.trans s2) hΛ ⟨k, hkBound, hkSpec⟩
  obtain ⟨w, hw, levelProduct⟩ := levelProduct (c * (B + 1))
  obtain ⟨z, hzSpec, hzAdmissible, hzPartition⟩ := levelProduct _ hΛ s2 ⟨k, G_mono2 le_top le_rfl hkBound, hkSpec⟩
  have hcGPos : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', hScaleBound, hDomainPair, on, fg⟩ := weight4 p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) hzSpec (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ hcGPos.ne', Real.rpow_neg_one]; exact hzAdmissible i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ hcGPos]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ hcGPos]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have hSigmaT1 := isUnit_of_mem_group σ t1.1
  have hSigmaOn := isUnit_of_mem_group σ on.2.2.2.2.1
  have hSigmaMul := ((isUnit_of_mem_group σ hΛ).map e.K.subtype.mapMatrix).mul (isUnit_exp2 hzSpec)
  have hHeightRel : RightTriangularEquivalent e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((RightTriangularEquivalent.of_dist_le2 (hSigmaT1.mul (isUnit_of_mem_group σ hw.1)) hSigmaMul (by rw [← Matrix.mul_assoc]; exact hzPartition)).trans (RightTriangularEquivalent.of_dist_le2 hSigmaOn hSigmaMul fg).symm).trans
      ⟨hSigmaOn, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have hHeightTransfer : ∀ η ∈ e.hImageMem4, ∀ c x h, FieldInequalityAt (Z.rightMulA η) c x h → RightTriangularEquivalent e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (hReduction _ _ _ _ az).2.2.2.2 η m c x h a
    RightTriangularEquivalent.trans ⟨isUnit_of_mul_isUnit_left (d ▸ hHeightRel.u), k, isUnit_of_mem_group σ a, b, d⟩ hHeightRel.symm
  have hGammaPowMem : ∀ n : ℕ, γ ^ n ∈ e.hImageMem4 ∧ γ ^ n ∈ levelCongruenceSet D p 3 := fun n => by
    have : γ ^ n ∈ levelCongruenceSet D p 3 := Nat.rec (pow_zero γ ▸ K.one_mem_levelSet) (fun n ih => pow_succ γ n ▸ K.levelSet_mul_mem ih hLeftData) n
    exact ⟨mem_good_of_mem_levelSet this, this⟩
  have it : ∀ n : ℕ, ∃ Q', HasBoundedDuplicationModel (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.rightMulA (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := hYMem
      exact ⟨Q, rel_self_of_heightBound a, by rw [pow_zero, mulRight_one]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have hOne := galoisConjugation_of_inputs 1
      rw [pow_one] at hOne
      obtain ⟨Q'', a3⟩ := (hOne Q').1 _ _ _ a2
      refine ⟨Q'', ((galoisConjugation_of_inputs n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← mulRight_mulRight]
      exact hYBox.powAct _ _ _ _ _ _ a' (((hOne P).2 _ powAct).2.1 _ (hGammaPowMem n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨hScaleBound, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, hHeightRel.u, L.harm.mul ((exists_constant_bound σ ℂ).mem_lieAut_of_mem_G on.2.2.2.2.1).2 (hasHomogeneousRepresentation_map4 Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp hEtaSpec => ?_, Nat.mul_pos hfPos hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans hScaledBound, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le hcGPos (Nat.cast_le.2 (by omega)))
  · have h1 := hYBox.uniq _ _ _ _ _ _ _ (hYBox.hk _ _ _ _ η pp.1.1 y) (hYBox.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j hEtaSpec (diag_entry_near_one hSigmaT1 hEtaSpec pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ hDomainPair).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ hDomainPair).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (hReduction _ _ _ _ az).1 η pp.1.1
    have h3 := (blockExpr_normalizer_torus_twist (μ := e.μ) σ hw hEtaSpec.2 (RingHom.id ℂ)).left hSigmaT1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (mul_inv_and_inv_mul hSigmaT1).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((hHeightTransfer η pp.1.1 _ _ _ a').trans h3).trans (hHeightRel.left ((isUnit_of_mem_group σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.survives j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have hfScaled := hfSpec.ultrafilterProd (cG * i)
    have hGoodPow := conj_map_pow_mem_torus hSigmaT1 hGoodSpec (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at hGoodPow
    rw [← mul_assoc] at hfScaled
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := hYBox.uniq _ _ _ _ _ _ _ (hYBox.hk _ _ _ _ _ (hGammaPowMem n).1 y) a' ((n1 _ _ (hStepSpec _ _ _ m0).1).2.2.1 _ (hGammaPowMem n).1) hfScaled
    obtain ⟨Z', hZNextSpec⟩ := (galoisConjugation_of_inputs n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ hDomainPair).2.2.1 _ (hGammaPowMem n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((galoisConjugation_of_inputs n Q).2 _ a).1 _ _ hZNextSpec).2.2 hDomainPair))
    obtain ⟨c', x', h', a1⟩ := (hReduction _ _ _ _ az).1 _ (hGammaPowMem n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, hmMem, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := hZNextSpec
    have h3 := (blockExpr_normalizer_torus_twist (μ := e.μ) σ hw hGoodPow (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left hSigmaT1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (mul_inv_and_inv_mul hSigmaT1).1, Matrix.one_mul] at h3
    have h5 := ((hHeightTransfer 1 gi.1 _ _ _ (by rw [mulRight_one]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((hHeightTransfer _ (hGammaPowMem n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, e3, hInvMulEqOne, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have hThreeLtP : 3 < p := by omega
    obtain ⟨u'', hu2Spec, hu2Eq⟩ := exists_homogeneous_form2 p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := eq_of_congruent_all_levels hp.out hThreeLtP fun M l => congruentMod_iff_entry_bounds.2 fun q =>
      (congruentMod_iff_entry_bounds.1 (hmMem M l.1 l.2.2) q).symm.trans (congruentMod_iff_entry_bounds.1 (hu2Eq M l.1 l.2.2) q)
    have hActionEq : auxWidth p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [adelic_map_mul, Matrix.mul_assoc, ← show Z'.a = auxWidth p α₂ * (u' * Z.a) from e2, hInvMulEqOne, ← Matrix.mul_assoc, K.padic_inv_mul_of_admissible k₁, Matrix.one_mul]
      rfl
    have hKCombined := K.levelSet_mul_mem hu2Spec hScaleBound
    obtain ⟨γ₀, hGamma0Spec, hGamma0Eq⟩ := K.exists_congruence_of_height (K.isogeny_trans (K.admissible_inv k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.finiteness_branch_of_auxiliary_results hThreeLtP) (by
      rw [← Matrix.mul_one (auxWidth p _), ← K.gen_mul_inv hThreeLtP hKCombined.1, ← Matrix.mul_assoc, hActionEq]
      exact K.levelSet_mul_mem (K.levelSet_mul_mem hScaleBound (hGammaPowMem n).2) (K.levelSet_inv_mem hThreeLtP hKCombined))
    have hZyEq : Z.y = act2 γ₀ y' := by
      rw [← K.mulVec_castInt_eq, ← hGamma0Eq, rational_action_mul, ← show Z'.y = normProduct.translateWitt α₂ y' from e1, e3, ← rational_action_mul, K.admissible_inv_mul k₁, rational_action_one]
      rfl
    refine ⟨fun N => γ₀.1 * u N, auxWidth p (castMap2 γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, hGamma0Spec, hZyEq, fun _ _ i j => by simp⟩), fun M a a' => congruentMod_iff_entry_bounds.2 fun q => ?_,
      by rw [← hGamma0Eq, Matrix.mul_assoc, hActionEq]⟩
    rw [show normProduct.queryKey (γ₀.1 * u M) = castMap2 γ₀ * normProduct.queryKey (u M) from castIntMatrix_mul _ _, adelic_map_mul]
    exact (entry_bound_sub_self (norm_nonneg _)).computable_nat_mul (congruentMod_iff_entry_bounds.1 (hmMem M a a') q) (norm_nonneg _) (K.entry_bound_one_castInt _) hmMem.int

end PureShimura2.LatticeModel
