/- Reading edition
Proves matrices close to the identity in ultrametric fields lie in the identity component,
and related membership and finite-index consequences for automorphism groups.
-/

import P.PureShimura.U.UnipotentGroupFromNilpotentExponentials
import P.PureShimura.G.GaloisDensityAndEigenvectorLemmas
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (harm)
open Lie (isAutomorphismMatrix)
open E.Estimates31 (adCentralizer mem_centralizer_iff3 ad_mulVec_of_mem adCentralizer_mul_comm)
open IsUltrametricDist
variable {n : ℕ} {L : LieLattice2 n}

theorem controlled_approx_of_same_point (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hk : (killingMatrix2 L ℚ).det ≠ 0) {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {g : SquareMatrix n F} (a : isAutomorphismMatrix L g) {r : ℝ} (hrZeroCond : 0 ≤ r) (hr : ∀ l : ℕ, (l + 1).Prime → r ^ l < ‖(l + 1 : F)‖)
    (h : ∀ i j, ‖(g - 1) i j‖ ≤ r) : g ∈ U L F := by
  have r1 : r < 1 := ((pow_one r).symm.trans_lt (hr 1 Nat.prime_two)).trans_le (by
    rw [← Nat.cast_succ]; exact norm_natCast_le_one F _)
  have n1 : ∀ u : F, ‖u - 1‖ ≤ r → ‖u‖ = 1 := fun u e => by
    have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact (e.trans_lt r1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (e.trans r1.le)] at this
  let Γ : Subgroup Fˣ :=
    { carrier := {u | ‖u.1 - 1‖ ≤ r}
      one_mem' := by simpa using hrZeroCond
      mul_mem' := fun {u v} a b => by
        rw [Set.mem_setOf_eq, Units.val_mul, show u.1 * v.1 - 1 = u.1 * (v.1 - 1) + (u.1 - 1) by ring]
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, n1 _ a, one_mul]; exact b) a)
      inv_mem' := fun {u} a => by
        rw [Set.mem_setOf_eq, ← one_mul ‖_‖, ← n1 _ a, ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
        exact a }
  haveI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun b b1 b2 => by
    obtain ⟨l, l1, hLDvdOrder⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 b1)
    have o := IsPrimitiveRoot.orderOf (b ^ (orderOf b / l))
    rw [orderOf_pow_orderOf_div b2.orderOf_pos.ne' hLDvdOrder] at o
    generalize b ^ (orderOf b / l) = c at o
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l1.ne_zero
    refine (hr l l1).not_ge ?_
    rw [← (o.map_of_injective (f := (Units.coeHom F).comp Γ.subtype)
      (Units.val_injective.comp Subtype.val_injective)).prod_one_sub_pow_eq_order, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
    rw [← map_pow, norm_sub_rev]
    exact (c ^ (i + 1)).2
  obtain ⟨s, e, -, -, s1, s2, -, e1, rfl, e2, -⟩ := hAlgebra2 n L F hk g a
  refine mul_mem (linear_combination_not_torsion coordStepRel_spec hk s1.2 s2.iSup_eigenspace_eq_top Γ fun μ ⟨v, o, c⟩ => ?_) (exp_ad_mem_unipotent e1)
  obtain ⟨k, k1_2, k2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ad L F e ^ k *ᵥ v = 0)
    (by rwa [pow_zero, one_mulVec]) (e1.imp fun k z => by rw [z, zero_mulVec])
  have c' : s *ᵥ ad L F e ^ k *ᵥ v = μ • ad L F e ^ k *ᵥ v := by
    rw [mulVec_mulVec, intertwine_pow2 ((s1.2 e).trans (by rw [e2])), ← mulVec_mulVec, c, mulVec_smul]
  rw [pow_succ', ← mulVec_mulVec] at k2
  generalize ad L F e ^ k *ᵥ v = w at k1_2 k2 c'
  have t := intertwine_exp (A := (0 : SquareMatrix 1 F)) (W := replicateCol (Fin 1) w) .zero e1 (by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, k2, replicateCol_zero])
  rw [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] at t
  obtain ⟨j, hj⟩ := Function.ne_iff.1 k1_2
  haveI : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have b : ‖∑ j, (s * exp (ad L F e) - 1) i j * w j‖ ≤ r * ‖w i‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i j) (hi j) (norm_nonneg _) hrZeroCond)
  replace b : ‖((s * exp (ad L F e) - 1) *ᵥ w) i‖ ≤ r * ‖w i‖ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← t, c', one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_right b ((norm_pos_iff.2 hj).trans_le (hi j))
  exact ⟨⟨.mk0 μ (norm_ne_zero_iff.1 ((n1 _ b').trans_ne one_ne_zero)), b'⟩, rfl⟩

theorem mem_U_of_idempotent {D : Datum2} (hModelBound7 : E.SourceSlot D) {α : SquareMatrix D.n ℚ} {projMat : SquareMatrix D.n ℂ} (k : ∀ x, ∀ y ∈ D.X, D.complexAdjoint y *ᵥ projMat *ᵥ x = 0)
    (h : projMat ∈ adCentralizer D.L ℂ ∧ projMat * projMat = projMat ∧ ∃ u ∈ U D.L ℂ, (1 - projMat) * normProduct.ratMatrixToComplex α = (1 - projMat) * u) : normProduct.ratMatrixToComplex α ∈ U D.L ℂ := by
  obtain ⟨η, m, hRangeMinimal⟩ := (InvImage.wf (fun η : SquareMatrix D.n ℂ => LinearMap.range η.mulVecLin) wellFounded_lt).has_min
    {η | η ∈ adCentralizer D.L ℂ ∧ η * η = η ∧ ∃ u ∈ U D.L ℂ, (1 - η) * normProduct.ratMatrixToComplex α = (1 - η) * u} ⟨projMat, h⟩
  obtain ⟨c, i, u, u1, hUEq⟩ := m
  have le : ∀ η', (η' ∈ adCentralizer D.L ℂ ∧ η' * η' = η' ∧ ∃ u ∈ U D.L ℂ, (1 - η') * normProduct.ratMatrixToComplex α = (1 - η') * u) → η' * η = η := by
    rintro η' ⟨c', i', v, v1, v2⟩
    have cm := adCentralizer_mul_comm D.mem c c'
    obtain ⟨u', a1, a2, a3⟩ := exists_unipotent_projection (sub_mem (one_mem _) c) (by rw [sub_mul, one_mul, mul_sub, mul_one, i, sub_self, sub_zero]) u1
    obtain ⟨v', b1, b2, hVPrimeSpec⟩ := exists_unipotent_projection c i v1
    rw [sub_sub_cancel] at a3
    have e := (LinearMap.range_comp_le_range η'.mulVecLin η.mulVecLin).eq_of_not_lt (mulVecLin_mul η η' ▸ hRangeMinimal (η * η')
      ⟨mul_mem c c', by rw [mul_assoc, ← mul_assoc η', ← cm, mul_assoc, i', ← mul_assoc, i], _, mul_mem a1 b1, by
        have t := commute_unipotent_of_mem (sub_mem (one_mem _) c) u1
        linear_combination (norm := noncomm_ring) hUEq - a2 * v' - t * v' - u * hVPrimeSpec + t + η * v2 - (1 - η') * a3 * v' - (1 - η') * b2
          + cm * (u' * v' - v)⟩)
    refine ext_iff_mulVec.2 fun x => ?_
    obtain ⟨y, hy⟩ := e.ge ⟨x, rfl⟩
    rw [← mulVec_mulVec, show η *ᵥ x = η *ᵥ η' *ᵥ y from hy.symm, mulVec_mulVec _ η, cm, mulVec_mulVec, ← mul_assoc, i']
  have hMapEtaMemMulEq : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix η ∈ adCentralizer D.L ℂ ∧ σ.mapMatrix η * η = η := fun σ => by
    have c' : σ.mapMatrix η ∈ adCentralizer D.L ℂ := mem_centralizer_iff3.2 fun x => by
      rw [show ad D.L ℂ x = σ.mapMatrix (ad D.L ℂ (σ.symm ∘ x)) from ((ad_map_ringHom σ.toRingHom _).trans (congrArg _
        (funext fun i => σ.apply_symm_apply _))).symm, ← map_mul, ← map_mul, mem_centralizer_iff3.1 c]
    refine ⟨c', le _ ⟨c', by rw [← map_mul, i], σ.mapMatrix u, unipotent_map σ.toRingHom u1, ?_⟩⟩
    rw [← map_one σ.mapMatrix, ← map_sub, ← map_mul, ← hUEq, map_mul]
    exact congrArg _ (Matrix.ext fun _ _ => (map_ratCast σ _).symm)
  choose a ha using fun j i => scaleFactor5.SpecialPointStructure.rational_of_galois_fixed (Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence) (c := η i j) fun σ => by
    have := congrArg σ.mapMatrix (hMapEtaMemMulEq σ.symm).2
    rw [map_mul, ← RingEquiv.mapMatrix_symm, RingEquiv.apply_symm_apply, adCentralizer_mul_comm D.mem c (hMapEtaMemMulEq σ).1, (hMapEtaMemMulEq σ).2] at this
    exact (congrFun₂ this i j).symm
  have z : η = 0 := Matrix.ext fun i j => by
    have e : η *ᵥ Pi.single j 1 = permutationTags (countable_algebraicClosure_rat (a j)) := funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, ha]
    rw [← ha, hModelBound7 (a j) fun y m => funext fun i => Complex.ofReal_eq_zero.1 (by
      have := k (η *ᵥ Pi.single j 1) y m
      rw [mulVec_mulVec _ projMat, le _ h, e, Datum2.complexAdjoint, PureShimura2.L.ad_complexify, ← PureShimura2.L.complexify_mulVec2] at this
      exact congrFun this i)]
    exact Rat.cast_zero
  rw [z, sub_zero, one_mul, one_mul] at hUEq
  exact hUEq ▸ u1

theorem hkLe3 : WiringOfKernelAndAutomorphism := fun rel aut n l H σ => by
  obtain ⟨c, -, rel⟩ := rel n l H σ
  obtain ⟨c', -, aut⟩ := aut n l H σ
  have ok : ∀ c, FiniteGrowthAlgebra.withinBounds c (⊤ : Subring ℂ) := fun c => ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  obtain ⟨r1, r2, hRelationSpec⟩ := rel ⊤ ℂ ⊤ (ok c)
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  let A : Subgroup (SquareMatrix n ℂ)ˣ := ⟨⟨⟨{g | harm H.L g.1}, harm.mul⟩, FiniteGrowthAlgebra.limMatrix_const_one⟩, fun {g} h => harm.inv2 h g.mul_inv⟩
  let φ : A →* SquareMatrix n ℂ := (Units.coeHom _).comp A.subtype
  have hPhiInjective : Function.Injective φ := Units.val_injective.comp Subtype.val_injective
  have hExistsPreimage : ∀ g, isAutomorphismMatrix H.L g → ∃ a, φ a = g := fun g h => ⟨⟨h.1.unit, h.2⟩, rfl⟩
  have hInvPhiEq : ∀ a, (φ a)⁻¹ = φ a⁻¹ := fun a => (coe_units_inv a.1).symm
  let B : Subgroup A := ⟨(FiniteGrowthAlgebra.G H ⊤ ⊤).comap φ, fun {a} h => let ⟨_, m, e⟩ := (r2 _ h).2.2
    show φ a⁻¹ ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ by rw [← hInvPhiEq, inv_eq_right_inv e]; exact m⟩
  choose δ d1 k k1_2 k2 using fun a : A => ((aut ℂ (ok c') (φ a)).1 ⟨a.1.isUnit, a.2⟩).exists
  rw [r1] at k1_2
  haveI : Finite (A ⧸ B) := .of_injective (fun x => (⟨δ x.out, d1 _⟩ : 𝒟)) fun x y e => by
    rw [← x.out_eq', ← y.out_eq']
    obtain ⟨k', m, i⟩ := (r2 _ (k1_2 x.out)).2.2
    suffices z : φ (x.out⁻¹ * y.out) = k' * k y.out from QuotientGroup.eq.2 (show φ _ ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ by
      rw [z]; exact mul_mem m (k1_2 y.out))
    refine x.out.1.isUnit.mul_left_cancel (smul_right_injective _ (Nat.cast_ne_zero.2 c'.factorial_ne_zero : (_ : ℂ) ≠ 0) ?_)
    show _ • (φ _ * _) = _ • (φ _ * _)
    rw [← map_mul, mul_inv_cancel_left, ← smul_mul_assoc, k2, k2, mul_assoc, ← mul_assoc (k _), i, one_mul,
      show δ x.out = δ y.out from congrArg Subtype.val e]
  haveI : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hPos13 : B.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have scale2 : ∀ h ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), h ^ B.normalCore.index ∈ B.normalCore.toSubmonoid.map φ := fun h m =>
    let ⟨a, e⟩ := hExistsPreimage h (r2 h m).1; ⟨_, B.normalCore.pow_index_mem a, e ▸ map_pow φ a _⟩
  have le : FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ) ≤ B.normalCore.toSubmonoid.map φ := by
    generalize B.normalCore.index = N at hPos13 scale2
    refine sup_le (Submonoid.closure_le.2 ?_) (Submonoid.closure_le.2 ?_)
    · rintro _ ⟨ν, z, -, -, rfl⟩
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (Nat.pos_of_ne_zero hPos13)
      obtain ⟨r, rfl⟩ : IsUnit r := (ne_zero_pow hPos13 (hr.trans_ne z.ne_zero)).isUnit
      obtain rfl : r ^ N = z := Units.ext hr
      exact Set.mem_of_eq_of_mem (map_pow (⟨⟨H.scale2 ν, FiniteGrowthAlgebra.tensorPow_one ν⟩, fun a b => (FiniteGrowthAlgebra.tensorPow_mul ν a b).symm⟩ : ℂˣ →* _) r N)
        (scale2 _ (Submonoid.mem_sup_left (Submonoid.subset_closure ⟨ν, r, trivial, trivial, rfl⟩)))
    · rintro _ ⟨i, o, -, a, -, rfl⟩
      have e : ∀ (b : ℂ) (k : ℕ), FiniteGrowthAlgebra.x H i (k * b) = FiniteGrowthAlgebra.x H i b ^ k := fun b k => by
        induction k with
        | zero => rw [Nat.cast_zero, zero_mul, FiniteGrowthAlgebra.rootElt_zero, pow_zero]
        | succ k ih => rw [pow_succ, ← ih, (hRelationSpec i o).1, Nat.cast_succ, add_one_mul]
      rw [← mul_div_cancel₀ a (Nat.cast_ne_zero.2 hPos13), e]
      exact scale2 _ (Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, o, trivial, _, trivial, rfl⟩))
  haveI nb : B.Normal := ⟨fun a m g => let ⟨_, m', e⟩ := le m; hPhiInjective e ▸ m' g⟩
  refine ⟨B.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g h => ?_, Function.extend φ
    (fun a => Finite.equivFin (A ⧸ B) a) fun _ => Finite.equivFin (A ⧸ B) 1, fun g g' h h' e => ?_⟩
  · obtain ⟨a, rfl⟩ := hExistsPreimage g h
    refine ⟨map_pow φ a _ ▸ B.pow_index_mem a, fun k m => ?_⟩
    obtain ⟨b, rfl⟩ := hExistsPreimage k (r2 k m).1
    rw [hInvPhiEq, ← map_mul, ← map_mul]
    exact nb.conj_mem b m a
  · obtain ⟨a, rfl⟩ := hExistsPreimage g h
    obtain ⟨b, rfl⟩ := hExistsPreimage g' h'
    replace e := (hPhiInjective.extend_apply _ _ a).symm.trans (e.trans (hPhiInjective.extend_apply _ _ b))
    rw [hInvPhiEq, ← map_mul]
    exact nb.mem_comm (QuotientGroup.eq.1 (Equiv.injective _ e).symm)

theorem U_le_G2 (hkLe3 : Wiring2) {l : ℕ} {H : Transfer4.WeightedLieData n l} (σ : FiniteGrowthAlgebra.Std H) : U H.L ℂ ≤ FiniteGrowthAlgebra.G H ⊤ ⊤ := fun _ =>
  unipotent_induction2 (P := (· ∈ FiniteGrowthAlgebra.G H ⊤ ⊤)) (one_mem _) (fun x a => by
    obtain ⟨N, hPos13, h, -⟩ := hkLe3 n l H σ
    have b : IsNilpotent (ad H.L ℂ ((N : ℂ)⁻¹ • x)) := by rw [PureShimura2.L.ad_smul]; exact a.smul _
    have := (h _ (isAutomorphism_exp_ad b)).1
    rwa [← exp_nsmul_eq_pow b, PureShimura2.L.ad_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hPos13.ne')] at this)
    fun _ _ _ _ => mul_mem

end PureShimura2.LatticeModel.B
