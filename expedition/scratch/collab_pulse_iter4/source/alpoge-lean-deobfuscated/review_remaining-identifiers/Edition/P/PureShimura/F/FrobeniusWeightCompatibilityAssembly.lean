/- Reading edition
Proves multiplicativity of rational matrix actions, integrality of matrices with
denominators prime to p, and filtration compatibility, combining these to establish
Frobenius weight compatibility from the listed inputs.
-/

import P.PureShimura.T.TaggedIndexRelationInputs
import P.PureShimura.L.LevelStructuresAndMinimalPolynomialRoots

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Finset Datum2 PureShimura2.L Complex Polynomial
open normProduct (Frame GaussianRayAgreement Over IsBoundedIsogeny translateWitt ratMatrixToComplex)
open LatticeModel (Environment IsLiftedFrobeniusMatrix EnvironmentMatrix)

variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {d d' : ℕ} {x : Vec2 D.n ℝ} {δ α β : SquareMatrix D.n ℚ} {γ : IntGL D.n}
theorem ratCast_mul3 (α β : SquareMatrix D.n ℚ) : ratMatrixToComplex (α * β) = ratMatrixToComplex α * ratMatrixToComplex β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem translateWitt_mul2 (α β : SquareMatrix D.n ℚ) : translateWitt (D' := D) (α * β) x = translateWitt (D' := D) α (translateWitt (D' := D) β x) :=
  (congrArg (· *ᵥ x) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec x _ _).symm
theorem translateWitt_evalPolynomial : translateWitt (D' := D) (castMap2 γ) x = act2 γ x := congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) x
theorem absProjHeight_mul (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d' β) : IsBoundedIsogeny D D (d * d') (α * β) := by
  obtain ⟨a, b, α', c, l, r, i⟩ := h
  obtain ⟨a', b', β', c', l', r', i'⟩ := h'
  have m : ∀ {α β}, D.Hom D α → D.Hom D β → D.Hom D (α * β) := fun {α β} h h' =>
    ⟨harm.mul h.1 h'.1, fun y k => (congrArg (· ∈ D.X) (translateWitt_mul2 α β)).mpr (h.2 _ (h'.2 y k))⟩
  have n : ∀ {d d' : ℕ} {α β : SquareMatrix D.n ℚ}, (∀ i j, (d * α i j).den = 1) → (∀ i j, (d' * β i j).den = 1) → ∀ i j,
      ((d * d' : ℕ) * (α * β) i j).den = 1 := fun {d d' α β} h h' i j => by
    rw [show (d * d' : ℕ) * (α * β) i j = (∑ k, (d * α i k).num * (d' * β k j).num : ℤ) by
      simp only [Int.cast_sum, Int.cast_mul, Rat.coe_int_num_of_den_eq_one (h _ _), Rat.coe_int_num_of_den_eq_one (h' _ _),
        mul_apply, mul_sum, Nat.cast_mul, mul_mul_mul_comm (d : ℚ) d'], Rat.den_intCast]
  exact ⟨mul_pos a a', m b b', β' * α', m c' c, by rw [mul_assoc, ← mul_assoc α', l, one_mul, l'],
    by rw [mul_assoc, ← mul_assoc β, r', one_mul, r], fun j k => ⟨n (fun j k => (i j k).1) (fun j k => (i' j k).1) j k,
      mul_comm d' d ▸ n (fun j k => (i' k j).2) (fun j k => (i k j).2) k j⟩⟩
theorem absProjHeight_of_principalCongruence (lv : F.CanonicalHeights2) (h : γ ∈ D.level2 3) : IsBoundedIsogeny D D 1 (castMap2 γ) :=
  have k : ∀ γ ∈ D.level2 3, D.Hom D (castMap2 γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  ⟨one_pos, k γ h, castMap2 γ⁻¹, k _ (inv_mem h), (cast_integral_matrix_inv_products γ).2, (cast_integral_matrix_inv_products γ).1, fun i j => by simp [castMap2]⟩
theorem bounded_of_coprime_den (c : d.Coprime p) (h : ∀ i j, (d * α i j).den = 1) : PortIndex e.v (ratMatrixToComplex α) := fun i j => by
  have := Top.RealRootApproximation.int_le_one e.v.add7 (d * α i j).num
  rwa [← Rat.cast_intCast, Rat.coe_int_num_of_den_eq_one (h i j), Rat.cast_mul, Rat.cast_natCast, map_mul, ← Int.cast_natCast,
    Top.RealRootApproximation.scaleParameter e.v.add7 e.v.hp.1 (nu_lt_one _) (Int.natCast_dvd_natCast.not.2 (e.v.hp.1.coprime_iff_not_dvd.1 c.symm)), one_mul] at this
theorem bounded_int_matrix (A : SquareMatrix D.n ℤ) : PortIndex e.v (ratMatrixToComplex (normProduct.queryKey A)) := bounded_of_coprime_den p.coprime_one_left fun i j => by simp
theorem filtration_aeval_block {N : ℕ} {w : Fin N → Fin 3} {j : Fin 3} {κ : Type} [Fintype κ] [DecidableEq κ] (q : κ ≃ {a // w a = j})
    {k : SquareMatrix N ℂ} (h : Filtration2 w k) (f : ℂ[X]) : Filtration2 w (aeval k f) ∧ matrixBlock q (aeval k f) = aeval (matrixBlock q k) f := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact ⟨fun i j l => smul_eq_zero_of_right a (one_apply_ne fun z => l.ne (by rw [z])), matrixBlock_one (R := ℂ) q ▸ rfl⟩
  | add f g a b =>
    rw [map_add, map_add, ← a.2, ← b.2]
    exact ⟨fun i j l => (congrArg₂ (· + ·) (a.1 i j l) (b.1 i j l)).trans (add_zero _), rfl⟩
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, map_mul _ _ Polynomial.X, aeval_X, aeval_X, ← ih.2]
    exact ⟨ih.1.mul h, matrixBlock_mul q ih.1 h⟩

variable (H : PointCountHypotheses e) {c : GaussianRayAgreement e.w C e.s 3} (hcMem7 : c ∈ e.𝒜 3) {E : EnvironmentMatrix e}
include H hcMem7
theorem exists_filtered_lift (hModel17 : FixingEndomorphismProperties) (R : weightedSimplex e x δ) {ξ : c.R →+* e.w.V} (o : c.On2 ξ x E) :
    ∃ baseHom2 G, e.ι.comp baseHom2 = ξ ∧ IsLiftedFrobeniusMatrix e c e.frobeniusOnValuationRing baseHom2 G ∧ Filtration2 e.s.w (G.map (hcLe2 e e.ι)) := by
  classical
  obtain ⟨-, ⟨d, cd, hk⟩, fx, wt, hw, hr⟩ := R
  obtain ⟨M, a, hMSpec, z, η, η', K, k, s, s', r, r', g, eq⟩ := eq_zero_of_zsmul_eq_zero H hcMem7 hcMem7 cd hk o ((congrArg (c.On2 ξ · E) fx).mpr o)
  have F := (c.fr _ _ _ o).2.1
  have inducedMap := intervalGrading F (mem_domain_of_on o) (e.hH.2.1 ▸ e.hH.1.killingMatrix2)
  have sp := (hModel17 D x (mem_domain_of_on o) δ hk.2.1.1 (det_ne_zero_of_left_inverse hk.2.2.choose_spec.2.1) fx).2.1
  have hMinpolyAeval : aeval (ratMatrixToComplex δ) ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 := (aeval_map_algebraMap ℂ _ _).trans
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  have hRootsMem : ∀ b, ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).eval b = 0 → b ∈ minpolyRootSet δ := fun b h =>
    mem_rootSet.2 ⟨sp.ne_zero, (eval_map_algebraMap _ b).symm.trans h⟩
  obtain ⟨P, ev, hPMap⟩ : ∃ P : ℂ[X], (∀ b ∈ minpolyRootSet δ, P.eval b = wt b) ∧ P.map (sigmaHom e) = P := by
    let S := (rootSet_finite (minpoly ℚ δ) ℂ).toFinset
    have ev : ∀ b ∈ S, (Lagrange.interpolate S id fun b => (wt b : ℂ)).eval b = wt b := fun b m =>
      Lagrange.eval_interpolate_at_node (fun b => (wt b : ℂ)) (Set.injOn_id _) m
    have dg := Lagrange.degree_interpolate_lt (s := S) (fun b => (wt b : ℂ)) (Set.injOn_id _)
    refine ⟨_, fun b m => ev b ((Set.Finite.mem_toFinset _).2 m),
      eq_of_degrees_lt_of_eval_finset_eq S (degree_map_le.trans_lt dg) dg fun b m => ?_⟩
    have : sigmaHom e b = b := sub_eq_zero.1 (e.v.ν.eq_zero.1 ((e.v.ν.nonneg _).eq_of_not_lt' fun l => by
      obtain ⟨q, t⟩ := (hr b ((Set.Finite.mem_toFinset _).1 m)).1 _ l
      have := Top.RealRootApproximation.sub_lt_of_lt_of_lt e.v.add7 ((e.v.fr _).1.trans_lt t) t
      rw [map_sub e.v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
      exact this.false))
    exact (congrArg (Polynomial.eval · _) this.symm).trans ((eval_map_apply _ b).trans (by rw [ev b m, map_intCast]))
  have a0 : ad D.L ℂ (I • permutationTags x) = aeval (ratMatrixToComplex δ) P := matrix_eq_of_eigenvector_agreement sp.map hMinpolyAeval fun b z h t => by rw [hw z b h, aeval_mulVec_eigenvector4 h, ev b (hRootsMem b t)]
  have hP : adTwistMatrix e.s E x = aeval k P := mul_right_cancel_of_surj F ((F.2.1 _).symm.trans (a0 ▸ intertwine_aeval eq P))
  have hKRoot : aeval k ((minpoly ℚ δ).map (algebraMap ℚ ℂ)) = 0 :=
    mul_right_cancel_of_surj F ((intertwine_aeval eq _).symm.trans (by rw [hMinpolyAeval, Matrix.mul_zero, Matrix.zero_mul]))
  obtain ⟨ζ, rfl⟩ := exists_integral_lift_of_unit_jacobian e H.levelSubgroupEtaleReduction_holds H.hBoundedFibers3 a z (fun j => η' (c.t j) - η (c.t j)) (isUnit_det_of_relation (z := ξ)
    (B := (matrixBlock e.s.low k - 1) * matrixBlock e.s.low K) (by
      rw [sub_mul, one_mul, ← matrixBlock_mul _ g.1 r.matrixRel.1, transpose_sub, mul_sub, ← r.profileEq, ← r'.profileEq, s, s', ← sub_mul]
      exact congrArg (· * _) (Matrix.ext fun i j => (congrArg (hcLe2 e z) (map_sub (a.d i) _ _)).trans (map_sub _ _ _))) (by
      rw [det_mul, map_mul]
      refine one_le_mul_of_one_le_of_one_le (one_le_nu_det fun b y hyPos h => not_lt.1 fun l => ?_)
        (one_le_nu_det fun b y hyPos h => (r.matrixRel.norm_charpoly_root_le _ b y hyPos h).ge)
      replace h : matrixBlock e.s.low k *ᵥ y = (b + 1) • y := by rw [add_smul, one_smul, ← h, sub_mulVec, one_mulVec, sub_add_cancel]
      have m := hRootsMem _ ((smul_eq_zero.1 ((aeval_mulVec_eigenvector4 h _).symm.trans (by
        rw [← (filtration_aeval_block _ g.1 _).2, hKRoot]; exact zero_mulVec y))).resolve_right hyPos)
      have u : matrixBlock e.s.low (adTwistMatrix e.s E x) *ᵥ y = (1 : ℂ) • y := by rw [inducedMap.matrixBlock]; simp
      have x0 : permutationTags x ≠ 0 := fun t => hyPos (by
        rw [adTwistMatrix, t, smul_zero, mulVec_zero, ad_zero, one_smul] at u; exact u.symm.trans (zero_mulVec y))
      have hEigenOne : ratMatrixToComplex δ *ᵥ permutationTags x = (1 : ℂ) • permutationTags x := by
        rw [one_smul]; exact (complexify_mulVec2 (realMatrix δ) x).symm.trans (congrArg permutationTags fx)
      rw [hP, (filtration_aeval_block _ g.1 _).2, aeval_mulVec_eigenvector4 h, ev _ m, (hr _ m).2 1 (hRootsMem _ ((smul_eq_zero.1 ((aeval_mulVec_eigenvector4 hEigenOne _).symm.trans (by
        rw [hMinpolyAeval, zero_mulVec]))).resolve_right x0)) (by rwa [add_sub_cancel_right]), (smul_eq_zero.1 ((hw _ 1 hEigenOne).symm.trans (by
          rw [ad_smul, smul_mulVec, ad_mulVec_self, smul_zero]))).resolve_right x0, zero_smul, one_smul] at u
      exact hyPos u.symm)) fun j => ⟨0, (map_zero _).trans ((map_sub z _ _).trans (sub_eq_zero.2
        (DFunLike.congr_fun (s'.trans s.symm) (c.t j)))).symm⟩
  obtain ⟨G₀, u₀⟩ := period_matrices_of_integral_pairing H hMSpec ζ
  obtain ⟨G, u⟩ := period_matrices_of_integral_pairing H hcMem7 (ζ.comp η)
  have t : ζ.comp η = ζ.comp η' := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1)
    (DFunLike.congr_fun (s.trans s'.symm) y)))
  have v := r'.fr ζ G₀ G rfl u₀ (t ▸ u)
  obtain ⟨K', -, i⟩ := r.matrixRel.inv2
  rw [Matrix.map_mul, mul_assoc, ← r.fr ζ G₀ G rfl u₀ u, ← mul_assoc, ← mul_assoc,
    (IsUnit.of_mul_eq_one_right K' i).mul_left_inj] at v
  refine ⟨_, G, s, u, filtration_of_conj inducedMap (h' := (adTwistMatrix e.s E x).map (sigmaHom e)) (fun i j l => (congrArg (sigmaHom e) (inducedMap i j l)).trans (by
    split_ifs <;> simp)) ?_⟩
  rw [hP, intertwine_aeval v, ← congrArg (aeval (k.map (sigmaHom e))) hPMap]
  exact congrArg (· * _) (map_aeval_eq_aeval_map (ψ := (sigmaHom e).mapMatrix) (RingHom.ext fun a => Matrix.ext fun i j => by
    simp [algebraMap_matrix_apply, apply_ite e.v.σ]) P k).symm

theorem exists_lift_of_good_reduction {ξ : c.R →+* e.W} {G : SquareMatrix e.s.N e.W} (o : c.On2 (e.ι.comp ξ) x E) (u : IsLiftedFrobeniusMatrix e c e.frobeniusOnValuationRing ξ G)
    (fl : Filtration2 e.s.w (G.map (hcLe2 e e.ι))) : ∃ b ∈ e.𝒜 3, ∃ baseHom2 φ E', b.On2 (e.ι.comp baseHom2) x E' ∧ normProduct.Lift b φ ∧ normProduct.isWeightTriangular (e.Φ b φ) ∧
      e.frobeniusOnValuationRing.comp baseHom2 = RingHom.comp baseHom2 φ := by
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  have inj : ∀ y, hcLe2 e e.ι y = 0 → y = 0 := fun y h => Subtype.ext (Subtype.ext h)
  obtain ⟨φ, f, t⟩ := id u
  obtain ⟨g, ⟨⟨hGMem, -⟩, -⟩, rfl⟩ := H.wn 3 c hcMem7 φ f ξ G t
  obtain ⟨Y, t, eq⟩ := t
  have fg : Filtration2 e.s.w g := fun i j l => inj _ ((mul_eq_zero.1 (((map_mul _ _ _).symm.trans (congrArg _
    (diagonal_mul _ g i j).symm)).trans (fl i j l))).resolve_left (by rw [map_pow, map_natCast]; exact pow_ne_zero _ p0))
  obtain ⟨g', i⟩ := hGMem.exists_left_inv
  let q := Equiv.refl {a // e.s.w a = 2}
  let ρ := (IsLocalRing.residue e.w.V).comp e.ι
  have hYMapOne : Y.map ρ = 1 := (Matrix.ext fun i j => sub_eq_zero.1 ((map_sub ρ _ _).symm.trans (by
    obtain ⟨y, h⟩ := Ideal.mem_span_singleton'.1 ((H.ty 3 c hcMem7 φ f _ _ Y t).1 i j)
    exact (congrArg ρ h.symm).trans (by
      rw [map_mul, show ρ p = 0 from (IsLocalRing.residue_eq_zero_iff _).2 ((isUnit_iff_valuation_ge_one e).not.2 (not_le.2
        ((congrArg e.v.ν (map_natCast (hcLe2 e e.ι) p)).trans_lt (nu_lt_one _)))), mul_zero])))).trans (Matrix.map_one ρ ρ.map_zero ρ.map_one)
  obtain ⟨b, hbMem10, η, k, y, φ', hPhiSpec, ⟨E', o'⟩, s, f', hMapMono⟩ := e.approxData.can 3 c hcMem7 φ _ x E f o
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
      have := (isUnit_det_of_left_inverse ((matrixBlock_mul q (fg.inv2 i) fg).symm.trans ((congrArg (matrixBlock q) i).trans (matrixBlock_one q)))).map ρ
      refine fun z => this.ne_zero (Eq.trans ?_ z)
      refine (ρ.map_det _).trans ((congrArg det (Matrix.ext fun i j => ?_)).trans ((ρ.comp ξ).map_det _).symm)
      have := congrFun (congrFun ((congrArg (Matrix.map · ρ) eq).trans (Matrix.map_mul.trans (by rw [hYMapOne, one_mul]))) i) j
      have w := e.hH.2.2 i
      rw [map_apply, LatticeModel.hCofWeight, diagonal_mul, show (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 0 by have := i.2; omega, pow_zero, one_mul] at this
      exact this))
  obtain ⟨K, r, -⟩ := exists_intertwiner_of_hecke H hbMem10 hcMem7 dvd_rfl dvd_rfl p.coprime_one_left (absProjHeight_one one_pos) hPhiSpec o' (by rw [s, translateWitt_one]; exact o)
  obtain ⟨ζ, rfl⟩ := exists_integral_lift_of_unit_jacobian e H.levelSubgroupEtaleReduction_holds H.hBoundedFibers3 b y _ (isUnit_det_of_relation r.profileEq (one_le_nu_det fun b y hyPos h => (r.matrixRel.norm_charpoly_root_le _ b y hyPos h).ge))
    fun j => ⟨_, (DFunLike.congr_fun s (c.t j)).symm⟩
  obtain rfl : ζ.comp η = ξ := RingHom.ext fun y => Subtype.ext (Subtype.ext (congrArg (fun t : e.w.V => t.1) (DFunLike.congr_fun s y)))
  obtain ⟨_, Y', t', rfl⟩ := H.fb 3 b hbMem10 φ' f' ζ
  have v := r.fr ζ _ _ rfl ⟨φ', f', Y', t', rfl⟩ u
  obtain ⟨K', g', i'⟩ := r.matrixRel.inv2
  obtain ⟨-, -, h, hΦ⟩ := (e.approxData.phi 3 b hbMem10).2.2 φ' f'
  obtain ⟨Ψ, j⟩ : ∃ Ψ, Ψ * (e.Φ b φ').map (hcLe2 e (e.ι.comp ζ)) = 1 := IsUnit.exists_left_inv (by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]
    exact (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => by rw [map_pow, map_natCast]; exact (pow_ne_zero _ p0).isUnit)).mul
      (h.isUnit.map (hcLe2 e (e.ι.comp ζ)).mapMatrix))
  have := ((g'.1.map (map_zero (sigmaHom e))).mul (fl.mul r.matrixRel.1)).mul ((Filtration2.map hMapMono (map_zero _)).inv2 j)
  rw [v, ← mul_assoc, ← Matrix.map_mul, i', Matrix.map_one _ (map_zero _) (map_one _), one_mul, Matrix.map_mul, mul_assoc] at this
  change Filtration2 e.s.w (Y'.map (hcLe2 e e.ι) * ((e.Φ b φ').map (hcLe2 e (e.ι.comp ζ)) * Ψ)) at this
  rw [mul_eq_one_comm.1 j, mul_one] at this
  exact ⟨b, hbMem10, ζ, φ', E', o', f', hMapMono, (H.ty 3 b hbMem10 φ' f' _ _ Y' t').2 ((weightLowerTriangular_iff_filtered e).2 fun i k l => inj _ (this i k l))⟩

omit H hcMem7
theorem hTransfer5 (levelSubgroupEtaleReduction_holds : LatticeModel.LevelSubgroupEtaleReduction) (hBoundedFibers3 : LatticeModel.boundedFiberWitnesses) (lv : F.CanonicalHeights2) (c2 : F.hTwoLeC) (m0 : LinearGroup.FrobeniusNorm) (hModel17 : FixingEndomorphismProperties) (ok : LatticeModel.frobeniusLiftsExist) (ty : LatticeModel.UniqueFrobeniusLift)
    (nat : LatticeModel.TransportNaturalUnderChartMaps) (fb : LatticeModel.factorization3) (hgZero2 : LatticeModel.HasInvariantPlacementSize) : FrobeniusWeightCompatibility := fun D C g S => (hyperUltrafilter levelSubgroupEtaleReduction_holds hBoundedFibers3 c2 ok ty nat fb hgZero2 D C g S).imp
  fun _ h => ⟨h.1, fun p _ e s l x δ R x' u mk => by
  have H := h.2 p e s l
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
  obtain ⟨c, hcMem7, ξ, E, o⟩ := e.approxData.cover 1 x p.coprime_one_left R.1
  obtain ⟨ξ, G, rfl, t, fl⟩ := exists_filtered_lift H hcMem7 hModel17 R o
  obtain ⟨b, hbMem10, ζ, φ, E', o', f, hMapMono, cm⟩ := exists_lift_of_good_reduction H hcMem7 o t fl
  obtain ⟨γ, hγ, fr, E₁, E₂, o₁, o₂, eq⟩ := e.approxData.ord b hbMem10 φ f hMapMono _ x E' o'
  obtain ⟨i, θ, co, -⟩ := e.approxData.fn 3 b hbMem10
  obtain ⟨j, hδ⟩ := e.exists_iterated_contraction.bounded_equiv_of_indep_specialization.1
  replace hδ := absProjHeight_mul hδ (absProjHeight_of_principalCongruence lv hγ)
  change IsBoundedIsogeny D D _ (e.δ * normProduct.queryKey γ.1) at hδ
  generalize e.δ * normProduct.queryKey γ.1 = α at fr o₂ eq hδ
  have hSigmaStable : e.w.IsThetaFrobCongruent e.v.σ := fun y h => (valuation_lt_one_iff8 e).2 ((e.v.fr y).2 ((e.hMemIff14 y).1 h))
  obtain ⟨r, hRMem, hr⟩ := ((C.ex 3 _ three_pos dvd_rfl (e.exists_iterated_contraction.fix _ (.inl hSigmaStable)).1).2 _ _ _ mk (C.wf _ _ _ _ mk).2.2.1).2.2
  obtain ⟨c1, hFirstFormula⟩ := co _ _ _ o₁
  obtain ⟨c2, hSecondFormula⟩ := co _ _ _ o₂
  obtain ⟨γ', hγ', rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ c2.1 _ (C.wf _ _ _ _ mk).2.1).1
    ⟨r * e.v.σ (C.θ 3 x i) / C.θ 3 (translateWitt α x) i, div_ne_zero (mul_ne_zero hRMem ((_root_.map_ne_zero _).2 c1.2.1)) c2.2.1, hr.trans (_root_.funext fun k => by
      have := (hSecondFormula k).symm.trans (((congrArg (hcLe2 e e.ι) (DFunLike.congr_fun cm (θ k))).symm.trans (e.hK.1 _)).trans (congrArg e.v.σ (hFirstFormula k)))
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc, this, map_div₀, mul_assoc,
        mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 c1.2.1)])⟩
  refine ⟨castMap2 γ' * α, ⟨j, by simpa only [one_mul, mul_one] using absProjHeight_mul (absProjHeight_of_principalCongruence lv hγ') hδ⟩, (translateWitt_mul2 _ _).trans translateWitt_evalPolynomial,
    fun M _ hMem => ?_, fun d β cd hβ hx z k a z0 hz ha => ?_⟩
  · obtain ⟨γ₁, h₁, sp, ⟨n, A, ev⟩, -⟩ := fr _ _ u hSigmaStable mk M 0 hMem
    have lc := (((e.exists_iterated_contraction.expTower M 0 hMem).1 _ _ ⟨_, sp.choose_spec.2.1, sp.choose_spec.2.1, fun _ _ _ => by
      rw [sub_self, map_zero]; exact zero_lt_one⟩).2 (γ₁ * γ'⁻¹) (mul_mem h₁ (inv_mem hγ')) (by
        rwa [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right])).1
    choose B hB using (((lv D _).1 _).1 (inv_mem lc)).2
    refine mono38 (dvd_mul_left M 3) ((C.wf _ _ _ _ mk).2.2.2.1 M _ (by omega) (dvd_mul_left M 3))
      ⟨n, (γ₁ * γ'⁻¹)⁻¹.1 * A + p ^ n • (of B * u (3 * M)), ?_⟩
    have w : castMap2 (γ₁ * γ'⁻¹)⁻¹ - 1 = ((3 * M : ℕ) : ℚ) • Transfer4.queryKey (of B) := Matrix.ext fun i k => by
      simpa [castMap2, Transfer4.queryKey, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hB i k)
    have w' : castMap2 γ' = castMap2 (γ₁ * γ'⁻¹)⁻¹ * castMap2 γ₁ := (congrArg castMap2 (by group)).trans (cast_integral_matrix_mul _ _)
    change (p : ℚ) ^ n • (castMap2 γ₁ * α - Transfer4.queryKey (u (3 * M))) = _ • Transfer4.queryKey A at ev
    rw [cast_int_matrix_eq_map (_ + _), map_add, map_nsmul, map_mul, map_mul, ← cast_int_matrix_eq_map A, ← cast_int_matrix_eq_map (of B), ← cast_int_matrix_eq_map (u _), smul_add, ← mul_smul_comm,
      ← ev, smul_comm, ← smul_mul_assoc, ← w, w', ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, mul_smul_comm, ← smul_add]
    exact congrArg _ (by change _ = castMap2 _ * _ + _; noncomm_ring)
  have F := (b.fr _ _ _ o₁).2.1
  by_cases hOneLeZ2 : E₁ *ᵥ z = 0
  · have cp := (F.2.2.1 z).1 hOneLeZ2
    obtain rfl : k = 0 := Int.cast_eq_zero.1 ((smul_eq_zero.1 (hz.symm.trans (by
      rw [ad_smul, smul_mulVec]; exact smul_eq_zero_of_right _ (cp x c1.1)))).resolve_right z0)
    obtain ⟨γ₁, h₁, -, -, off⟩ := fr _ _ u hSigmaStable mk 1 1 p.coprime_one_left
    obtain ⟨-, -, B', -, hBSpec, -, hDown⟩ := absProjHeight_mul hβ (absProjHeight_of_principalCongruence lv (mul_mem hγ' (inv_mem h₁)))
    rw [mul_one] at hDown
    obtain ⟨u', wf, -⟩ := (m0 D (LinearGroup.correspondenceOfDatum C) _ _ _ u mk).1
    choose Z hDataZ using (wf.inv p e.v.hp.1.pos).1
    obtain ⟨s, i, s1, s2⟩ := exists_scalar_mul_integral_poly e.v z0
    choose y hy hCoordBound14 using off (s • z) (fun i => (e.hMemIff14 _).2 (s2 i)) fun y h => by rw [mulVec_smul, cp y h, smul_zero]
    replace ha : ratMatrixToComplex (β * castMap2 (γ' * γ₁⁻¹)) *ᵥ ratMatrixToComplex (castMap2 γ₁ * α) *ᵥ (s • z) = a • s • z := by
      rw [mulVec_mulVec, ← ratCast_mul3, mul_assoc, ← mul_assoc _ (castMap2 γ₁), show castMap2 (γ' * γ₁⁻¹) * castMap2 γ₁ = castMap2 γ' from
        (cast_integral_matrix_mul _ _).symm.trans (congrArg castMap2 (inv_mul_cancel_right γ' γ₁)), mulVec_smul, ha, smul_comm]
    generalize s • z = z at s1 s2 hCoordBound14 ha
    have hPMulLtOne : ∀ {y : ℂ}, e.v.ν y ≤ 1 → e.v.ν (p * y) < 1 := fun h =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) (nu_lt_one _) h)
    have hDiffLtOne : ∀ i, e.v.ν ((ratMatrixToComplex (castMap2 γ₁ * α) *ᵥ z) i - (ratMatrixToComplex (normProduct.queryKey (u p)) *ᵥ z) i) < 1 := fun i => by
      have := hCoordBound14 i
      simp only [pow_one] at this
      rw [← Pi.sub_apply, ← sub_mulVec, ← Matrix.map_sub _ Rat.cast_sub]
      exact (congrArg e.v.ν this).trans_lt (hPMulLtOne ((e.hMemIff14 _).1 (hy i)))
    have le : ∀ {U}, PortIndex e.v U → ∀ {z : Vec2 D.n ℂ}, (∀ i, e.v.ν (z i) ≤ 1) → ∀ i, e.v.ν ((U *ᵥ z) i) ≤ 1 := fun h _ k i =>
      le_of_forall_gt fun r l => h.modularAction (one_pos.trans l) (fun j => (k j).trans_lt l) i
    have a1 := le (bounded_of_coprime_den cd fun i j => (hDown i j).1) (fun i => sub_add_cancel _ ((ratMatrixToComplex (normProduct.queryKey (u p)) *ᵥ z) i) ▸
      (e.v.add7 _ _).trans (max_le (hDiffLtOne i).le (le (bounded_int_matrix _) s2 i))) i
    rw [ha, Pi.smul_apply, s1, smul_eq_mul, mul_one] at a1
    refine a1.eq_of_not_lt fun l => ?_
    have a2 := (bounded_of_coprime_den cd fun i j => (hDown j i).2).modularAction one_pos (z := a • z) fun i =>
      (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) l (s2 i))
    rw [← ha, mulVec_mulVec, ← ratCast_mul3, hBSpec, ratCast_one2, one_mulVec] at a2
    have a3 := Top.RealRootApproximation.sub_lt_of_lt_of_lt e.v.add7 ((bounded_int_matrix (u' p)).modularAction one_pos (fun i => sub_sub_cancel _ ((ratMatrixToComplex (normProduct.queryKey (u p)) *ᵥ z) i) ▸
      Top.RealRootApproximation.sub_lt_of_lt_of_lt e.v.add7 (a2 i) (hDiffLtOne i)) i) (hPMulLtOne (le (bounded_int_matrix (of Z)) s2 i))
    rw [mulVec_mulVec, show ratMatrixToComplex (normProduct.queryKey (u' p)) * ratMatrixToComplex (normProduct.queryKey (u p)) = (p : ℂ) • ratMatrixToComplex (normProduct.queryKey (of Z)) + 1 from
      eq_add_of_sub_eq (Matrix.ext fun i k => by simpa [mul_apply, one_apply] using congrArg (Int.cast : ℤ → ℂ) (hDataZ i k)),
      add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, s1, map_one] at a3
    exact a3.false
  obtain ⟨-, -, -, -, -, -, -, K, -, -, -, -, hKSpec, eK⟩ := eq_zero_of_zsmul_eq_zero H hbMem10 hbMem10 ((mul_one d).symm ▸ cd) (absProjHeight_mul hβ (absProjHeight_of_principalCongruence lv hγ')) o₂
    (by rw [translateWitt_mul2, translateWitt_evalPolynomial, hx]; exact o₁)
  obtain ⟨-, -, h, hΦ⟩ := (e.approxData.phi 3 b hbMem10).2.2 φ f
  have hPhiDiag : (e.Φ b φ).map (hcLe2 e (e.ι.comp ζ)) = diagonal (fun c => (p : ℂ) ^ (2 - e.s.w c : ℕ)) * h.1.map (hcLe2 e (e.ι.comp ζ)) := by
    rw [hΦ, Matrix.map_mul, diagonal_map (map_zero _)]; simp only [map_pow, map_natCast]
  have hMapped := Filtration2.map (f := hcLe2 e (e.ι.comp ζ)) hMapMono (map_zero _)
  have hEntryZero := isIntegralFiltrationUnit_map (e.ι.comp ζ) h.isUnit fun i j l => (mul_eq_zero.1 ((diagonal_mul _ _ i j).symm.trans
    ((congrFun (congrFun hPhiDiag i) j).symm.trans (hMapped i j l)))).resolve_left (pow_ne_zero _ p0)
  have ev : (K * (e.Φ b φ).map (hcLe2 e (e.ι.comp ζ))) *ᵥ E₁ *ᵥ z = (p * a) • E₁ *ᵥ z := by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← show _ = (e.Φ b φ).map (hcLe2 e (e.ι.comp ζ)) * E₁ from eq, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← eK, Matrix.mul_assoc, ← ratCast_mul3, mul_assoc, smul_mulVec, ← mulVec_mulVec, ha, mulVec_smul, smul_smul]
  have hMulVec := adTwist_mulVec_comm F z
  rw [hz, mulVec_smul] at hMulVec
  have inducedMap := intervalGrading F c1.1 (e.hH.2.1 ▸ e.hH.1.killingMatrix2)
  generalize E₁ *ᵥ z = y at hOneLeZ2 ev hMulVec
  obtain ⟨i, hi, hIMin⟩ := exists_min_image (univ.filter fun i => y i ≠ 0) e.s.w ((Function.ne_iff.1 hOneLeZ2).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, h⟩)
  replace hi := (mem_filter.1 hi).2
  let q := Equiv.refl {a // e.s.w a = e.s.w i}
  have hyPos : ∀ c, e.s.w c < e.s.w i → y c = 0 := fun c l => by_contra fun z => (hIMin c (mem_filter.2 ⟨mem_univ _, z⟩)).not_gt l
  have hCongrI := congrFun (matrixBlock_mulVec q inducedMap.filtration9 hyPos) ⟨i, rfl⟩
  rw [inducedMap.matrixBlock, hMulVec, smul_mulVec, one_mulVec] at hCongrI
  obtain rfl : 1 - ((e.s.w i : ℕ) : ℤ) = k := by exact_mod_cast mul_right_cancel₀ hi hCongrI
  have hTrace := matrixBlock_mulVec q (hKSpec.1.mul hMapped) hyPos
  rw [ev, matrixBlock_mul q hKSpec.1 hMapped, show matrixBlock q ((e.Φ b φ).map (hcLe2 e (e.ι.comp ζ))) = (p : ℂ) ^ (2 - e.s.w i : ℕ) •
    matrixBlock q (h.1.map (hcLe2 e (e.ι.comp ζ))) from Matrix.ext fun a c => (congrFun (congrFun hPhiDiag a) c).trans
      ((diagonal_mul _ _ _ _).trans (by rw [a.2]; rfl)), mul_smul_comm, ← matrixBlock_mul q hKSpec.1 hEntryZero.1, smul_mulVec,
    ← eq_inv_smul_iff₀ (pow_ne_zero _ p0)] at hTrace
  have hScaled := (hKSpec.mul hEntryZero).norm_charpoly_root_le q _ _ (fun z => hi (congrFun z ⟨i, rfl⟩)) (hTrace.trans (smul_smul _ (p * a) _))
  have ρ := (e.v.ν.pos p0).ne'
  rw [map_mul, map_inv₀, map_pow, map_mul, inv_mul_eq_one₀ (pow_ne_zero _ ρ)] at hScaled
  refine mul_left_cancel₀ ρ (hScaled.symm.trans ?_)
  rw [← zpow_one_add₀ ρ, ← zpow_natCast]
  exact congrArg _ (by omega)⟩

end PureShimura2.hasTranslationInvariantSize
