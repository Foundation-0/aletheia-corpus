/- Reading edition
Derives a quantitative torus similitude p-adic approximation statement from bounded base
representations and unramified split prime bounds under an iterated height function.
-/

import P.SpecialPoints.K.KillingTraceAndProjectorBounds
import P.PureShimura.D.DivisibilityModuloUniformizer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)
open PureShimura2.ModPFrobenius
open LinearGroup (IsCoherentSeq smooth_hypersurfaces_result ratMatrixToAlgebra limMatrix_mul preservesLie_complexify limMatrix_eq_of_congr limMatrix_const_one exists_int_of_limMatrix_eq_rat congr_iff_limMatrix_eq ratCongr_iff_limMatrix_intertwines ratEmbed_mul ratEmbed_one injective_restrict)
theorem torus_similitude_padic_approx_quant {F : ℕ → ℕ} (G : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (hBase55 : PureShimuraBounds2.M.ExistsBoundedBaseRep F) (fieldInput2 : PureShimuraBounds2.M.UnramifiedAndSplitPrimeBound F) : PureShimuraBounds2.M.TorusSimilitudePadicApprox (PureShimuraBounds2.hxPolar F) := fun D 𝔱 R o hModel => by
  classical
  have ch := G.selectCoordinateBlock hModel.1.1
  have nR : Fintype.card (Fin D.n) ≤ F R := ((Fintype.card_fin _).trans_le hModel.1.2.1.1).trans ch.2.1
  obtain ⟨ρ, -, -, hWt, -⟩ := hBase55 D 𝔱 R o hModel
  replace hWt : ∀ x y, PureShimuraBounds2.flagWeightsSatisfy (F R) (ρ.e x y) := fun x y => hWt x (y, ())
  obtain ⟨E, E', t, i, -, -, hTMem, dg⟩ := exists_algebraic_eigenbasis ρ
  obtain ⟨P, d₀, P', p1, p2, d0, d1, hPInv⟩ := PureShimuraBounds2.M.exists_bounded_denominator_projector G hModel.1.1 hModel.1.2.1.1 hModel.2.2.2
  replace hPInv : LinearGroup.queryKey P' = (d₀ : ℚ) • P := hPInv
  let s := {z : ℂ | PureShimuraBounds2.flagWeightsSatisfy (F (F R)) z}
  have hEntry : ∀ x y, PureShimuraBounds2.flagWeightsSatisfy (F R) (E x y) := fun x y => hTMem x y ▸ hWt _ _
  have hMatBound := G.bounded_inverse_entries hEntry i nR
  have hProdBound := G.bounded_matrix_mul (G.bounded_matrix_mul (E := Eᵀ) (E' := killingMatrix2 D.L ℂ) (fun x y => hEntry y x) (fun x y => PureShimuraBounds2.AlgebraicHeight.of_int_cast_abs_le (PureShimuraBounds2.M.abs_trace_mul_le G hModel.1 x y) (by omega)) nR)
    (E' := E) (fun x y => (hEntry x y).up) (by omega)
  refine PureShimuraBounds2.M.splitData_mono_imp_gt (PureShimuraBounds2.M.splitData_and (fieldInput2.expansionTermIndex_bound (F (F R))) (PureShimuraBounds2.M.valData_to_split_alias (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_matrix_integral hEntry) (PureShimuraBounds2.M.valData_matrix_integral hMatBound))
    (PureShimuraBounds2.M.valData_and (PureShimuraBounds2.M.valData_forall fun x => PureShimuraBounds2.M.valData_forall fun y => PureShimuraBounds2.M.valData_mem (hWt x y))
      (PureShimuraBounds2.M.valData_forall fun x => PureShimuraBounds2.M.valData_forall fun y => PureShimuraBounds2.M.valData_mem (PureShimuraBounds2.AlgebraicHeight.bounded_inv (hProdBound x y)))))))
        fun p v hp hHundredLeLam ⟨expansionTermIndex_bound, ⟨a, a'⟩, hA, hAPrimeProp⟩ u u' j w hW => ?_
  replace hHundredLeLam : d₀ < p ∧ 3 < p := by omega
  have ap : ∀ j : ℕ, ∀ x ∈ IntermediateField.adjoin ℚ s, x ∈ v.V → ∃ k : ℤ, ∃ y ∈ v.V, x = k + p ^ j * y := fun j => by
    induction j with
    | zero => exact fun x _ m => ⟨0, x, m, by simp⟩
    | succ j r =>
      intro x m m'
      obtain ⟨k, y, q, e⟩ := expansionTermIndex_bound x m m'
      obtain ⟨k', y', q', e'⟩ := r y (Set.mem_of_eq_of_mem (eq_div_of_mul_eq (Nat.cast_ne_zero.2 hp.ne_zero) (by rw [e]; ring))
        (div_mem (sub_mem m (intCast_mem _ k)) (natCast_mem _ p))) q
      exact ⟨k + p * k', y', q', by rw [e, e']; push_cast; ring⟩
  have s1 : ∀ z, PureShimuraBounds2.flagWeightsSatisfy (F (F R)) z → z ∈ IntermediateField.adjoin ℚ s := fun z h => IntermediateField.subset_adjoin ℚ s h
  clear ch d1 nR
  have un : ∀ k : ℕ, 0 < k → k < p → v.V.valuation k = 1 := fun k h h' =>
    (Int.cast_natCast (R := ℂ) k) ▸ valuation_int_eq_one_of_not_dvd3 hp (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt h h'))
  have hCriterionEq : ratMatrixToComplex P = (d₀ : ℂ)⁻¹ • ratMatrixToComplex (queryKey P') := by
    rw [show queryKey P' = _ from hPInv, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 d0.ne')]; ext; simp
  have hInvMem : (d₀ : ℂ)⁻¹ ∈ v.V := mem_of_valuation_le_one2 (by simp [un d₀ d0 hHundredLeLam.1])
  have hIntegral : MultiIndex2 v.V.toSubring (ratMatrixToComplex P) := by rw [hCriterionEq]; exact (integral_castMatrix P').smul hInvMem
  have hValTwo : v.V.valuation 2 = 1 := un 2 two_pos (by omega)
  have hPowPos := pow_pos hp.pos (j + 1)
  have hPowCastNe : ((p ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hPowPos.ne'
  have πs : ∀ {x}, ((p ^ (j + 1) : ℕ) : ℂ)⁻¹ * x ∈ v.V → v.V.valuation x < 1 := fun {x} h => by
    have := scaleChain (mul_mem (pow_mem (natCast_mem _ p) j) h) v.lt
    rwa [← mul_assoc, ← pow_succ', ← Nat.cast_pow, mul_inv_cancel_left₀ hPowCastNe] at this
  replace ap := ap (j + 1)
  rw [← Nat.cast_pow] at ap
  have fin := w.c _ _ hPowPos (pow_dvd_pow p j.le_succ)
  have pj : ∀ {X : SquareMatrix D.n ℂ}, isIntegralMatrix v (p ^ (j + 1) : ℕ) X → isIntegralMatrix v (p ^ j : ℕ) X := fun h => by
    have := h.smul (natCast_mem _ p)
    rwa [smul_smul, pow_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne_zero)] at this
  generalize p ^ (j + 1) = N at *
  have i' := mul_eq_one_comm.1 i
  have hDeg := fun σ => dg _ _ (ρ.wt σ)
  have hFixed : ∀ x ∈ degreeBlock 𝔱, ratMatrixToComplex P *ᵥ x = x := fun x m => (mulVec_eq_on_degreeBlock (B := 1) (by simpa using p2) x m).trans (by rw [rat_cast_single_one, one_mulVec])
  have hAdjoin : ∀ s' : Fin ρ.r → ℂ, (∀ σ, s' σ ∈ IntermediateField.adjoin ℚ s ∧ v.V.valuation (s' σ) = 1 ∧ v.V.valuation (s' σ + 1) = 1) →
      ∃ (d : ℕ) (θ : SquareMatrix D.n ℚ) (l : Fin ρ.r → ℂ), d.Coprime p ∧ IsBoundedIsogeny D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧
        (∀ k, ratMatrixToComplex θ *ᵥ ρ.e k = l k.1 ^ (1 - (k.2.1 : ℤ)) • ρ.e k) ∧ ∀ σ, (N : ℂ)⁻¹ * (l σ - s' σ) ∈ v.V := fun s' h => by
    let x := ∑ σ, ((s' σ - 1) / (s' σ + 1)) • ρ.e (σ, 1)
    choose b y m e using fun k => ap (∑ σ, _ * ρ.e (σ, 1) k) (sum_mem fun σ _ => mul_mem (div_mem (sub_mem (h σ).1 (one_mem _))
      (add_mem (h σ).1 (one_mem _))) (s1 _ ((hWt _ k).up (G.le_apply_self _)))) (sum_mem fun σ _ =>
        mul_mem (mul_mem (sub_mem (mem_of_valuation_le_one2 (h σ).2.1.le) (one_mem _)) (mem_of_valuation_le_one2 (by simp [(h σ).2.2]))) (hA _ _))
    have hO := (o.1.2.1 _).1 (p1 (matrixCentralizer b))
    obtain ⟨α, z⟩ : ∃ α : Fin ρ.r → ℂ, ∀ k, ratMatrixToComplex (ad D.L ℚ (P *ᵥ matrixCentralizer b)) *ᵥ ρ.e k = (α k.1 * (1 - (k.2.1 : ℂ))) • ρ.e k :=
      ⟨fun σ => ρ.e.repr (permutationTags (countable_algebraicClosure_rat (P *ᵥ matrixCentralizer b))) (σ, 1), fun k => cast_ad_eq_ad _ ▸ (IsIntegralAutomorph.tor ρ.wt fun σ => by
        rw [ad_mul_vec_antisymm, ← cast_ad_eq_ad, mulVec_eq_on_degreeBlock (B := 0) (by simpa using hO) _ (ρ.tor σ)]; simp).2 k.1 k.2⟩
    have c : ∀ σ, (N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) ∈ v.V := fun σ => by
      have q : ratMatrixToComplex P *ᵥ y = (N : ℂ)⁻¹ • (x - permutationTags (countable_algebraicClosure_rat (P *ᵥ matrixCentralizer b))) := by
        rw [permutationTags_mulVec, ← congrArg (· - _) (hFixed x (sum_mem fun σ _ => Submodule.smul_mem _ _ (ρ.tor σ))), ← mulVec_sub, ← mulVec_smul]
        exact congrArg _ (funext fun k => by simp [x, e, permutationTags, countable_algebraicClosure_rat, matrixCentralizer, hPowCastNe])
      have := MultiIndex2.ad (L := D.L) (hIntegral.mul_vec_eq_of_cm_fixed_torsion m)
      rw [q, dg (ad D.L ℂ ((N : ℂ)⁻¹ • (x - permutationTags (countable_algebraicClosure_rat (P *ᵥ matrixCentralizer b))))) (fun k => (N : ℂ)⁻¹ * (((s' k.1 - 1) / (s' k.1 + 1) - α k.1) * (1 - (k.2.1 : ℂ)))) (fun k => by
        simp [ad_smul, ad_sub, ← cast_ad_eq_ad, x, ad_sum, smul_mulVec, sub_mulVec, sum_mulVec, z, ρ.wt, smul_smul, ← sub_smul, sub_mul]), diagonal_conj_integral_iff i a a'] at this
      simpa using this (t.symm (σ, 0))
    have n : ∀ σ, v.V.valuation (1 - α σ) = 1 ∧ v.V.valuation (1 + α σ) = 1 := fun σ => by
      obtain ⟨-, h1, h2⟩ := h σ
      have := ne_zero_of_valuation_eq_one5 h2
      exact ⟨Eq.trans (congrArg _ (by field_simp; ring)) (valuation_add_eq_one (x := 2 / (s' σ + 1)) (by simp [h2, hValTwo]) (πs (c σ))),
        Eq.trans (congrArg _ (by field_simp; ring)) (valuation_add_eq_one (x := 2 * s' σ / (s' σ + 1)) (by simp [h1, h2, hValTwo])
          ((v.V.valuation.map_neg _).trans_lt (πs (c σ))))⟩
    have dt : ∀ (X : SquareMatrix D.n ℚ) (l : _ → ℂ), (∀ k, v.V.valuation (l k) = 1) → (∀ k, ratMatrixToComplex X *ᵥ ρ.e k = l k • ρ.e k) → X⁻¹ * X = 1 ∧
        MultiIndex2 v.V.toSubring (ratMatrixToComplex X) ∧ ∀ k, ratMatrixToComplex X⁻¹ *ᵥ ρ.e k = (l k)⁻¹ • ρ.e k := fun X l h q => by
      have r : X⁻¹ * X = 1 := nonsing_inv_mul X (Ne.isUnit fun z => by
        have := (Rat.castHom ℂ).map_det X
        rw [z, map_zero, show (Rat.castHom ℂ).mapMatrix X = _ from dg _ _ q, det_mul_right_comm, i', one_mul, det_diagonal] at this
        exact Finset.prod_ne_zero_iff.2 (fun k _ => ne_zero_of_valuation_eq_one5 (h _)) this.symm)
      refine ⟨r, dg _ _ q ▸ (diagonal_conj_integral_iff i a a').2 fun k => mem_of_valuation_le_one2 (h _).le, fun k => ?_⟩
      rw [eq_inv_smul_iff₀ (ne_zero_of_valuation_eq_one5 (h k)), ← mulVec_smul, ← q, mulVec_mulVec, ← rat_cast_int_matrix_mulVec, r, rat_cast_single_one, one_mulVec]
    obtain ⟨r, -, r'⟩ := dt (1 - ad D.L ℚ (P *ᵥ matrixCentralizer b)) (fun k => 1 - α k.1 * (1 - (k.2.1 : ℂ))) (by
      rintro ⟨σ, k⟩
      fin_cases k <;> norm_num [n]) fun k => by
        rw [show ratMatrixToComplex (1 - _) = ratMatrixToComplex 1 - ratMatrixToComplex _ from map_sub (Rat.castHom ℂ).mapMatrix _ _, rat_cast_single_one, sub_mulVec, z, sub_smul, one_mulVec, one_smul]
    have g := homogeneousRep_mul_one_add_ad ρ r
    have f : ∀ a ∈ 𝔱, ((1 - ad D.L ℚ (P *ᵥ matrixCentralizer b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ matrixCentralizer b))) *ᵥ a = a := fun a m => by
      simpa only [← mulVec_mulVec, add_mulVec, sub_mulVec, hO a m, add_zero, sub_zero, one_mulVec] using congrArg (· *ᵥ a) r
    have q : ∀ k, ratMatrixToComplex ((1 - ad D.L ℚ (P *ᵥ matrixCentralizer b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ matrixCentralizer b))) *ᵥ ρ.e k =
        ((1 + α k.1) / (1 - α k.1)) ^ (1 - (k.2.1 : ℤ)) • ρ.e k := fun k => by
      rw [rat_cast_int_matrix_mulVec, show ratMatrixToComplex (1 + _) = ratMatrixToComplex 1 + ratMatrixToComplex _ from map_add (Rat.castHom ℂ).mapMatrix _ _, rat_cast_single_one, ← mulVec_mulVec, add_mulVec, z,
        one_mulVec, mulVec_add, mulVec_smul, r', smul_smul, ← add_smul]
      refine congrArg (· • _) ?_
      obtain ⟨σ, k⟩ := k
      fin_cases k <;> norm_num <;> ring
    generalize (1 - ad D.L ℚ (P *ᵥ matrixCentralizer b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ matrixCentralizer b)) = θ at g f q
    obtain ⟨r, m1, r'⟩ := dt θ _ (fun k => by simp [n]) q
    obtain ⟨d, e0, e1, A, e2⟩ := exists_coprime_denominator2 hp m1
    obtain ⟨d', hdPrime, g1, A', g2⟩ := exists_coprime_denominator2 hp (dt _ _ (fun k => by simp [n]) r').2.1
    have r1 := mul_eq_one_comm.1 r
    refine ⟨d * d', θ, fun σ => (1 + α σ) / (1 - α σ), e1.mul_left g1, absoluteHeight_iff.2 ⟨mul_pos e0 hdPrime, r1, hom_of_fixed o.1.1.2.2 g r1 f, hom_of_fixed o.1.1.2.2 (g.inv2 r1) r fun a m => by
      conv_lhs => rw [← f a m, mulVec_mulVec, r, one_mulVec], ⟨(d' : ℤ) • A, by rw [castMatrix_zsmul, e2, smul_smul, mul_comm d]; push_cast; rfl⟩,
        (d : ℤ) • A', by rw [castMatrix_zsmul, g2, smul_smul]; push_cast; rfl⟩, f, q, fun σ => ?_⟩
    have := ne_zero_of_valuation_eq_one5 (h σ).2.2
    have := ne_zero_of_valuation_eq_one5 (n σ).1
    rw [show _ * (_ - s' σ) = -((N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) * ((s' σ + 1) / (1 - α σ))) by field_simp; ring]
    exact neg_mem (mul_mem (c σ) (mem_of_valuation_le_one2 (by simp [n, (h σ).2.2])))
  have fx : ∀ k, smooth_hypersurfaces_result u *ᵥ LinearGroup.auxWidth (matrixCentralizer (P' *ᵥ Pi.single k 1)) = LinearGroup.auxWidth (matrixCentralizer (P' *ᵥ Pi.single k 1)) := fun k => (LinearGroup.transports_iff_limMatrix w.c).1 (hW _ (by
    rw [LinearGroup.int_cast_mulVec_rat, hPInv, smul_mulVec]; exact 𝔱.smul_mem _ (p1 _)))
  have mU := integral_castMatrix (S := v.V.toSubring) (u N)
  have c1 : isIntegralMatrix v N ((ratMatrixToComplex (queryKey (u N)) - 1) * ratMatrixToComplex P) := by
    have := (divisible_of_congruent (v := v) (A := u N * P') (B := P') fun x y => by
      simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using (LinearGroup.congr_mulVec_iff_limMatrix w.c).2 (fx y) N hPowPos x).smul hInvMem
    rwa [smul_comm, intMatrixToRat_mul, rat_cast_int_matrix_mulVec, ← sub_one_mul, ← mul_smul_comm, ← hCriterionEq] at this
  have c2 : ∀ σ, isIntegralMatrix v N (ratMatrixToComplex (queryKey (u N)) * ad D.L ℂ (ρ.e (σ, 1)) - ad D.L ℂ (ρ.e (σ, 1)) * ratMatrixToComplex (queryKey (u N))) := fun σ => by
    rw [← hFixed _ (ρ.tor σ), hCriterionEq, pi_eq_sum_univ' (ρ.e _)]
    simp only [isIntegralMatrix, mulVec_sum, mulVec_smul, smul_mulVec, ad_sum, ad_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_comm (N : ℂ)⁻¹]
    intro x y
    rw [Matrix.sum_apply]
    refine sum_mem fun k _ => (MultiIndex2.smul (MultiIndex2.smul ?_ hInvMem) (hA _ _)) x y
    have e : queryKey (ad D.L ℤ (P' *ᵥ Pi.single k 1)) = ((1 : ℕ) : ℚ) • ad D.L ℚ (matrixCentralizer (P' *ᵥ Pi.single k 1)) :=
      (ad_map_ringHom (Int.castRingHom ℚ) _).trans (one_smul ℚ _).symm
    have := divisible_of_congruent (v := v) (congruent_of_intertwining w.c w.c (by rw [← LinearGroup.adjoint_ratEmbed, w.h, fx]) e e hPowPos)
    rwa [intMatrixToRat_mul, intMatrixToRat_mul, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, e, Nat.cast_one, one_smul, cast_ad_eq_ad, show permutationTags (countable_algebraicClosure_rat (matrixCentralizer (P' *ᵥ Pi.single k 1))) = ratMatrixToComplex (queryKey P') *ᵥ Pi.single k 1 from
      funext fun x => by simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer]] at this
  have hCongr : isIntegralMatrix v N ((ratMatrixToComplex (queryKey (u N)))ᵀ * killingMatrix2 D.L ℂ * ratMatrixToComplex (queryKey (u N)) - killingMatrix2 D.L ℂ) := by
    have := divisible_of_congruent (v := v) ((congr_iff_limMatrix_eq ((IsCoherentSeq.mul (u := fun N => (u N)ᵀ) (fun _ _ a b x y => w.c _ _ a b y x) (.const (killingMatrix2 D.L ℤ))).mul w.c)
      (.const (killingMatrix2 D.L ℤ))).2 (by rw [limMatrix_mul, limMatrix_mul, preservesLie_complexify, show ratMatrixToAlgebra (LinearGroup.queryKey (killingMatrix2 D.L ℤ)) = _ from (LinearGroup.killingMatrix_ratEmbed D.L).symm]; exact w.h.killingMatrix2 w.i) N hPowPos)
    rwa [intMatrixToRat_mul, intMatrixToRat_mul, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, map_ratCast_intCast (killingMatrix2 D.L ℤ)] at this
  have hIntegralProd : MultiIndex2 (IntermediateField.adjoin ℚ s).toSubalgebra.toSubring (E' * ratMatrixToComplex (queryKey (u N)) * E) := (MultiIndex2.mul (fun x y =>
    s1 _ (hMatBound x y)) (integral_castMatrix _)).mul fun x y => s1 _ ((hEntry x y).up (G.le_apply_self _))
  have hProdIntegral := (a'.mul mU).mul a
  obtain ⟨X, hXDef⟩ : ∃ X, X = E' * ratMatrixToComplex (queryKey (u N)) * E := ⟨_, rfl⟩
  have hEq : ratMatrixToComplex (queryKey (u N)) = E * X * E' := by simp only [hXDef, ← mul_assoc, i', one_mul]; rw [mul_assoc, i', mul_one]
  rw [← hXDef] at hIntegralProd hProdIntegral
  have lc : ∀ Y : SquareMatrix D.n ℂ, E' * (E * Y) = Y := fun Y => by rw [← mul_assoc, i, one_mul]
  have x1 : ∀ x y, (t y).2 = 1 → (N : ℂ)⁻¹ * (X - 1) x y ∈ v.V := fun x y h => by
    have q : ∀ z, (ratMatrixToComplex P * E) z y = E z y := fun z => by
      simp only [mul_apply, hTMem]
      exact congrFun (hFixed _ (h ▸ ρ.tor (t y).1 : ρ.e ((t y).1, (t y).2) ∈ _)) z
    have := ((c1.q a').r a) x y
    rw [← mul_assoc, mul_assoc _ _ E, Matrix.smul_apply, mul_apply] at this
    simp only [q] at this
    rwa [← mul_apply, mul_sub, sub_mul, ← hXDef, mul_one, i] at this
  have hOffDiag : isIntegralMatrix v N (X - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    · simp [n]
    by_cases h : (t y).2 = 1
    · simpa [n] using x1 x y h
    have := (((c2 (t y).1).q a').r a) x y
    rw [hDeg, hEq] at this
    simp only [mul_sub, sub_mul, mul_assoc, lc, i, mul_one, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ n,
      sub_zero, Function.comp] at this ⊢
    rw [mul_comm _ (X x y), ← mul_sub, ← smul_mul_assoc] at this
    refine mem_of_valuation_le_one2 (Eq.trans_le (Eq.symm ((map_mul ..).trans (mul_right_eq_self₀.2 (.inl ?_)))) (valuation_aeval_le_one this))
    have n' := t.injective.ne n
    generalize t x = x', t y = y' at *
    obtain ⟨τ, x'⟩ := x'
    obtain ⟨σ, y'⟩ := y'
    by_cases e : σ = τ <;> fin_cases x' <;> fin_cases y' <;> simp [e] at h n' ⊢ <;> norm_num [hValTwo]
  have vK := (MultiIndex2.mul (M := Eᵀ) (fun x y => a y x) integralMatrix_killingMatrix).mul a
  have hDiagIntegral : MultiIndex2 v.V.toSubring (diagonal fun x => X x x) := fun x y => by rw [diagonal_apply]; split_ifs; exacts [hProdIntegral x x, zero_mem _]
  have hCombined := (((hCongr.q (A := Eᵀ) fun x y => a y x).r a).sub2 ((isIntegralMatrix.r (X := (X - diagonal fun x => X x x)ᵀ) (fun x y => hOffDiag y x) vK).r hProdIntegral)).sub2
    (hOffDiag.q (hDiagIntegral.mul vK))
  rw [show Eᵀ * (_ - killingMatrix2 D.L ℂ) * E = Xᵀ * (Eᵀ * killingMatrix2 D.L ℂ * E) * X - Eᵀ * killingMatrix2 D.L ℂ * E by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, hEq]; simp only [mul_assoc, i, mul_one, transpose_mul],
    transpose_sub, diagonal_transpose] at hCombined
  have hEntryNe : ∀ σ, (Eᵀ * killingMatrix2 D.L ℂ * E) (t.symm (σ, 0)) (t.symm (σ, 2)) ≠ 0 := fun σ z => by
    refine mt (det_eq_zero_of_row_eq_zero (A := Eᵀ * killingMatrix2 D.L ℂ * E) (t.symm (σ, 0))) (by
      simp [det_ne_zero_of_left_inverse i, killing_det_ne_zero D.mem]) (t.symm.surjective.forall.2 fun ⟨τ, k⟩ => ?_)
    have := congrArg (fun Y => (Eᵀ * Y * E) (t.symm (σ, 0)) (t.symm (τ, k))) (ad_skew_killing (L := D.L) (ρ.e (σ, 1)))
    simp only [mul_add, add_mul, ← mul_assoc, ← transpose_mul] at this
    rw [hDeg, mul_assoc _ E', mul_assoc _ _ E, mul_assoc _ _ E, mul_assoc _ E', i, mul_one, transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc Eᵀ,
      ← mul_assoc _ E] at this
    generalize Eᵀ * killingMatrix2 D.L ℂ * E = K at *
    by_cases e : σ = τ <;> fin_cases k <;> first | simpa [e] using this | simpa [e] using z
  generalize Eᵀ * killingMatrix2 D.L ℂ * E = K at *
  rw [show ∀ d : SquareMatrix D.n ℂ, Xᵀ * K * X - K - (Xᵀ - d) * K * X - d * K * (X - d) = d * K * d - K from fun d => by noncomm_ring] at hCombined
  obtain ⟨l, el⟩ : ∃ l : _ → ℂ, ∀ k, l k = X (t.symm k) (t.symm k) := ⟨_, fun _ => rfl⟩
  have hLMem : ∀ σ, (N : ℂ)⁻¹ * (l (σ, 0) * l (σ, 2) - 1) ∈ v.V := fun σ => by
    have := hEntryNe σ
    refine Set.mem_of_eq_of_mem ?_ (mul_mem (hCombined (t.symm (σ, 0)) (t.symm (σ, 2))) (hAPrimeProp (t.symm (σ, 0)) (t.symm (σ, 2))))
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, ← el, smul_eq_mul]
    field_simp
  have lv : ∀ k, l k ∈ v.V := fun k => el k ▸ hProdIntegral _ _
  have hValL : ∀ σ, v.V.valuation (l (σ, 0)) = 1 := fun σ => (valuation_aeval_le_one (lv _)).eq_of_not_lt fun h =>
    (scaleChain (lv (σ, 2)) h).ne (by simpa using valuation_add_eq_one (map_one _) (πs (hLMem σ)))
  choose k k1_2 k2 using fun σ => show ∃ k : ℕ, (0 < k ∧ k < 3) ∧ v.V.valuation (l (σ, 0) / k + 1) = 1 by
    by_cases h : v.V.valuation (l (σ, 0) + 1) < 1
    · exact ⟨2, by omega, Eq.trans (congrArg _ (by push_cast; ring)) (valuation_add_eq_one (x := 2⁻¹) (by simp [hValTwo]) (scaleChain (x := 2⁻¹) (mem_of_valuation_le_one2 (by simp [hValTwo])) h))⟩
    · exact ⟨1, by omega, by simpa using (valuation_aeval_le_one (add_mem (lv _) (one_mem _))).eq_of_not_lt h⟩
  have hValK : ∀ σ, v.V.valuation (k σ) = 1 := fun σ => un _ (k1_2 σ).1 (by have := k1_2 σ; omega)
  obtain ⟨d, θ, μ, e1, e2, hFirstSpec, hSecondSpec, hThirdSpec⟩ := hAdjoin (k ·) fun σ => ⟨natCast_mem _ _, hValK σ, Nat.cast_succ (R := ℂ) _ ▸ un _ (k σ).succ_pos (by have := k1_2 σ; omega)⟩
  obtain ⟨d', θ', μ', g1, g2, hFirstSpecB, hSecondSpecB, hThirdSpecB⟩ := hAdjoin (fun σ => l (σ, 0) / k σ) fun σ => ⟨div_mem (el _ ▸ hIntegralProd _ _) (natCast_mem _ _), by simp [hValL, hValK], k2 σ⟩
  have m1 : ∀ σ, v.V.valuation (μ' σ) = 1 := fun σ => by simpa using valuation_add_eq_one (x := l (σ, 0) / k σ) (by simp [hValL, hValK]) (πs (hThirdSpecB σ))
  have hProdMem : ∀ σ, (N : ℂ)⁻¹ * (μ σ * μ' σ - l (σ, 0)) ∈ v.V := fun σ => by
    have := ne_zero_of_valuation_eq_one5 (hValK σ)
    convert add_mem (mul_mem (hThirdSpec σ) (mem_of_valuation_le_one2 (m1 σ).le)) (mul_mem (hThirdSpecB σ) (natCast_mem _ (k σ))) using 1
    field_simp; ring
  have z : isIntegralMatrix v N (diagonal ((fun k => (μ k.1 * μ' k.1) ^ (1 - (k.2.1 : ℤ))) ∘ t) - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    swap
    · simp [n]
    obtain ⟨⟨σ, k⟩, rfl⟩ := t.symm.surjective y
    have hValProd : v.V.valuation (μ σ * μ' σ) = 1 := by simpa using valuation_add_eq_one (hValL σ) (πs (hProdMem σ))
    have := ne_zero_of_valuation_eq_one5 hValProd
    have hK := hProdMem σ
    simp only [n, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp, t.apply_symm_apply, ← el, smul_eq_mul]
    generalize μ σ * μ' σ = y at *
    fin_cases k
    · simpa using hK
    · simpa [← el, ← mul_neg] using neg_mem (x1 (t.symm (σ, 1)) (t.symm (σ, 1)) (by simp))
    · refine Set.mem_of_eq_of_mem ?_ (neg_mem (mul_mem (add_mem (hLMem σ) (mul_mem hK (lv (σ, 2)))) (mem_of_valuation_le_one2 (x := y⁻¹) (by simp [hValProd]))))
      norm_num; field_simp; ring
  have z' := ((z.sub2 hOffDiag).q a).r a'
  rw [sub_sub_sub_cancel_right, mul_sub, sub_mul, ← hEq, ← dg (ratMatrixToComplex (θ * θ')) _ fun k => by
    rw [rat_cast_int_matrix_mulVec, ← mulVec_mulVec, hSecondSpecB, mulVec_smul, hSecondSpec, smul_smul, mul_zpow, mul_comm]] at z'
  obtain ⟨c, c0, cp, B, eB⟩ := exists_coprime_denominator2 (v := v) hp (α := (p ^ j : ℚ)⁻¹ • (θ * θ' - queryKey (u (p ^ j)))) (by
    have := (pj z').sub2 (divisible_of_congruent fin)
    rw [sub_sub_sub_cancel_right] at this
    exact fun x y => by simpa using this x y)
  refine ⟨d * d' * c, θ * θ', ((d * d' : ℕ) : ℤ) • B, (e1.mul_left g1).mul_left cp, mul_one (θ * θ') ▸ isogeny_trans (isogeny_trans e2 g2) (admissible_one2 c0),
    fun a m => by rw [← mulVec_mulVec, hFirstSpecB a m, hFirstSpec a m], ?_⟩
  rw [castMatrix_zsmul, eB, smul_smul, smul_smul, smul_smul]
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  congr 1; push_cast; field_simp

end PureShimura2.hwLe.natSmulCancels
