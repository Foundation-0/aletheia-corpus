/- Reading edition
Combines quantitative adjoint-basis congruence, bounded models and finiteness inputs to
derive a quantitative representative subgroup conjugacy and index statement with iterated
height bounds.
-/

import P.SpecialPoints.K.KillingMatrixBounds
import P.PureShimura.K.KillingFormEigenvalueObstruction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)
open PureShimura2.ModPFrobenius

open IsLocalRing in
theorem growthBound_of_core_statements {F : ℕ → ℕ} (inducedMap : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (hCombined3 : LinearGroup.IntegralScalingHeightBound) (hkLe3 : isotropic_rank_one_pair_orthogonal_mod_sq) (finiteness_branch_of_auxiliary_results : isotropic_lines_card_le_succ) (main_statement_of_theta_inputs : PureShimuraBounds2.M.AdjointBasisCongruenceSpan F) : PureShimuraBounds2.M.RepSubgroupConjAndIndex (PureShimuraBounds2.hxPolar F) := fun D 𝔱 ρ M R sd project2 lv => by
  classical
  obtain ⟨E, E', t, i, -, -, hDegE, dg⟩ := exists_algebraic_eigenbasis ρ
  have hDiagRho := dg _ _ ρ.lieCenter.2.2
  have am : ∀ {S : Subring ℂ}, MultiIndex2 S E → MultiIndex2 S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (diagonal_conj_integral_iff i a a').1 (hDiagRho ▸ map_ratCast_intCast ρ.ω ▸ integral_castMatrix ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have := inducedMap.selectCoordinateBlock sd.1
  obtain ⟨M0, hM0, hM0Spec⟩ := id lv
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le sd.2.1.1
  have hEWeights : ∀ x y, PureShimuraBounds2.flagWeightsSatisfy R (E x y) := fun x y => hDegE x y ▸ project2.2.2.1 _ (x, ())
  have hIndexBound := inducedMap.bounded_inverse_entries hEWeights i nn
  have hRhoWeights : ∀ σ, PureShimuraBounds2.flagWeightsSatisfy (F (F (F R))) (ρ.a σ) := fun σ => by
    have := inducedMap.bounded_matrix_mul (inducedMap.bounded_matrix_mul hIndexBound (E' := ratMatrixToComplex (queryKey ρ.ω)) (fun x y => (PureShimuraBounds2.M.rat_cast_complex (project2.2.2.2 x y)).up) (by omega)) (fun x y => (hEWeights x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [map_ratCast_intCast, hDiagRho, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  intro p hp d V l σ
  obtain ⟨v, rfl⟩ : ∃ v : Place2 p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have mv : ∀ {b z}, PureShimuraBounds2.flagWeightsSatisfy b z → b < p → z ∈ v.V := fun h o => PureShimuraBounds2.M.large_primes_mem_valuation h p hp o _ l
  have hMLtP : M < p := by omega
  have a : MultiIndex2 v.V.toSubring E := fun x y => mv (hEWeights x y) (by omega)
  have a' : MultiIndex2 v.V.toSubring E' := fun x y => mv (hIndexBound x y) (by omega)
  have k := mv (PureShimuraBounds2.AlgebraicHeight.bounded_inv (inducedMap.bounded_det2 (PureShimuraBounds2.M.killing_matrix_entry_bounded inducedMap sd) (by omega))) (by omega)
  have u := fun σ τ => mv (PureShimuraBounds2.AlgebraicHeight.bounded_inv (inducedMap.bounded_sub3 (hRhoWeights σ) (hRhoWeights τ))) (by omega)
  have sp : ∀ j (A B : SquareMatrix D.n ℂ), (∀ s ∈ castMap2 '' (D.level2 M : Set (IntGL D.n)), MultiIndex2 v.V.toSubring (A * ratMatrixToComplex s * B)) →
      MultiIndex2 v.V.toSubring (A * ratMatrixToComplex (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := main_statement_of_theta_inputs D M R sd lv project2.1.2.1 j
    rw [q, show ratMatrixToComplex (∑ γ ∈ S, c γ • castMap2 γ) = ∑ γ ∈ S, (c γ : ℂ) • ratMatrixToComplex (castMap2 γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv (PureShimuraBounds2.M.rat_cast_complex (m γ w).2) (by omega)) x y
  have := Nat.le_of_dvd M0 hM0
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using scaleChain m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have hMuInv : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (hMuInv β ▸ inv_mem_bad_set k h), fun γ m => ?_, by_contra fun n => bad_set_not_ad_integral k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact congruence_mul_mem_bad_set hCombined3 hM0 b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, hMuInv, e] at b
      rw [← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec]
      exact (congrArg (fun X => MultiIndex2 _ (ratMatrixToComplex X)) b).mpr (integral_castMatrix _)
    have := Fact.mk hp
    have := tailWittPolynomial (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : SquareMatrix D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : SquareMatrix D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (hDiagRho.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have hKillingDetCast : ∀ (R : Type) [CommRing R], (killingMatrix2 D.L R).det = (killingMatrix2 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, hWBound, hWSpec, hMemWOfEq⟩ := exists_small_nondegenerate_subspace ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.lieCenter.1.ne n)) (u _ _) ((residue_eq_zero_iff10 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (killing_transpose_omega ρ _) (fun z => nu (killing_det_ne_zero D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((hKillingDetCast _).symm.trans z)
        rw [hKillingDetCast, e, Int.cast_mul, Int.cast_natCast]; exact scaleChain (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := finiteness_branch_of_auxiliary_results _ p _ W (by omega) killing_matrix_transpose hWBound hWSpec
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hKillingProductCast : ∀ {B B' : SquareMatrix D.n ℤ} {β β'}, queryKey B = (p : ℚ) • β → queryKey B' = (p : ℚ) • β' → queryKey (Bᵀ * killingMatrix2 D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * killingMatrix2 D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [intMatrixToRat_mul, intMatrixToRat_mul, show queryKey Bᵀ = (queryKey B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let liftCondition := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, queryKey B = (p : ℚ) • μ β ∧ sameValueAt (p ^ 2) (Bᵀ * killingMatrix2 D.L ℤ * B) 0 ∧
      ∃ u : Vec2 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, liftCondition β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := mem_H_iff.1 h
      obtain ⟨-, hBetaSpec, hBetaAux, -, ⟨B, eB⟩, -⟩ := absoluteHeight_iff.1 b
      have o : Bᵀ * killingMatrix2 D.L ℤ * B = (p : ℤ) ^ 2 • killingMatrix2 D.L ℤ := intMatrixToRat_injective (by rw [hKillingProductCast eB eB, L.harm.killingMatrix2 hBetaAux.1 hBetaSpec, castMatrix_zsmul]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ killingMatrix2 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, killingMatrix2, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have hCastBEq : B.map Int.cast = (p : ℂ) • ratMatrixToComplex (μ β) := (map_ratCast_intCast B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have hXMemW : ∀ j, x j ∈ W := fun j => hMemWOfEq _ (funext fun y => by
        have := (residue_eq_zero_iff10 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : SquareMatrix D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * ratMatrixToComplex (μ β) : SquareMatrix D.n ℂ) := by
            rw [← mul_smul_comm, ← hCastBEq, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (scaleChain (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * ratMatrixToComplex (μ β) y j by simpa [e] using congrFun₂ hCastBEq y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (hXMemW j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (hXMemW j) _ (hXMemW j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨killingMatrix2 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, liftCondition β s → liftCondition β' s → MultiIndex2 v.V.toSubring (ratMatrixToComplex ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using hkLe3 _ p _ B B' s hp (by omega) killing_matrix_transpose (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : queryKey (of Z) = (μ β)ᵀ * killingMatrix2 D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (hKillingProductCast e e') x y))
      refine hcAux7 k ?_
      have := integral_castMatrix (S := v.V.toSubring) (of Z)
      rwa [o, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, show ratMatrixToComplex (killingMatrix2 D.L ℚ) = killingMatrix2 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show ratMatrixToComplex (μ β)ᵀ = (ratMatrixToComplex (μ β))ᵀ from rfl, ← killing_mul_inv_eq_transpose h.1, mul_assoc, ← rat_cast_int_matrix_mulVec] at this
    choose! y hy using fun s (h : ∃ β, liftCondition β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := exists_mem_principalCongruence_eq_mul hp (Nat.coprime_of_lt_prime M0.ne' hMLtP hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (eqv_trans c'.1.2.1 (eqv_symm h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, hMuInv, e, ← mul_assoc, admissible_inv_mul c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using IsIntegralAutomorph.automorph_fixing_middle_diagonal ρ.wt (homogeneous_rep_of_height hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (ratMatrixToComplex δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (complexify_action_mulVec δ _).symm.trans (congrArg permutationTags ((realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (f a m))))) (ρ.tor τ)
  have hDiagX := dg _ _ hx
  have hXValuation : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk hDiagX fun j => hXValuation _
  obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 hk
  have q' := eqv_conj_of_denominators (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (absoluteHeight_iff.1 h).2.2.2.2.1.choose_spec (absoluteHeight_iff.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (entries_mem_lift_of_coprime (v := v) hp co h).le lift_ring_le_valuation_subring
  have r' := (entries_mem_lift_of_coprime (v := v) hp co (admissible_inv h)).le lift_ring_le_valuation_subring
  refine mem_H_iff.2 ⟨height_of_eqv_product hp v co h (admissible_inv h) (absoluteHeight_iff.2 ⟨hp.pos, h1, h2, h3, exists_int_matrix_eq_prime_smul hp hk c1, exists_int_matrix_eq_prime_smul hp (admissible_inv hk) c2⟩) (castMatrix_one3.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (commute_inv_of_commute h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((rat_cast_int_matrix_mulVec ..).trans (Eq.trans ?_ (rat_cast_int_matrix_mulVec ..).symm))
    exact IsIntegralAutomorph.matrix_ext_of_basis_mulVec ρ.e fun j => by simp only [map_ratCast_intCast, ← mulVec_mulVec, ρ.lieCenter.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← mul_assoc, ← mul_assoc, shifted_omega_commutes c, mul_assoc (ratMatrixToComplex η), dg (_ * ratMatrixToComplex δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.lieCenter.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((diagonal_conj_integral_iff i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (mem_of_valuation_le_one2 (by simp [hXValuation, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec, mul_assoc, mul_assoc, admissible_inv_mul h, mul_one, ← mul_assoc, admissible_inv_mul h, one_mul, hDiagX, diagonal_conj_integral_iff i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (mem_of_valuation_le_one2 ?_) l
    simpa [hXValuation] using valuation_aeval_le_one (this (t.symm (σ, 2)))

end PureShimura2.hwLe.natSmulCancels
