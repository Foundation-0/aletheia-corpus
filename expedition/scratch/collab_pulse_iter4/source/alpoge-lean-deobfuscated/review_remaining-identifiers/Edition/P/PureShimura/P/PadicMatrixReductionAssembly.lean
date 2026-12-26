/- Reading edition
Relates p-adic matrix congruences to reductions modulo pᵐ, proves p-adic matrices are
determined by all reductions, and combines these with earlier inputs to discharge torsion,
closure and polarization statements.
-/

import P.PureShimura.U.UnipotentTwistVanishingProof
import P.PureShimura.P.PadicLimitsAndPowerSums
import P.PureShimura.I.InverseGaloisMatchingProperties
import P.PureShimura.F.FrobeniusValuationsOnComplexNumbers
import P.Siegel.A.AlgebraicHeightBoundHypotheses

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.HasPairedFlagTransfer.K
open Matrix Polynomial PureShimura2.L
open Lie (monoElt isAutomorphismMatrix)
open NormedSpace (exp)
open AdicBranch (ArithmeticCompatibleForms CombinedMaskIndex cartan_form_lie_y ev)
open hasTranslationInvariantSize (Invariant2 One)
open PureShimura2.LinearGroup (sameValueAt_trans sameValueAt_symm sameValueAt_mul2 congr_refl2 sameValueAt_of_dvd)
variable {n p : ℕ} [f : Fact p.Prime]

theorem neat_of_congruent_two_p : CongruenceSubgroupNeat := fun n p _ j a h => by
  choose A hA using h
  obtain rfl : a = 1 + (2 * p : ℤ_[p]) • of A := Matrix.ext fun i i' => eq_add_of_sub_eq' (hA i i')
  exact neat_one_add_two_p_smul (j.comp PadicInt.Coe.ringHom) (j.injective.comp Subtype.val_injective) _
theorem jacobian_det_ne_zero_of_relations : GaloisEquivarianceOfCharpoly := fun n p _ j 𝒮 Q h => by
  letI := j.toAlgebra
  obtain ⟨τ, β, s, F, i, rfl⟩ := exists_scaled_trace_projection ℚ_[p] Q
  have e : ∀ a, evalEntries (∑ b ∈ s, β b • (F b).map (algebraMap ℚ_[p] ℂ)) (complexPadicMatrix j a) = ∑ b ∈ s, ev (.id _) (F b) (cartan_form_lie_y a) • β b := fun a =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => (MvPolynomial.smul_eval _ _ _).trans ((mul_comm _ _).trans
      (congrArg (· * _) ((MvPolynomial.eval_map _ _ _).trans (MvPolynomial.eval₂_comp_left j (.id _) _ _).symm))))
  replace h := fun a m => linearIndependent_iff'.1 i s _ ((e a).symm.trans (h a m))
  refine ⟨fun a k => (e a).trans (Finset.sum_eq_zero fun b m => smul_eq_zero_of_left ?_ _), fun Θ k t => (map_sum _ _ _).trans
    (Finset.sum_eq_zero fun b m => (MvPolynomial.smul_eval _ _ _).trans (mul_eq_zero_of_right _ (eval_exp_smul_eq_zero _ Θ (fun N =>
      by rw [MvPolynomial.eval₂_map]; exact k _ (fun a l => h a l b m) N) t)))⟩
  choose c c1 c2 using k
  exact tendsto_nhds_unique (tendsto_eval_of_padic_congr (F b) a c c2) (tendsto_const_nhds.congr fun l => (h _ (c1 l) b m).symm)
theorem powerSumRealizability_of_residueLifting (guardedPhi : Siegel2.FrobeniusProjectiveFiltration.ResiduePowerLifting) : PowerSumRealizability := fun n Φ 𝔞 c h k => by
  obtain ⟨ψ, e⟩ := guardedPhi _ _ ℂ ((Ideal.Quotient.mk 𝔞).comp (MvPolynomial.aeval (R := ℂ) Φ).toRingHom) (MvPolynomial.eval c)
    ((aeval_powerSums_isIntegral Φ fun j => ⟨_, h j⟩).trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective))
    fun F m => k F (Ideal.Quotient.eq_zero_iff_mem.1 m)
  have : MvPolynomial.eval (fun i => ψ (Ideal.Quotient.mk 𝔞 (.X i))) = ψ.comp (Ideal.Quotient.mk 𝔞) := MvPolynomial.ringHom_ext
    (fun a => by simpa using (DFunLike.congr_fun e (.C a)).symm) (by simp)
  exact ⟨_, fun g m => by rw [this, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero],
    fun s => by simpa [this] using DFunLike.congr_fun e (.X s)⟩

abbrev castMatrixPadic (p : ℕ) [Fact p.Prime] : SquareMatrix n ℤ →+* SquareMatrix n ℤ_[p] := (Int.castRingHom _).mapMatrix
abbrev hFinMod (m : ℕ) : SquareMatrix n ℤ_[p] →+* SquareMatrix n (ZMod (p ^ m)) := (PadicInt.toZModPow m).mapMatrix
abbrev hControl5 (N : ℕ) : SquareMatrix n ℤ →+* SquareMatrix n (ZMod N) := (Int.castRingHom _).mapMatrix
theorem padic_dvd_iff_reduce_eq {m : ℕ} {a b : SquareMatrix n ℤ_[p]} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') ↔ hFinMod m a = hFinMod m b :=
  (forall₂_congr fun _ _ => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]; rfl).trans
    Matrix.ext_iff
theorem reduce_intCast_eq (m : ℕ) (A : SquareMatrix n ℤ) : hFinMod m (castMatrixPadic p A) = hControl5 _ A := Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow m) _
theorem padic_dvd_int_iff_reduce_eq {m : ℕ} {a : SquareMatrix n ℤ_[p]} {A : SquareMatrix n ℤ} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - A i i') ↔ hFinMod m a = hControl5 _ A :=
  (padic_dvd_iff_reduce_eq (b := castMatrixPadic p A)).trans (by rw [reduce_intCast_eq])
theorem eq_of_reduce_eq_all {a b : SquareMatrix n ℤ_[p]} (h : ∀ m, hFinMod m a = hFinMod m b) : a = b :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun m => congrFun₂ (h m) i j
theorem exists_padic_limit (u : ℕ → SquareMatrix n ℤ) (h : ∀ m, sameValueAt (p ^ m) (u m) (u (m + 1))) : ∃ a : SquareMatrix n ℤ_[p], ∀ m, hFinMod m a = hControl5 _ (u m) :=
  (exists_padic_matrix_limit u fun m i i' => by exact_mod_cast sameValueAt_symm (h m) i i').imp fun _ k m => padic_dvd_int_iff_reduce_eq.1 (k m)
theorem isLieAut_of_padic_approx {L : LieLattice2 n} {a : SquareMatrix n ℤ_[p]} {u : ℕ → SquareMatrix n ℤ} (h : ∀ m, hFinMod m a = hControl5 _ (u m)) {v} (i : sameValueAt (p ^ 1) (v * u 1) 1)
    (k : ∀ m x, sameValueAt (p ^ m) (u m * ad L ℤ x) (ad L ℤ (u m *ᵥ x) * u m)) : isAutomorphismMatrix L a := by
  refine ⟨(isUnit_iff_isUnit_det a).2 (by_contra fun z => ?_), fun x => eq_of_reduce_eq_all fun m => ?_⟩
  · have : Fact (1 < p ^ 1) := ⟨(pow_one p).symm ▸ f.1.one_lt⟩
    have e := congrArg det ((map_mul (hControl5 _) _ _).symm.trans ((LinearGroup.congr_iff_reduce_eq2.1 i).trans (map_one (hControl5 _))))
    rw [det_mul, ← h, ← RingHom.map_det _ a, show PadicInt.toZModPow 1 a.det = 0 from (PadicInt.ker_toZModPow 1).ge (by
      rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p]), mul_zero, det_one] at e
    exact zero_ne_one e
  choose z hz using fun i => ZMod.intCast_surjective (PadicInt.toZModPow m (x i))
  have e : ∀ (x : Vec2 n ℤ_[p]) (z : Vec2 n ℤ), (∀ i, (z i : ZMod (p ^ m)) = PadicInt.toZModPow m (x i)) →
      hFinMod m (ad L _ x) = hControl5 _ (ad L ℤ z) := fun x z h => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, h, -zsmul_eq_mul]
  rw [map_mul, map_mul, e x z hz, e _ (u m *ᵥ z) fun i => by
    simp [mulVec, dotProduct, hz, show ∀ j, PadicInt.toZModPow m (a i j) = u m i j from congrFun₂ (h m) i], h, ← map_mul, ← map_mul]
  exact LinearGroup.congr_iff_reduce_eq2.1 (k m z)

theorem derivation_kernel_of_local_constancy (instCharPResidue : hasTranslationInvariantSize.PlaceExistenceHypothesis) (fin : hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) : DerivationKernelCondition := fun D C k y l fl hk => by
  have p0 := pow_pos fl.1.pos
  choose! ρ h using fun σ (f : Invariant2 k σ) => show ∃ a : SquareMatrix D.n ℤ_[l], ∀ u, C.GaloisCompatibleData σ y y u → ∀ m, hFinMod m a = hControl5 _ (u (l ^ m)) from
    let ⟨u, m⟩ := (zilber_pink_of_orthogonal_to_both D C k y hk).2.1 σ f
    (exists_padic_limit _ fun i => (C.wf _ _ _ _ m).2.2.2.1 _ _ (p0 (i + 1)) (pow_dvd_pow l i.le_succ)).imp fun _ e v m' i =>
      (e i).trans (LinearGroup.congr_iff_reduce_eq2.1 ((fin D C k y hk _ (p0 i)).1 σ u v m m'))
  have mul : ∀ σ τ, Invariant2 k σ → Invariant2 k τ → ρ (σ * τ) = ρ σ * ρ τ := fun σ τ a b => eq_of_reduce_eq_all fun m => by
    obtain ⟨u, c⟩ := (zilber_pink_of_orthogonal_to_both D C k y hk).2.1 σ a
    obtain ⟨v, d⟩ := (zilber_pink_of_orthogonal_to_both D C k y hk).2.1 τ b
    rw [map_mul, h σ a u c, h τ b v d, h _ ((hasTranslationInvariantSize.fixingSubgroup k).mul_mem a b) _ (C.mul _ _ _ _ _ _ _ d c), map_mul]
  refine ⟨ρ, fun σ f => ?_, fun k' r m σ _ le hSpec f => ?_⟩
  · obtain ⟨u, c⟩ := (zilber_pink_of_orthogonal_to_both D C k y hk).2.1 σ f
    obtain ⟨v, -, e⟩ := C.inv _ _ _ _ c
    refine ⟨fun a => ⟨fun ⟨w, d, e⟩ => eq_of_reduce_eq_all fun m => (padic_dvd_int_iff_reduce_eq.1 (e m)).trans (h σ f w d m).symm, fun e => ⟨u, c, fun m =>
      padic_dvd_int_iff_reduce_eq.2 (e ▸ h σ f u c m)⟩⟩, isLieAut_of_padic_approx (h σ f u c) (e _ (p0 1)) fun m x => ((C.wf _ _ _ _ c).2.2.2.2 _ (p0 m) x).1, fun i => ?_,
      fun u c m => padic_dvd_int_iff_reduce_eq.2 (h σ f u c m)⟩
    induction i with
    | zero => exact eq_of_reduce_eq_all fun m => (h 1 (fun _ _ => rfl) _ ((C.one y hk.1 _ _).2 ⟨1, one_mem _,
        ((congrArg (· *ᵥ y) (cast_integral_matrix_one (R := ℝ))).trans (one_mulVec y)).symm, fun _ _ => congr_refl2⟩) m).trans ((map_one _).trans (map_one _).symm)
    | succ i e => rw [pow_succ, mul _ _ ((hasTranslationInvariantSize.fixingSubgroup k).pow_mem f i) f, e, pow_succ]
  obtain ⟨-, E, _, e⟩ := fin D C k y hk _ (p0 m)
  obtain ⟨q, v, a, b, c⟩ := instCharPResidue k' (k' ⊔ E) σ r inferInstance le_sup_left f hSpec
  have g : Invariant2 (k' ⊔ E) (σ⁻¹ * v.σ) := fun z h => σ.symm_apply_eq.2 (c z h)
  have g' : Invariant2 k (σ⁻¹ * v.σ) := fun z h => g z ((le.trans le_sup_left) h)
  obtain ⟨u, d⟩ := (zilber_pink_of_orthogonal_to_both D C k y hk).2.1 _ g'
  refine ⟨q, v, a, b, padic_dvd_iff_reduce_eq.2 ?_⟩
  rw [← mul_inv_cancel_left σ v.σ, mul _ _ (fun z h => f z (le h)) g', map_mul, h _ g' u d,
    show hControl5 _ (u _) = 1 from (LinearGroup.congr_iff_reduce_eq2.1 (e _ u (fun z h => g z (le_sup_right (a := k') h)) d)).trans (map_one (hControl5 _)), mul_one]

theorem period_matrices_of_integral_pairing : integralPolarizationAssembly := fun zilber_pink_of_orthogonal_to_both idealUnit fin hWeightedBound hMapUniformizer inr S hIgnore D selectionMatrix r₀ fr r2 y k scaleChain hk => by
  obtain ⟨c, c', ζ, c0, z, hIgnore⟩ := hIgnore D selectionMatrix r₀ r2
  obtain ⟨N, hNSpec, g⟩ := (hWeightedBound D _).1 k y hk
  obtain ⟨-, E, _, hE⟩ := fin D _ k y hk r₀ fr.1.pos
  have := hk.2.1
  have := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have lv : ∀ γ ∈ D.level2 3, hgZero2 ℂ γ ∈ expAdSubmonoid D.L := fun γ m => by
    obtain ⟨ι⟩ := PureShimura2.E.CompletionExtension.nonempty_ringEquiv_complex (p := 3)
    obtain ⟨a, b⟩ := ((canonical_heights_holds3 D 3).1 γ).1 m
    refine inr D _ ⟨.of_mul_eq_one _ (cast_integral_matrix_inv_products γ).1, cast_matrix_intertwines_ad a⟩ ((congrArg IsNeat (Matrix.ext fun _ _ => map_intCast
      ((ι.symm.toRingHom.comp (algebraMap ℚ_[3] _)).comp PadicInt.Coe.ringHom) _)).mp
      (hMapUniformizer _ 3 (ι.symm.toRingHom.comp (algebraMap _ _)) (castMatrixPadic 3 γ.1) fun i i' => (IsUnit.mul_left_dvd (PadicInt.isUnit_iff.2
        (PadicInt.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 3 2)))).2 ?_))
    simpa [one_apply] using Int.cast_dvd_cast (α := ℤ_[3]) _ _ (b i i')
  refine ⟨c, N * (c' + 3).factorial, k ⊔ E ⊔ .adjoin ℚ {ζ}, mul_pos hNSpec (Nat.factorial_pos _), inferInstance, fun q v nd o => ?_⟩
  have ok := o.mono (le_sup_left.trans le_sup_left)
  obtain ⟨γ, m⟩ := (zilber_pink_of_orthogonal_to_both D _ k y hk).2.1 _ ok.perm_apply_eq_of_fixes_torsion
  have hQGt : c' + 3 < q := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left N)
  obtain ⟨_, e, x, w, 𝔱, _, δ, h, -⟩ := hIgnore q v y γ o.1 scaleChain (hE _ _ (o.mono (le_sup_right.trans le_sup_left)).perm_apply_eq_of_fixes_torsion m) (by omega)
    ((o.mono le_sup_right).perm_apply_eq_of_fixes_torsion ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)) (g q v (fun h => nd (h.mul_right _)) ok) m
  obtain ⟨e0, -, ho, fx, ⟨_, -, -, d0, -⟩, ⟨-, -, B, -, hB, -⟩, ⟨P, p1, p2⟩, eq⟩ := h.frob
  obtain ⟨-, a1, a2, -⟩ := idealUnit D x h.tor.1.1 δ ho.1 d0 ((realSpan_le_iff (W := LinearMap.eqLocus (realMatrix δ).mulVecLin .id)).2
    (fun a b => (realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (fx a b))) h.tor.1.2.2)
  refine ⟨e, c * e, δ, e0, mul_pos c0 e0, ⟨((isUnit_iff_isUnit_det δ).2 d0.isUnit).map (Rat.castHom ℂ).mapMatrix,
    intertwine_ad_map (Rat.castHom ℂ) ho.1⟩, a1, fun b r => ⟨a2 b r, P, p1, ?_⟩, fun l fl j a lq ⟨u, m', ha⟩ => ?_⟩
  · have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ δ (p := aeval (C ((q : ℚ) ^ c) * X) P)
      ((aeval_algHom_apply ((aeval δ).restrictScalars ℤ) _ P).symm.trans ((congrArg (aeval · P) (by
        simp [Algebra.smul_def])).trans p2))) (mem_rootSet.1 r).2
    exact (congrArg (aeval · P) (by simp)).trans ((aeval_algHom_apply ((aeval b).restrictScalars ℤ) _ P).trans this)
  have cp := (Nat.coprime_primes fl.1 v.hp.1).2 lq
  have L : ∀ i, Transfer4.logT q (3 * l ^ i) := fun i => ⟨mul_pos three_pos (pow_pos fl.1.pos i), dvd_mul_right _ _,
    .mul_left ((Nat.coprime_primes Nat.prime_three v.hp.1).2 (by omega)) (cp.pow_left i)⟩
  obtain ⟨W, hW⟩ := exists_padic_limit (p := l) (fun i => (w (3 * l ^ i)).1) fun i => sameValueAt_of_dvd (dvd_mul_left _ 3)
    ((h.action_entry_compatible _ (L i)).2 _ (L _) (mul_dvd_mul_left 3 (pow_dvd_pow l i.le_succ)))
  have hInvMul := isLieAut_of_padic_approx (L := D.L) hW (v := (w (3 * l ^ 1))⁻¹.1) (by rw [Units.inv_mul]; exact congr_refl2) fun i x =>
    (((canonical_heights_holds3 D 3).1 _).1 (h.action_entry_compatible _ (L i)).1).1.1 x ▸ congr_refl2
  have hMapCast : ∀ A : SquareMatrix D.n ℤ, padicMatrixToComplex j (castMatrixPadic l A) = A.map Int.cast := fun A => Matrix.ext fun _ _ =>
    map_intCast (j.comp PadicInt.Coe.ringHom) _
  refine ⟨padicMatrixToComplex j W, ?_, ?_⟩
  · have i := lv _ (inv_mem (h.action_entry_compatible _ (L 2)).1)
    rw [← one_mul (padicMatrixToComplex j W), ← (cast_integral_matrix_inv_products (w (3 * l ^ 2))).1, mul_assoc]
    refine mul_mem (lv _ (h.action_entry_compatible _ (L 2)).1) (inr D _ ⟨(IsUnit.of_mul_eq_one _ (cast_integral_matrix_inv_products _).1).mul (hInvMul.1.map _),
      (inner_frame_apply_eq_matrix_sum i).1.mul (intertwine_ad_map _ hInvMul.2)⟩ ((congrArg IsNeat ((map_mul (padicMatrixToComplex j) _ W).trans (congrArg (· * _) (hMapCast _)))).mp
        (hMapUniformizer _ l j _ fun s t => (two_mul_prime_dvd_sq l).trans (padic_dvd_iff_reduce_eq.2 ?_ s t))))
    rw [map_mul, reduce_intCast_eq, hW, ← map_mul, Units.inv_mul, map_one, map_one]
  generalize hPowEq20 : q ^ _ = d at hB
  have k : W * castMatrixPadic l B = d • (a ^ (c * e) * W) := eq_of_reduce_eq_all fun i => by
    obtain ⟨s, A, hA⟩ := eq _ (L i)
    have t : q ^ s • ((w (3 * l ^ i)).1 * B - d • (γ (3 * l ^ i) ^ (c * e) * (w (3 * l ^ i)).1)) = l ^ i • (3 * d) • A :=
      Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (show (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _ by
        rw [map_nsmul, map_sub, map_mul _ _ B, map_nsmul, map_nsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix B = _ from hB,
          mul_smul_comm]
        simp only [← Nat.cast_smul_eq_nsmul ℚ]
        push_cast at hA ⊢
        linear_combination (norm := skip) (d : ℚ) • hA
        simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, Transfer4.queryKey]
        module)
    replace t := congrArg (hControl5 (l ^ i)) t
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)), ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)) (l ^ i),
      ZMod.natCast_self, zero_smul, ((ZMod.isUnit_iff_coprime _ _).2 (cp.symm.pow s i)).smul_eq_zero, map_sub, sub_eq_zero] at t
    rw [map_mul, map_nsmul, map_mul, map_pow, reduce_intCast_eq, hW, padic_dvd_int_iff_reduce_eq.1 (ha i), ← map_mul, t, map_nsmul, map_mul, map_pow,
      show hControl5 (l ^ i) (u _) = hControl5 _ (γ (3 * l ^ i)) from LinearGroup.congr_iff_reduce_eq2.1 (sameValueAt_trans ((fin D _ k y hk _ (pow_pos fl.1.pos i)).1 _ _ _ m' m)
        (((S.C D).wf _ _ _ _ m).2.2.2.1 _ _ (L i).1 (dvd_mul_left _ 3)))]
  replace k := congrArg (padicMatrixToComplex j) k
  rw [map_mul, map_nsmul, map_mul, map_pow, hMapCast, show B.map Int.cast = (d : ℂ) • ratMatrixToComplex δ ^ e from .trans (Matrix.ext fun s t => by
    simpa [Transfer4.queryKey] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hB s t)) (congrArg _ (map_pow (Rat.castHom ℂ).mapMatrix δ e)),
    mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (hPowEq20 ▸ pow_ne_zero _ v.hp.1.ne_zero)) k

end PureShimura2.HasPairedFlagTransfer.K
