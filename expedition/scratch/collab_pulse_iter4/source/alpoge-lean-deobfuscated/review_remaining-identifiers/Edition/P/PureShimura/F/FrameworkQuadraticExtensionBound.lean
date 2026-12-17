/- Reading edition
Transfers the quadratic field extension bound into the core statement framework, combining
the framework versions of adjoint spanning, subgroup index, and torsion hypotheses with
the auxiliary isotropic inputs.
-/

import P.SpecialPoints.K.KillingMatrixBounds
import P.PureShimura.E.EigenvalueValuationsOfConjugators

set_option autoImplicit false
noncomputable section
namespace PureShimura2.keyEstimate.X
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3 PureShimura2.L PureShimura2.hwLe.natSmulCancels
open normProduct (Place2 IsBoundedIsogeny Eqv DiagonalTorsion queryKey ratMatrixToComplex)

theorem gram_reduction {F : ℕ → ℕ} {𝒮 : Scheme2} (inducedMap : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) (hCombined3 : LinearGroup.IntegralScalingHeightBound) (main_statement_of_theta_inputs : AdjointBasisCongruenceSpan) (hkLe3 : isotropic_rank_one_pair_orthogonal_mod_sq) (finiteness_branch_of_auxiliary_results : isotropic_lines_card_le_succ) (hDecomp28 : PureShimuraBounds2.M.AdjointBasisCongruenceSpan F) (nb : PureShimuraBounds2.M.RepSubgroupConjAndIndex F)
    (tor : PureShimuraBounds2.M.ConditionalRationalTorsionBound F) : PureShimuraBounds2.M.QuadraticFieldExtensionBound (PureShimuraBounds2.hxPolar F) 𝒮 := fun D 𝔱 ρ C M T o m R hRSpec hSizeData => by
  classical
  have one := hRSpec.1
  have is := hSizeData.is
  obtain ⟨sd, -, hExistsM, -⟩ := hSizeData.sz
  obtain ⟨M0, hMCondition, hMSpec⟩ := id hExistsM
  have hOneCondition := one.2.1
  obtain ⟨E, E', t, i, hTransportSpec, hInvBound3, hEEq, dg⟩ := exists_algebraic_eigenbasis ρ
  have hDiagonalRelation := dg _ _ ρ.lieCenter.2.2
  have dq : ∀ {S : Subring ℂ} {X : SquareMatrix D.n ℂ} {l : _ → ℂ}, MultiIndex2 S E → MultiIndex2 S E' → (∀ j, X *ᵥ ρ.e j = l j • ρ.e j) → MultiIndex2 S X → ∀ j, l j ∈ S :=
    fun a a' e h j => t.apply_symm_apply j ▸ (diagonal_conj_integral_iff i a a').1 (dg _ _ e ▸ h) (t.symm j)
  have := inducedMap.selectCoordinateBlock sd.1
  have n0 : D.n ≤ R := sd.2.1.1
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le n0
  have hEWeights : ∀ x y, PureShimuraBounds2.flagWeightsSatisfy R (E x y) := fun x y => hEEq x y ▸ hRSpec.2.2.1 _ (x, ())
  have hIndexBound := inducedMap.bounded_inverse_entries hEWeights i nn
  have hRhoWeights : ∀ σ, PureShimuraBounds2.flagWeightsSatisfy (F (F (F R))) (ρ.a σ) := fun σ => by
    have := inducedMap.bounded_matrix_mul (inducedMap.bounded_matrix_mul hIndexBound (E' := ratMatrixToComplex (queryKey ρ.ω)) (fun x y => (PureShimuraBounds2.M.rat_cast_complex (hRSpec.2.2.2 x y)).up) (by omega)) (fun x y => (hEWeights x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [map_ratCast_intCast, hDiagonalRelation, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  have mv : ∀ {p} {v : Place2 p} {b z}, p.Prime → PureShimuraBounds2.flagWeightsSatisfy b z → b < p → z ∈ v.V := fun hp h o => PureShimuraBounds2.M.large_primes_mem_valuation h _ hp o _ (Place2.lt _)
  have fr : ∀ p (v : Place2 p), p.Prime → PureShimuraBounds2.hxPolar F R < p → (M < p ∧ MultiIndex2 v.V.toSubring E ∧ MultiIndex2 v.V.toSubring E') ∧ (killingMatrix2 D.L ℂ).det⁻¹ ∈ v.V ∧
      ∀ σ δ, DiagonalTorsion v 𝔱 M (ρ.e (σ, 1)) δ → δ ∈ ρ.H v.V p M σ := fun p v hp l => ⟨⟨by omega, fun x y => mv hp (hEWeights x y) (by omega),
    fun x y => mv hp (hIndexBound x y) (by omega)⟩, mv hp (PureShimuraBounds2.AlgebraicHeight.bounded_inv (inducedMap.bounded_det2 (PureShimuraBounds2.M.killing_matrix_entry_bounded inducedMap sd) (by omega))) (by omega), fun σ δ h => by
      simpa using (nb D 𝔱 ρ M R sd hRSpec hExistsM p hp (by omega) _ v.lt σ).2 v.lt 1 1 1 δ (Nat.coprime_one_left p) (admissible_one2 one_pos) (mul_one 1)
        (.one_left _) (by simpa using h)⟩
  obtain ⟨ν, nu⟩ : ∃ ν : T.G →* SquareMatrix D.n ℂ, ∀ g, ν g = ratMatrixToComplex (o.mat g) := ⟨(Rat.castHom ℂ).mapMatrix.toMonoidHom.comp o.mat, fun _ => rfl⟩
  choose d₀ hk using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have hMatInv : ∀ g, o.mat g⁻¹ = (o.mat g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have lv : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.level2 M, o.mat g = queryKey γ.1 := fun g => by simpa using is.level2 g
  have ex : ∀ s ∈ castMap2 '' (D.level2 M : Set (IntGL D.n)), ∃ g ∈ m.Γ, ν g = ratMatrixToComplex s := by
    rintro _ ⟨γ, h, rfl⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, congruence_mem_degree_one h⟩
    exact ⟨g, (lv g).2 ⟨γ, h, e⟩, (nu g).trans (congrArg ratMatrixToComplex e)⟩
  have ΓK : ∀ S, m.Γ ≤ K ν S := fun S =>
    have : ∀ g ∈ m.Γ, MultiIndex2 S (ν g) := fun g h => by obtain ⟨γ, -, e⟩ := (lv g).1 h; rw [nu, e]; exact integral_castMatrix _
    fun g h => ⟨this g h, this _ (inv_mem h)⟩
  have op : ∀ S (c : ℕ), 0 < c → m.Γ ⊓ J ν S c ∈ T.Op := fun S c c0 => (o.op _).2 ⟨M * c, mul_pos M0 c0, fun g γ h e => by
    obtain ⟨a, b⟩ := ((canonical_heights_holds3 D _).1 γ).1 h
    have q := (lv g).2 ⟨γ, Subgroup.subset_closure ⟨a, LinearGroup.sameValueAt_of_dvd (dvd_mul_right _ _) b⟩, e⟩
    choose Y z using LinearGroup.sameValueAt_of_dvd (dvd_mul_left c M) b
    refine ⟨q, ΓK S q, _, integral_castMatrix (of Y), ?_⟩
    rw [nu, e, map_ratCast_intCast, map_ratCast_intCast, ← sub_eq_iff_eq_add']
    ext x y
    simpa [one_apply] using congrArg (Int.cast : ℤ → ℂ) (z x y)⟩
  have hIntersectionNormal : ∀ S c, c ∈ S → ((m.Γ ⊓ J ν S c).subgroupOf m.Γ).Normal := fun S c h =>
    ⟨fun a b g => ⟨(g * a * g⁻¹).2, conj_mem_congruence_of_mem_K h (ΓK S g.2) b.2⟩⟩
  have hMemKOfIntegral : ∀ {p} {v : Place2 p} {g}, (killingMatrix2 D.L ℂ).det⁻¹ ∈ v.V → MultiIndex2 v.V.toSubring (ratMatrixToComplex (o.mat g)) → g ∈ K ν v.V.toSubring :=
    fun k h => ⟨nu _ ▸ h, by rw [nu, hMatInv]; exact inv4 k (hk _) h⟩
  let Z : Subgroup T.G := ⟨⟨⟨{g | Commute (o.mat g) (queryKey ρ.ω)}, fun a b => by simpa using Commute.mul_left a b⟩, by simp⟩,
    fun {g} a => show Commute _ _ from hMatInv g ▸ commute_inv_of_commute (hk g) a⟩
  let Y : Subgroup T.G := ⟨⟨⟨{g | ∀ a ∈ 𝔱, o.mat g *ᵥ a = a}, fun a b x h => by rw [map_mul, ← mulVec_mulVec, b x h, a x h]⟩, by simp⟩,
    fun {g} a x h => by conv_lhs => rw [← a x h, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]⟩
  have hEigenvectorsPow : ∀ {g} {l : _ → ℂ}, (∀ j, ratMatrixToComplex (o.mat g) *ᵥ ρ.e j = l j • ρ.e j) → ∀ N j, ratMatrixToComplex (o.mat (g ^ N)) *ᵥ ρ.e j = l j ^ N • ρ.e j :=
    fun e N j => by rw [← nu, map_pow, nu]; exact pow_mulVec_eigenvector (e j) N
  intro r hr hRBound W lw _ hWCondition
  obtain ⟨w, rfl⟩ : ∃ w : Place2 r, w.V = W := ⟨⟨W, lw⟩, rfl⟩
  have tr : ∀ h, GateVarIndex 𝔱 h → ∃ δ, DiagonalTorsion w 𝔱 M h δ :=
    tor D _ 𝔱 M R ⟨sd, one.1, sd.2.2, hRSpec.2.1⟩ M0 hMSpec r hr (by omega) _ lw lw (PureShimuraBounds2.M.split_condition_antitone hWCondition (by omega))
  obtain ⟨⟨rMatrix, b, b'⟩, hMatrixCondition, hMatrixSpec⟩ := fr r w hr hRBound
  have c0 := m.op.2 _ (op w.V.toSubring r hr.pos)
  have c1 : (m.Γ ⊓ J ν w.V.toSubring r).relIndex m.Γ ≤ r ^ (D.n * D.n) := by
    have := Fact.mk hr
    choose γ _ e using fun g : m.Γ => (lv g).1 g.2
    refine (Nat.card_le_card_of_injective (fun q (x : Fin D.n × Fin D.n) => (((γ q.out).1 x.1 x.2 : ℤ) : ZMod r)) fun q q' h =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ?_)).trans_eq (by simp)
    choose Y z using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h (x, y))
    have f : ν q'.out = ν q.out + (r : ℂ) • ratMatrixToComplex (queryKey (of Y)) := by
      rw [nu, nu, e, e, map_ratCast_intCast, map_ratCast_intCast, map_ratCast_intCast, ← sub_eq_iff_eq_add']
      ext x y
      simpa using congrArg (Int.cast : ℤ → ℂ) (z x y)
    exact ⟨(q.out⁻¹ * q'.out).2, ΓK _ (q.out⁻¹ * q'.out).2, _, (ΓK _ q.out.2).2.mul (integral_castMatrix (of Y)), show ν (q.out.1⁻¹ * q'.out.1) = _ by
      rw [map_mul, f, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]⟩
  refine PureShimuraBounds2.M.valData_mono_imp (PureShimuraBounds2.M.valData_of_large_primes (PureShimuraBounds2.M.large_primes_gt (PureShimuraBounds2.hxPolar F r))) (fun p v hp pl δ Δ hΔ hδ => ?_) le_rfl
  have := inducedMap.selectCoordinateBlock (R := r) (show 65536 ≤ r by omega)
  have := inducedMap.mul R n0 n0
  have := inducedMap.pow r (a := r) (c := D.n * D.n)
  have pr : r < p := by omega
  have pc := c1.trans_lt (show _ < p by omega)
  obtain ⟨⟨pM, a, a'⟩, k, hPMatrixSpec⟩ := fr p v hp (by omega)
  have u := fun σ τ => mv (v := v) hp (PureShimuraBounds2.AlgebraicHeight.bounded_inv (inducedMap.bounded_sub3 (hRhoWeights σ) (hRhoWeights τ))) (by omega)
  have sp : ∀ j (A B : SquareMatrix D.n ℂ), (∀ s ∈ castMap2 '' (D.level2 M : Set (IntGL D.n)), MultiIndex2 v.V.toSubring (A * ratMatrixToComplex s * B)) →
      MultiIndex2 v.V.toSubring (A * ratMatrixToComplex (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := hDecomp28 D M R sd hExistsM hOneCondition j
    rw [q, show ratMatrixToComplex (∑ γ ∈ S, c γ • castMap2 γ) = ∑ γ ∈ S, (c γ : ℂ) • ratMatrixToComplex (castMap2 γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv hp (PureShimuraBounds2.M.rat_cast_complex (m γ w).2) (by omega)) x y
  have co := (Nat.coprime_primes hr hp).2 pr.ne
  have hPCoprimeM := (Nat.coprime_of_lt_prime M0.ne' pM hp).symm
  have hRPowMem := fun j => pow_mem (natCast_mem w.V.toSubring r) j
  have hIntersectionIndex : ∀ j, logT m (m.Γ ⊓ J ν w.V.toSubring (r ^ j)) ∧ ¬ p ∣ (m.Γ ⊓ J ν w.V.toSubring (r ^ j)).relIndex m.Γ := fun j => by
    have q := op w.V.toSubring _ (pow_pos hr.pos j)
    rw [Nat.cast_pow] at q
    have := hIntersectionNormal _ _ (natCast_mem w.V.toSubring r)
    exact ⟨⟨q, inf_le_left, hIntersectionNormal _ _ (hRPowMem j)⟩, fun d => (hp.dvd_mul.1 (stepIndex hp (hIntersectionNormal _ _ (hRPowMem j)) (m.op.2 _ q) (fun γ h => ⟨pow_mem h _, by
      rw [pow_mul]; exact pow_prime_pow_mem_congruence (((m.Γ ⊓ J ν w.V.toSubring r).subgroupOf m.Γ).pow_index_mem ⟨γ, h⟩).2 j⟩) d)).elim
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero c0) pc) fun d => Nat.not_dvd_of_pos_of_lt hr.pos pr (hp.dvd_of_dvd_pow d)⟩
  have hGammaLeInf : m.Γ ≤ Δ ⊓ Z := fun g h => by
    obtain ⟨γ, h, e⟩ := (lv g).1 h
    exact ⟨(hΔ g).2 (e ▸ ⟨⟨0, congruence_mem_degree_one h⟩, castMatrix_one3 ▸ eqv_of_same_value (((canonical_heights_holds3 D M).1 γ).1 h).2⟩), show Commute _ _ from
      e ▸ (intMatrixToRat_mul ..).symm.trans ((congrArg queryKey (commute_of_mem_principalCongruence hCombined3 hMCondition h ρ.lieCenter.2.1)).trans (intMatrixToRat_mul ..))⟩
  have hClearDenominators : ∀ η ∈ Δ ⊓ Z, ∃ j, MultiIndex2 w.V.toSubring ((r : ℂ) ^ j • ν η) ∧ MultiIndex2 w.V.toSubring ((r : ℂ) ^ j • ν η⁻¹) := fun η h =>
    ((hΔ η).1 h.1).1.imp fun j h => by rw [nu, nu, hMatInv, ← Nat.cast_pow]; exact ⟨denominator_smul_integral h, denominator_smul_integral (admissible_inv h)⟩
  have hDeltaComponents := fun i => hPMatrixSpec _ _ (hδ i).1
  have hLocalBound := fun i => entries_mem_lift_of_coprime (v := w) hr co.symm (hDeltaComponents i).1
  have hSplitConsequence := fun i => hMemKOfIntegral hMatrixCondition ((hLocalBound i).le lift_ring_le_valuation_subring)
  choose x hx x1 scaled_C_zero_add_beta_le_C_zero_aux using fun i => exists_diagonal_eigenvalues ρ (hDeltaComponents i).1 (hδ i).1.2.1
  have lm : ∀ σ, ∀ η ∈ Δ ⊓ Z, ∀ β, IsAdjointIntertwiner ρ v σ (o.mat β) → IsAdjointIntertwiner ρ v σ (o.mat (η * β)) := fun σ η h β ⟨⟨d, c, e⟩, f, n⟩ => by
    obtain ⟨j, q⟩ := ((hΔ η).1 h.1).1
    have z := hMemKOfIntegral k ((entries_mem_lift_of_coprime hp (co.pow_left j) q).le lift_ring_le_valuation_subring)
    refine ⟨⟨_, (co.pow_left j).mul_left c, by rw [map_mul, mul_assoc]; exact isogeny_trans q e⟩, ?_,
      fun y => n (nu _ ▸ ((mul_mem_cancel_left z).1 (hMemKOfIntegral k y)).1)⟩
    rw [map_mul, rat_cast_int_matrix_mulVec, ← mul_assoc, shifted_omega_commutes h.2, mul_assoc, ← nu η]; exact z.1.mul f
  have hOfMemH : ∀ {σ β}, β ∈ ρ.H v.V p M σ → IsAdjointIntertwiner ρ v σ β := fun h => ⟨⟨1, p.coprime_one_left, (one_mul p).symm ▸ h.1⟩, (mem_H_iff.1 h).2.2.2⟩
  have key : ∀ i β, o.mat β ∈ ρ.H v.V p M (ρ.J (Fin.cast o.can.2 i)) → ∀ η ∈ Δ ⊓ Z, ∀ j, ∃ γ ∈ m.Γ ⊓ J ν w.V.toSubring (r ^ j),
      β * (γ * η) * β⁻¹ ∈ Δ ⊓ Z := fun s β h η g j => by
    obtain ⟨S, hSCondition, s1, s2, hSRelation⟩ := exists_finset_card_le_succ_adjointIntertwiner ρ k hkLe3 finiteness_branch_of_auxiliary_results i hDiagonalRelation a a' u hp (hr.two_le.trans_lt pr).ne' (ρ.J (s.cast o.can.2))
    choose! y hy using fun s (h : ∃ β : T.G, hSCondition (o.mat β) s) => h
    have q := hOfMemH (hMatInv β ▸ inv_mem_bad_set k h)
    obtain ⟨γ, c, z⟩ := exists_supported_translate_relation (P := K ν v.V.toSubring) (𝓗 := {β | IsAdjointIntertwiner ρ v _ (o.mat β)}) hp (fun β h => ⟨fun γ g => lm _ _ (hGammaLeInf g) β h,
      by_contra fun n => h.2.2 (integral_of_conj_ad_integral k (hk β) fun j => sp j _ _ fun s c => by
        obtain ⟨g, c, e⟩ := ex s c
        rw [← e, ← hMatInv, ← nu, ← nu, ← map_mul, ← map_mul]
        exact (not_not.1 fun z => n ⟨g, c, z⟩).1)⟩) (Finset.card_image_le.trans s1) (fun β h =>
      let ⟨s, c, e⟩ := s2 _ h; ⟨_, Finset.mem_image_of_mem y c, hMemKOfIntegral k (by rw [map_mul, hMatInv]; exact hSRelation _ _ s (hy s ⟨β, e⟩) e)⟩)
      (fun N n e => (hδ s).2 N ((T.up _ (op v.V.toSubring _ (mul_pos hp.pos hp.pos))).1 N fun γ g => (e γ g.1).2 fun β ⟨⟨d, c, f⟩, _⟩ => by
        simpa using (conj_mem_congruence_of_scaled (η := β⁻¹) (g := γ) (one_mem _) (by rw [nu, hMatInv]; exact prime_smul_integral_of_height hp c (admissible_inv f))
          (by rw [inv_inv, nu]; exact prime_smul_integral_of_height hp c f) (by simpa using g.2)).1) n fun γ g g' => by
        have z := (e γ g').1 g _ (hOfMemH (hDeltaComponents s))
        obtain ⟨γ', c, f⟩ := (lv γ).1 g'
        have q := congruence_mul_mem_bad_set hCombined3 hMCondition c (hDeltaComponents s)
        rw [← f, ← map_mul] at q
        obtain ⟨γ', c, f⟩ := exists_mem_principalCongruence_eq_mul hp hPCoprimeM (j := 1) (j' := 1) ((pow_one p).symm ▸ (hDeltaComponents s).1) ((pow_one p).symm ▸ q.1)
          (eqv_trans (hDeltaComponents s).2.1 (eqv_symm q.2.1)) (by rw [← hMatInv, ← map_mul, ← nu, ← mul_assoc]; exact z.1)
          (by rw [← hMatInv, ← map_mul, ← nu]; simpa [mul_assoc] using z.2)
        exact (lv _).2 ⟨γ', c, by rw [mul_assoc, map_mul, f, hMatInv, ← mul_assoc, admissible_inv_mul (hk _), one_mul]⟩)
      (hIntersectionIndex j).1.2.2 (hIntersectionIndex j).2 _ q _ (lm _ _ g _ q)
    have g' := mul_mem (hGammaLeInf c.1) g
    refine ⟨γ, c, (hΔ _).2 ?_, Z.mul_mem (Z.mul_mem h.2.2.1 g'.2) (Z.inv_mem h.2.2.1)⟩
    rw [map_mul, map_mul, hMatInv]
    refine cut2 (v := v) hp hPCoprimeM hr h.1 ((hΔ _).1 g'.1) ?_
    rw [← hMatInv, ← map_mul, ← map_mul, ← nu]
    simpa only [inv_inv, mul_assoc] using z.1
  refine ⟨Δ ⊓ Z, inf_le_left, K ν w.V.toSubring, fun j => J ν w.V.toSubring (r ^ j), ⟨le_antisymm (fun g h => ?_) (le_inf hGammaLeInf (ΓK _)), hSplitConsequence,
    ⟨antitone_nat_of_succ_le fun j => pow_succ (r : ℂ) j ▸ congruence_antitone_mul (natCast_mem _ r), fun j => ⟨fun _ h => h.1, fun _ k _ => conj_mem_congruence_of_mem_K (hRPowMem j) k⟩⟩,
    fun s η h => ⟨key s _ (hDeltaComponents s) η h, (key s _ (hMatInv _ ▸ inv_mem_bad_set k (hDeltaComponents s)) η h 0).imp fun γ c => ⟨c.1.1, by simpa using c.2⟩⟩,
    fun η h j => let ⟨c, e, e'⟩ := hClearDenominators η h; ⟨c + c + j, fun g q => conj_mem_congruence_of_scaled (hRPowMem j) e e' (by rwa [← pow_add, ← pow_add])⟩, fun j => ?_,
    fun η h η' h' N hPos13 => ?_, fun s N hPos13 => by_contra fun n => ?_⟩, hIntersectionIndex⟩
  · obtain ⟨⟨j, q⟩, e⟩ := (hΔ g).1 h.1.1
    obtain ⟨γ, c, f⟩ := exists_mem_principalCongruence_eq_mul hr (Nat.coprime_of_lt_prime M0.ne' rMatrix hr).symm (j := 0) (admissible_one2 one_pos) q (eqv_symm e)
      (by rw [inv_one, one_mul, ← nu]; exact h.2.1) (by rw [mul_one, ← hMatInv, ← nu]; exact h.2.2)
    exact (lv g).2 ⟨γ, c, f.trans (one_mul _)⟩
  · choose N hPos13 e using fun s => exists_pow_mem2 hr (hSplitConsequence s) (nu _ ▸ hLocalBound s)
    refine ⟨(∏ s, N s) * r ^ j, mul_pos (Finset.prod_pos fun s _ => hPos13 s) (pow_pos hr.pos j), fun s => ?_⟩
    obtain ⟨c, f⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ s)
    rw [f, pow_mul, pow_mul]
    exact pow_prime_pow_mem_congruence (pow_mem (e s) c) j
  · obtain ⟨c, c1, c2⟩ := hClearDenominators η h
    obtain ⟨c', finiteness_branch_of_auxiliary_results, -⟩ := hClearDenominators η' h'
    have hEigenvaluePowMem := fun s j => pow_mem (dq hTransportSpec hInvBound3 (hx s) (rat_matrix_entries_algebraic _) j) N
    choose κ hκ using fun z : _ × _ × _ => prod_mul_pow_eq_prod_updates hr w (AlgNumbers.inv_mem (AlgNumbers.sub_mem (hEigenvaluePowMem z.1 z.2.1) (hEigenvaluePowMem z.1 z.2.2)))
    refine ⟨∑ z, κ z + (c' + c), fun γ g s e q j l z => ?_⟩
    have off : ∀ y y', y ≠ y' → (E' * ν s * E) y y' ∈ w.V := fun y y' n => by
      have gen : ∀ {A : SquareMatrix D.n ℂ} {l : _ → ℂ}, (∀ j, A *ᵥ ρ.e j = l j • ρ.e j) → l (t y) ≠ l (t y') →
          (E' * ν s * E) y y' = (l (t y) - l (t y'))⁻¹ * (E' * (A * ν s - ν s * A) * E) y y' := fun f n => by
        rw [dg _ _ f, mul_sub, sub_mul, Matrix.sub_apply, valClosure i, realPeriodCoords i, mul_comm _ (_ ∘ t <| y'), ← sub_mul]
        exact (inv_mul_cancel_left₀ (sub_ne_zero.2 n) _).symm
      by_cases f : (t y).1 = (t y').1
      · obtain ⟨j, f⟩ : ∃ j, x j (t y) ^ N ≠ x j (t y') ^ N := by_contra fun z => false_of_trivial_eigenvalues ρ hOneCondition _ _ (fun j => hEigenvectorsPow (hx j) (N * 2))
          (fun j => ⟨j.cast o.can.2.symm, fun c => eigenvalue_pow_ne_one ρ (hδ _).1 (hx _) (by omega)⟩) (t y).1 fun j c => (pow_mul _ _ _).trans
            (degree_blockSum_ge (f := fun c => x j ((t y).1, c) ^ N) (by simp [x1]) (by simp [← mul_pow, scaled_C_zero_add_beta_le_C_zero_aux]) (fun q => n (t.injective (Prod.ext f q)))
              ((not_not.1 (not_exists.1 z j)).trans (by rw [f])) c)
        obtain ⟨-, X, hXCondition, hXRelation⟩ := q j
        obtain ⟨c₀, hSumEqAdd⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := κ) (fun _ _ => zero_le) (Finset.mem_univ (j, t y, t y')))
        have := mul_mem (hκ (j, t y, t y')) ((b'.mul ((hXCondition.mul (((finiteness_branch_of_auxiliary_results.mul (ΓK _ g).1).mul c1).mul (pow_mem (hSplitConsequence j) N).1)).smul (hRPowMem c₀))).mul b y y')
        rw [gen (hEigenvectorsPow (hx j) N) f, ← nu, ← map_mul, show δ j ^ N * s = δ j ^ N * s * (δ j ^ N)⁻¹ * s⁻¹ * (s * δ j ^ N) by group, map_mul, hXRelation,
          add_mul, one_mul, map_mul, add_sub_cancel_left, e, map_mul, map_mul, hSumEqAdd]
        simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul] at this ⊢
        convert this using 1; ring
      · rw [gen ρ.lieCenter.2.2 (ρ.lieCenter.1.ne f), ← map_ratCast_intCast, nu, ← rat_cast_int_matrix_mulVec, ← rat_cast_int_matrix_mulVec,
          (show Commute (o.mat s) _ from (e ▸ mul_mem (mul_mem h' (hGammaLeInf g)) h : s ∈ Δ ⊓ Z).2).eq]
        simp
    obtain ⟨y, hy, -⟩ := exists_diagonal_eigenvalues ρ (hk _) (Y.inv_mem (Y.pow_mem (x := δ j) (hδ j).1.2.1 l))
    refine (mul_mem_cancel_left (inv_mem (pow_mem (hSplitConsequence j) l))).1 (hMemKOfIntegral hMatrixCondition (integral_of_bounded_powers_offdiag i hr b b' (c := c + c) (fun y y' n => ?_) fun l' => ?_))
    · rw [map_mul, rat_cast_int_matrix_mulVec, dg _ _ hy, valClosure i, ← nu]
      exact mul_mem (dq b b' hy (nu _ ▸ (pow_mem (hSplitConsequence j) l).2) _) (off y y' n)
    · have := (c2.mul (pow_mem z l').1).mul c1
      rwa [smul_mul_assoc, smul_mul_smul_comm, ← pow_add, ← map_mul, ← map_mul, conj_pow, mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel_left, map_pow, nu] at this
  set σ := ρ.J (s.cast o.can.2)
  obtain ⟨_, h⟩ := tr _ (gateVarIndex_middle ρ σ)
  obtain ⟨τ, rfl⟩ := (o.inj.2 _).2 ⟨_, (hMatrixSpec _ _ h).1⟩
  have hTauMemInf : τ ∈ Δ ⊓ Z := ⟨(hΔ _).2 ⟨h.1, h.2.2.1⟩, (hMatrixSpec _ _ h).2.2.1⟩
  obtain ⟨y, hy, -⟩ := exists_diagonal_eigenvalues ρ (hk τ) h.2.1
  have n := fun η h => (not_not.1 fun z => n ⟨η, h, z⟩).1
  have := exists_galois_conjugate (main_statement_of_theta_inputs D M M0 hMCondition hOneCondition) (A := ν (δ s ^ N)) (h := ρ.e (σ, 1)) (fun z c => by
    obtain ⟨g, c, e⟩ := ex z c
    have q := commute_diagonal_of_conj i hr b b' (g := ν (g⁻¹ * δ s ^ N * g)) ((hInvBound3.mul (nu _ ▸ rat_matrix_entries_algebraic _)).mul hTransportSpec) (fun j => eigenvalue_valuation_eq ρ h hy (t j)) fun l =>
      ⟨_, _, n _ (mul_mem (pow_mem hTauMemInf l) (hGammaLeInf (inv_mem c))), n _ (mul_mem (inv_mem (pow_mem hTauMemInf l)) (hGammaLeInf (inv_mem c))), fun A f => by
        rw [f.trans ((nu _).trans (dg _ _ (hEigenvectorsPow hy l))).symm]
        simp only [← map_mul]
        exact ⟨congrArg ν (by group), congrArg ν (by group)⟩⟩
    have q' := (homogeneous_rep_of_height (hk (g⁻¹ * δ s ^ N * g))).ad_mulVec_eq_conj (ratMatrix_mul_inv_of_isogeny (hk _)) (ρ.e (σ, 1))
    rw [dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp), ← nu] at q'
    have q' := ad_injective D.mem (q'.trans ((congrArg (· * ratMatrixToComplex (o.mat (g⁻¹ * δ s ^ N * g))⁻¹) q.eq).symm.trans (by
      rw [mul_assoc, nu, ratMatrix_mul_inv_of_isogeny (hk _), mul_one]
      exact (dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp)).symm)))
    rw [← e]
    conv_rhs => rw [← q']
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, mul_assoc g⁻¹, mul_inv_cancel_left]) (ρ.e (σ, 0))
  rw [ad_mul_vec_antisymm, ρ.wt, mulVec_neg, neg_inj, mulVec_smul, nu, hEigenvectorsPow (hx s)] at this
  exact eigenvalue_pow_ne_one ρ (hδ s).1 (hx s) hPos13 zero_ne_one (smul_left_injective ℂ (ρ.e.ne_zero (σ, 0)) (by simpa using this))

end PureShimura2.keyEstimate.X
