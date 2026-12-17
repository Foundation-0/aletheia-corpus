/- Reading edition
Transfers entrywise integer congruences to rational matrix congruence, conjugates
congruences by denominators, and derives congruences and height properties from
intertwining relations between Galois-action matrices.
-/

import P.PureShimura.P.PadicLiftRingsAndCongruence
import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing
import P.PureShimura.E.EtaleInvariantRingReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe.natSmulCancels
open Matrix PureShimura2.MatrixGroup PureShimura2.Lattice3 PureShimura2.L
open normProduct (Place2 IsBoundedIsogeny Eqv IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt DiagonalTorsion)
open LinearGroup (IsCoherentSeq smooth_hypersurfaces_result ratMatrixToAlgebra limMatrix_mul preservesLie_complexify limMatrix_eq_of_congr limMatrix_const_one exists_int_of_limMatrix_eq_rat congr_iff_limMatrix_eq ratCongr_iff_limMatrix_intertwines ratEmbed_mul ratEmbed_one injective_restrict)

section
variable {n p M N d d' : ℕ} {α β X Y : SquareMatrix n ℚ} {A B : SquareMatrix n ℤ} {u u' w : ℕ → SquareMatrix n ℤ}
theorem eqv_of_same_value (h : sameValueAt N A B) : Eqv p N (queryKey A) (queryKey B) := by
  choose Z e using h
  refine ⟨0, of Z, Matrix.ext fun i j => ?_⟩
  simpa using congrArg (Int.cast : ℤ → ℚ) (e i j)
theorem eqv_conj_of_denominators (h : Eqv p (N * d * d') X Y) (b : queryKey B = (d : ℚ) • β) (a : queryKey A = (d' : ℚ) • α) : Eqv p N (β * X * α) (β * Y * α) :=
  let ⟨k, Z, e⟩ := h
  ⟨k, B * Z * A, by
    rw [← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, e, intMatrixToRat_mul, intMatrixToRat_mul, a, b]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_assoc, mul_comm (d' : ℚ)]⟩
theorem exists_p_power_integral_of_eqv (h : Eqv p N X (queryKey A)) : ∃ k B, queryKey B = ((p ^ k : ℕ) : ℚ) • X :=
  let ⟨k, Z, e⟩ := h
  ⟨k, (p : ℤ) ^ k • A + (N : ℤ) • Z, by
    rw [show queryKey (_ + _) = queryKey _ + queryKey _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, castMatrix_zsmul, castMatrix_zsmul]
    push_cast
    linear_combination (norm := module) -e⟩
theorem exists_int_matrix_of_conj (c : IsCoherentSeq u') (c' : IsCoherentSeq w) (i : smooth_hypersurfaces_result u * smooth_hypersurfaces_result u' = 1) (e : smooth_hypersurfaces_result w * ratMatrixToAlgebra α = ratMatrixToAlgebra β * smooth_hypersurfaces_result u) (a : queryKey A = (d : ℚ) • α) :
    ∃ B, queryKey B = (d : ℚ) • β := (exists_int_of_limMatrix_eq_rat ((c'.mul (.const A)).mul c) (by
  rw [limMatrix_mul, limMatrix_mul, preservesLie_complexify, show LinearGroup.queryKey A = _ from a, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc, mul_assoc, i, mul_one])).imp
    fun _ => Eq.symm
theorem congruent_of_intertwining (c : IsCoherentSeq u) (c' : IsCoherentSeq w) (e : smooth_hypersurfaces_result w * ratMatrixToAlgebra α = ratMatrixToAlgebra β * smooth_hypersurfaces_result u) (a : queryKey A = (d : ℚ) • α) (b : queryKey B = (d : ℚ) • β) (o : 0 < N) :
    sameValueAt N (w N * A) (B * u N) := (congr_iff_limMatrix_eq (c'.mul (.const A)) ((IsCoherentSeq.const B).mul c)).2 (by
  rw [limMatrix_mul, limMatrix_mul, preservesLie_complexify, preservesLie_complexify, show LinearGroup.queryKey A = _ from a, show LinearGroup.queryKey B = _ from b, map_smul, map_smul, mul_smul_comm, e, smul_mul_assoc]) N o
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p M N d : ℕ} {α β δ : SquareMatrix D.n ℚ} {u w : ℕ → SquareMatrix D.n ℤ} {σ : ℂ ≃+* ℂ} {y y' z : Vec2 D.n ℝ} {v : Place2 p}
theorem action_entry_compatible (m : C.GaloisCompatibleData σ y y' u) : IsCoherentSeq u := (C.wf _ _ _ _ m).2.2.2.1
theorem exists_inverse_positivePowerValues (m : C.GaloisCompatibleData σ y y' u) : ∃ u', C.GaloisCompatibleData σ.symm y' y u' ∧ smooth_hypersurfaces_result u * smooth_hypersurfaces_result u' = 1 :=
  let ⟨u', a, b⟩ := C.inv _ _ _ _ m
  ⟨u', a, mul_eq_one_comm.1 ((limMatrix_mul u' u).symm.trans ((limMatrix_eq_of_congr b).trans limMatrix_const_one))⟩
theorem main_theorem8 (fn : GaloisTransportOfHomomorphisms) (h : IsBoundedIsogeny D D d α) (m : C.GaloisCompatibleData σ y y' u) (m' : C.GaloisCompatibleData σ (translateWitt α y) z w) :
    ∃ β, IsBoundedIsogeny D D d β ∧ smooth_hypersurfaces_result w * ratMatrixToAlgebra α = ratMatrixToAlgebra β * smooth_hypersurfaces_result u ∧ z = translateWitt β y' := by
  obtain ⟨β, b, l, e⟩ := fn D D C C σ α y y' z u w h.2.1 m m'
  obtain ⟨β', b', l', -⟩ := fn D D C C σ α⁻¹ _ z y' w u (admissible_inv h).2.1 m' (show C.GaloisCompatibleData σ (translateWitt α⁻¹ (translateWitt α y)) y' u by
    rwa [← rational_action_mul, admissible_inv_mul h, rational_action_one])
  rw [ratCongr_iff_limMatrix_intertwines (action_entry_compatible m) (action_entry_compatible m')] at l
  rw [ratCongr_iff_limMatrix_intertwines (action_entry_compatible m') (action_entry_compatible m)] at l'
  obtain ⟨u', a, i⟩ := exists_inverse_positivePowerValues m
  obtain ⟨w', a', i'⟩ := exists_inverse_positivePowerValues m'
  have r : β * β' = 1 := injective_restrict (by
    rw [ratEmbed_mul, ratEmbed_one, ← mul_one (ratMatrixToAlgebra β'), ← i', ← mul_assoc (ratMatrixToAlgebra β'), ← l', ← mul_assoc, ← mul_assoc, ← l, mul_assoc (smooth_hypersurfaces_result w), ← ratEmbed_mul,
      admissible_mul_inv h, ratEmbed_one, mul_one])
  obtain rfl := inv_eq_right_inv r
  obtain ⟨o, -, -, -, ⟨_, s⟩, _, t⟩ := absoluteHeight_iff.1 h
  exact ⟨β, absoluteHeight_iff.2 ⟨o, r, b, b', exists_int_matrix_of_conj (action_entry_compatible a) (action_entry_compatible m') i l s, exists_int_matrix_of_conj (action_entry_compatible a') (action_entry_compatible m) i' l' t⟩, l, e⟩
theorem eqv_of_intertwining (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d β) (c : IsCoherentSeq u) (c' : IsCoherentSeq w) (e : smooth_hypersurfaces_result w * ratMatrixToAlgebra α = ratMatrixToAlgebra β * smooth_hypersurfaces_result u) (o : 0 < N) :
    Eqv p N (β * queryKey (u (N * d * d)) * α⁻¹) (queryKey (w N)) := by
  obtain ⟨d0, -, -, -, ⟨A, a⟩, A', a'⟩ := absoluteHeight_iff.1 h
  obtain ⟨B, b⟩ := (absoluteHeight_iff.1 h').2.2.2.2.1
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have q := mul_pos (mul_pos o d0) d0
  have := eqv_conj_of_denominators (eqv_of_same_value (p := p) (congruent_of_intertwining c c' e a b q)) (β := (d : ℚ)⁻¹ • 1) (castMatrix_one3.trans (smul_inv_smul₀ n _).symm) a'
  rw [intMatrixToRat_mul, intMatrixToRat_mul, a, b] at this
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, inv_smul_smul₀ n, smul_inv_smul₀ n, mul_assoc _ α, admissible_mul_inv h, mul_one] at this
  exact eqv_symm (eqv_trans (eqv_of_same_value (c' _ _ q ⟨_, mul_assoc ..⟩)) this)
theorem exists_prime_pow_height (hp : p.Prime) (h : IsBoundedIsogeny D D d α) {k : ℕ} {A} (a : queryKey A = ((p ^ k : ℕ) : ℚ) • α) : ∃ j, IsBoundedIsogeny D D (p ^ j) α := by
  obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 h
  have e := congrArg det (L.harm.killingMatrix2 h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem)] at e
  obtain ⟨s, t⟩ : ∃ s : ℤ, s = α.det := (mul_self_eq_one_iff.1 e).elim (⟨1, by simp [·]⟩) (⟨-1, by simp [·]⟩)
  refine ⟨k + k * (D.n - 1), absoluteHeight_iff.2 ⟨pow_pos hp.pos _, h1, h2, h3, ⟨(p : ℤ) ^ (k * (D.n - 1)) • A, ?_⟩, ((p : ℤ) ^ k * s) • A.adjugate, ?_⟩⟩
  · rw [castMatrix_zsmul, a, smul_smul]; congr 1; push_cast; ring
  · rw [castMatrix_zsmul, show queryKey A.adjugate = (queryKey A).adjugate from (Int.castRingHom ℚ).map_adjugate A, a, adjugate_smul,
      inv_eq_left_inv (B := α.det • α.adjugate) (by rw [smul_mul_assoc, adjugate_mul, smul_smul, e, one_smul]), smul_smul, smul_smul, ← t]
    congr 1; push_cast; rw [Fintype.card_fin]; ring
theorem denominator_smul_integral {S : Subring ℂ} (h : IsBoundedIsogeny D D d α) : MultiIndex2 S ((d : ℂ) • ratMatrixToComplex α) := fun i j => by
  obtain ⟨A, e⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
  have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this ⊢
  exact this ▸ intCast_mem S _
theorem height_of_eqv_product (hp : p.Prime) (v : Place2 p) (c : d.Coprime p) (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d β) (k : IsBoundedIsogeny D D p δ) {A}
    (e : Eqv p M (α * δ * β) (queryKey A)) : IsBoundedIsogeny D D p (α * δ * β) := by
  obtain ⟨_, _, a⟩ := exists_p_power_integral_of_eqv e
  obtain ⟨j, b⟩ := exists_prime_pow_height hp (isogeny_trans (isogeny_trans h k) h') a
  have r : ∀ {α β δ}, IsBoundedIsogeny D D d α → IsBoundedIsogeny D D d β → IsBoundedIsogeny D D p δ → MultiIndex2 v.V.toSubring ((p : ℂ) • ratMatrixToComplex (α * δ * β)) := fun h h' k => by
    rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← smul_mul_assoc, ← mul_smul_comm]
    exact (((entries_mem_lift_of_coprime hp c h).mul (denominator_smul_integral k)).mul (entries_mem_lift_of_coprime hp c h')).le lift_ring_le_valuation_subring
  obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 b
  exact absoluteHeight_iff.2 ⟨hp.pos, h1, h2, h3, exists_int_matrix_eq_prime_smul hp b (r h h' k), exists_int_matrix_eq_prime_smul hp (admissible_inv b) (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← mul_assoc]; exact r (admissible_inv h') (admissible_inv h) (admissible_inv k))⟩
open IntermediateField in
theorem perm_apply_eq_of_fixes_torsion (fieldInput2 : UnramifiedAndSplitPrimeBound) (K : TriBits) (f : FiniteDimensional ℚ K) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) :
    FunctionalTranscendence fun p v => ∀ σ, BoundedGraphInput v.V p σ → σ ζ = ζ ∧ ∀ a ∈ K, σ a = a :=
  have := adjoin.finiteDimensional a.isIntegral
  splitData_mono_imp (splitData_and (splitData_hypothesis (ℚ⟮ζ⟯ ⊔ K) inferInstance) (valData_to_split_alias (fieldInput2.1 _ inferInstance))) fun _ _ _ h σ s =>
    ⟨h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_left (b := K) (mem_adjoin_simple_self ℚ ζ)), fun _ m => h.2 σ (.inr ⟨h.1, s⟩) _ (le_sup_right (b := K) m)⟩
variable {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel}
theorem exists_ev_ne_zero (m : T.termModel) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 := by
  obtain ⟨I, h, -⟩ := m.theta_tangent_eq_zero_of_proportional x
  exact ⟨_, left_ne_zero_of_mul (map_mul (T.ev x) _ _ ▸ h)⟩
theorem hVertical (is : Is o 1 C M m) {x x'} (h : Siegel2.F.GaloisRelated D.X (C.θ M) σ (o.pr x) (o.pr x')) :
    ∃ t, ∀ i, t * T.ev x' (m.z i) = σ (T.ev x (m.z i)) := by
  obtain ⟨a, e, k, -⟩ := is.hVertical
  obtain ⟨s, b⟩ := k x
  obtain ⟨s', b'⟩ := k x'
  obtain ⟨t, t0, r⟩ := h.2.2
  obtain ⟨i, n⟩ := exists_ev_ne_zero m x'
  have := left_ne_zero_of_mul (b' i ▸ n)
  refine ⟨σ s / (s' * t ^ (a + 1)), fun i => ?_⟩
  rw [b, b', rational_action_one, rational_action_one, r, map_mul, map_prod]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp
theorem mat_inv (o : TorsionExponents T D) (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem relfinrank_bounds_of_orbit_card : ChartAnalyticityImplication := fun _ fn cn ex fieldInput2 hExtra progression D C M T o m M0 hM0Aux is c 𝔱 b r => by
  obtain ⟨K, f, k⟩ := hExtra D C c M (progression D c 𝔱 b).1 M0 hM0Aux
  refine splitData_mono_imp (splitData_and (splitData_and (perm_apply_eq_of_fixes_torsion fieldInput2 K f (C.base M M0 hM0Aux).2) (splitData_gt M)) (splitData_and r.1.2 (cn D c 𝔱 M b M0 hM0Aux)))
    fun p v hp ⟨⟨fx, hHundredLeLam⟩, rc, hh⟩ δ η x d ty e hAevalMem co h pt => ?_
  obtain ⟨σ, s⟩ := ex p v.V hp v.lt
  obtain ⟨u, mu⟩ := (k σ (fx σ s).2).2.1
  obtain ⟨a, a'⟩ := C.ex M σ M0 hM0Aux (fx σ s).1
  obtain ⟨z, w, hWProp, g⟩ := a _ (h.2.1.2 c b.1.1)
  obtain ⟨β, h', l, rfl⟩ := main_theorem8 fn h mu hWProp
  obtain ⟨η', rfl⟩ := (o.inj.2 β).2 ⟨d, h'⟩
  have q := ((rc (M * d * d) 0 (((Nat.coprime_of_lt_prime M0.ne' hHundredLeLam hp).symm.mul_left co).mul_left co)).2 _ ty σ u s mu).1
  rw [pow_zero, mul_one] at q
  have q := eqv_trans (eqv_trans (eqv_conj_of_denominators q (absoluteHeight_iff.1 h').2.2.2.2.1.choose_spec (absoluteHeight_iff.1 h).2.2.2.2.2.choose_spec)
    (eqv_of_intertwining h h' (action_entry_compatible mu) (action_entry_compatible hWProp) l M0)) (eqv_of_same_value g)
  obtain ⟨t, ht⟩ := hVertical (σ := σ) is (x := η • x) (x' := η' • x) (by rw [o.eqv, o.eqv, e]; exact a' _ _ _ hWProp g)
  refine ⟨η', h', ?_, pt, t, fun i => ht i ▸ s _ (pt.1 i) ?_⟩
  · rw [map_mul, map_mul, mat_inv]
    exact ⟨height_of_eqv_product hp v co h' (admissible_inv h) (hh _ ty).1.1 q, castMatrix_one3 ▸ q, d, _, _, co, h, h', by rw [mul_assoc, admissible_inv_mul h, mul_one]⟩
  · have := m.isAlgebraic_ev hAevalMem (T.ρ η⁻¹ (m.z i))
    rwa [← T.ev_smul_action η, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at this

end PureShimura2.hwLe.natSmulCancels
