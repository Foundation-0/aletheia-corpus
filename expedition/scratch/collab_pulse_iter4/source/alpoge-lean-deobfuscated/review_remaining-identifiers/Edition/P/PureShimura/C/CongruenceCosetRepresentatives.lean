/- Reading edition
Develops integer-matrix congruence relations modulo three and q, bounds coset
cardinalities modulo three times q cubed, and proves bounded coset representatives and
congruence orbit descent.
-/

import P.PureShimura.D.DifferentialRingAndWronskianSpecs
import P.PureShimura.R.RationalMatrixActionsAndCongruence
import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing
import P.PureShimura.G.GaloisTransportOfWeakSpecialSets

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.E
open Matrix PureShimura2.Datum2 PureShimura2.H PureShimura2.LinearGroup PureShimura2.Z.logT
open PureShimura2.L (cast_integral_matrix_mul cast_integral_matrix_one cast_integral_matrix_inv_products)

theorem dual_apply_sum_mul_eval {M P A : Type} [Monoid M] [Group P] [Finite P] [Monoid A] (π : M →* P) (ρ : M →* A) (k : ∀ u, π u = 1 → ρ u = 1) :
    ∃ (G : Subgroup P) (red : G →* A), (∀ g ∈ G, ∃ u, π u = g) ∧ ∀ u, ∃ g : G, g.1 = π u ∧ red g = ρ u := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.card_pos (α := P)).ne'
  have p : ∀ u, π (u ^ e) = (π u)⁻¹ := fun u => eq_inv_of_mul_eq_one_left (by rw [map_pow, ← pow_succ, ← he, pow_card_eq_one'])
  have w : ∀ u v, π u = π v → ρ u = ρ v := fun u v h => by
    rw [← mul_one (ρ u), ← k (u ^ e * v) (by rw [map_mul, p, h, inv_mul_cancel]), ← map_mul, ← mul_assoc, map_mul,
      k (u * u ^ e) (by rw [map_mul, p, mul_inv_cancel]), one_mul]
  let G : Subgroup P := ⟨MonoidHom.mrange π, fun ⟨u, h⟩ => ⟨u ^ e, h ▸ p u⟩⟩
  choose s hs using fun g : G => show ∃ u, π u = g from g.2
  exact ⟨G, ⟨⟨fun g => ρ (s g), k _ (hs 1)⟩, fun a b => (w _ _ (by rw [map_mul, hs, hs, hs]; rfl)).trans (map_mul ρ _ _)⟩,
    fun _ => id, fun u => ⟨⟨_, u, rfl⟩, rfl, w _ _ (hs _)⟩⟩

variable {D : Datum2} {q N : ℕ} {α β α' β' : SquareMatrix D.n ℚ} {w w' s s' v A B : SquareMatrix D.n ℤ} {δ : IntGL D.n}
abbrev matrixReductionMod (n q : ℕ) : SquareMatrix n ℤ →+* SquareMatrix n (ZMod q) := (Int.castRingHom (ZMod q)).mapMatrix
variable (q) in
def IsCongruenceUnit (s : SquareMatrix D.n ℤ) : Prop := sameValueAt 3 s 1 ∧ IsUnit (matrixReductionMod _ q s)
variable (q) in
def CongruenceRelated (w : SquareMatrix D.n ℤ) (α β : SquareMatrix D.n ℚ) : Prop := ∃ s, IsCongruenceUnit q s ∧ β * height_mul2 _ w = height_mul2 _ s * α
theorem IsCongruenceUnit.mul (h : IsCongruenceUnit q s) (h' : IsCongruenceUnit q s') : IsCongruenceUnit q (s * s') :=
  ⟨by simpa only [mul_one] using sameValueAt_mul2 h.1 h'.1, map_mul (matrixReductionMod _ q) s s' ▸ h.2.mul h'.2⟩
theorem congruence_unit_of_mem_level_three (h : δ ∈ D.level2 3) : IsCongruenceUnit q δ.1 := ⟨congr_one_of_mem_congruence h, δ.isUnit.map _⟩
theorem isCoprime_det_of_isUnit_reduction (h : IsUnit (matrixReductionMod _ q s)) : IsCoprime s.det q := ((ZMod.coe_int_isUnit_iff_isCoprime _ q).1
  ((Int.castRingHom (ZMod q)).map_det s ▸ (isUnit_iff_isUnit_det _).1 h :)).symm
theorem CongruenceRelated.one2 : CongruenceRelated q 1 α α := ⟨_, congruence_unit_of_mem_level_three (one_mem _), by simp⟩
theorem CongruenceRelated.mul (h : CongruenceRelated q w' β β') (h' : CongruenceRelated q w α β) : CongruenceRelated q (w' * w) α β' :=
  let ⟨_, a, e⟩ := h
  let ⟨_, b, f⟩ := h'
  ⟨_, a.mul b, by rw [map_mul, map_mul, ← mul_assoc, e, mul_assoc, f, mul_assoc]⟩
theorem CongruenceRelated.left (h : CongruenceRelated q w α β) (a : δ ∈ D.level2 3) : CongruenceRelated q w α (castMap2 δ * β) :=
  one_mul w ▸ CongruenceRelated.mul ⟨_, congruence_unit_of_mem_level_three a, by rw [map_one, mul_one]; rfl⟩ h
theorem nonsing_inv_mul_eq_one (h : DomainSizeBound D q α) : α⁻¹ * α = 1 := nonsing_inv_mul _ (isUnit_det_of_basisChange h.1.1)

theorem target_matches (h : DomainSizeBound D q α) (h' : DomainSizeBound D q β) (a : IsCongruenceUnit q s) (b : IsCongruenceUnit q s')
    (e : β * α⁻¹ * height_mul2 _ s = height_mul2 _ s' ∨ height_mul2 _ s * (β * α⁻¹) = height_mul2 _ s') : ∃ δ ∈ D.level2 3, β = castMap2 δ * α := by
  obtain ⟨x, y, k⟩ := (isCoprime_det_of_isUnit_reduction a.2).mul_right (isCoprime_det_of_isUnit_reduction a.2)
  have i := mul_mem (smul_mem_integral_of_den_dvd h'.1.2) (smul_mem_integral_of_den_dvd h.2.1.2)
  have j : s.det • (β * α⁻¹) ∈ intMatrixSubring _ := e.elim (fun e => ⟨s' * s.adjugate, by
    rw [map_mul, ← e, mul_assoc _ (height_mul2 _ s), ← map_mul, mul_adjugate, map_zsmul, map_one, mul_smul_comm, mul_one]⟩)
    fun e => ⟨s.adjugate * s', by
      rw [map_mul, ← e, ← mul_assoc, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mul_assoc, one_mul]⟩
  rw [smul_mul_smul_comm, ← natCast_zsmul, Nat.cast_mul] at i
  obtain ⟨d, hd⟩ := add_mem (zsmul_mem j x) (zsmul_mem i y)
  rw [smul_smul, smul_smul, ← add_smul, k, one_smul] at hd
  rw [← hd, ← map_mul, ← map_mul] at e
  obtain ⟨S, c, f⟩ := exists_integral_of_congr_one (sameValueAt_trans (A := d) (e.elim (fun e => intCast_injective3 e ▸ by
    simpa only [mul_one] using sameValueAt_mul2 (congr_refl2 (A := d)) (sameValueAt_symm a.1)) fun e => intCast_injective3 e ▸ by
      simpa only [one_mul] using sameValueAt_mul2 (sameValueAt_symm a.1) (congr_refl2 (A := d))) b.1)
  obtain ⟨δ, g, e⟩ := exists_mem_congruence_eq_one_add_smul (basisChange_mul h'.1.1 h.2.1.1) c (hd.symm.trans f)
  exact ⟨δ, g, by rw [e, mul_assoc, nonsing_inv_mul_eq_one h, mul_one]⟩
theorem CongruenceRelated.toPaired (r : CongruenceRelated q w α β) (r' : CongruenceRelated q w α' β) (h : DomainSizeBound D q α) (h' : DomainSizeBound D q α') : ∃ δ ∈ D.level2 3, α' = castMap2 δ * α :=
  let ⟨_, a, e⟩ := r
  let ⟨_, b, f⟩ := r'
  target_matches h h' b a (.inr (by rw [← mul_assoc, ← f, e, mul_assoc, mul_eq_one_comm.1 (nonsing_inv_mul_eq_one h), mul_one]))
variable (q0 : 0 < q)
include q0
theorem lift (h : DomainSizeBound D q α) (a : height_mul2 _ A = q • α) (b : height_mul2 _ B = q • β) (g : IsCongruenceUnit q v) (c : sameValueAt (3 * q ^ 3) (B * w) (v * A)) :
    CongruenceRelated q w α β := by
  obtain ⟨_, ⟨t, rfl⟩, e⟩ := congr_iff_exists_integral_diff.1 c
  obtain ⟨A', a'⟩ := smul_mem_integral_of_den_dvd h.2.1.2
  have k : sameValueAt (3 * q) (v + (3 * q) • (t * A')) v := congr_iff_exists_integral_diff.2 ⟨_, ⟨t * A', rfl⟩, by rw [map_add, map_nsmul]⟩
  refine ⟨_, ⟨sameValueAt_trans (sameValueAt_of_dvd (dvd_mul_right 3 q) k) g.1, (congrArg IsUnit (congr_iff_reduce_eq2.1 (sameValueAt_of_dvd (dvd_mul_left q 3) k))).mpr g.2⟩,
    eq_of_nat_smul_eq q0 ?_⟩
  rw [← smul_mul_assoc, ← b, ← map_mul, e]
  simp only [map_mul, a, map_add, map_nsmul, a', add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc (height_mul2 _ t), nonsing_inv_mul_eq_one h,
    mul_one, smul_smul]
  congr 2
  ring
theorem snd (r : CongruenceRelated q w α β) (r' : CongruenceRelated q w' α β') (c : sameValueAt (3 * q ^ 3) w w') (k : DomainSizeBound D q α) (h : DomainSizeBound D q β) (h' : DomainSizeBound D q β') :
    ∃ δ ∈ D.level2 3, β' = castMap2 δ * β := by
  obtain ⟨A, a⟩ := smul_mem_integral_of_den_dvd k.1.2
  obtain ⟨B, b⟩ := smul_mem_integral_of_den_dvd h'.1.2
  obtain ⟨s, g, e⟩ := r'
  have E : height_mul2 _ (B * w') = height_mul2 _ (s * A) := by rw [map_mul, map_mul, a, b, smul_mul_assoc, e, mul_smul_comm]
  obtain ⟨s', g', e'⟩ := lift q0 k a b g (intCast_injective3 E ▸ sameValueAt_mul2 (congr_refl2 (A := B)) c :)
  obtain ⟨s, g, e⟩ := r
  refine target_matches h h' g g' (.inl (((isUnit_iff_isUnit_det α).2 (isUnit_det_of_basisChange k.1.1)).mul_right_cancel ?_))
  rw [mul_assoc, ← e, ← e', mul_assoc, ← mul_assoc β⁻¹, nonsing_inv_mul_eq_one h, one_mul]
theorem finite_card_le_of_injective_mod {ι : Type} (f : ι → SquareMatrix D.n ℤ) (h : ∀ a b, sameValueAt (3 * q ^ 3) (f a) (f b) → a = b) :
    Finite ι ∧ Nat.card ι ≤ (3 * q ^ 3) ^ D.n ^ 2 := by
  have : NeZero (3 * q ^ 3) := ⟨by positivity⟩
  have i : Function.Injective fun a => matrixReductionMod _ (3 * q ^ 3) (f a) := fun a b e => h a b (congr_iff_reduce_eq2.2 e)
  exact ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans_eq (by
    rw [SquareMatrix, Matrix, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, pow_two])⟩
theorem exists_coset_representatives3 {𝒜 : Set (SquareMatrix D.n ℚ)} (h : ∀ α ∈ 𝒜, DomainSizeBound D q α) : ∃ (k : ℕ) (a : Fin k → SquareMatrix D.n ℚ), k ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧
    (∀ ω, a ω ∈ 𝒜) ∧ (∀ ω ω', (∃ δ ∈ D.level2 3, a ω' = castMap2 δ * a ω) → ω = ω') ∧ ∀ β ∈ 𝒜, ∃ ω, ∃ δ ∈ D.level2 3, a ω = castMap2 δ * β := by
  let s : Setoid 𝒜 := ⟨fun α β => CongruenceRelated q 1 α.1 β.1, fun _ => .one2, fun {α β} r =>
    let ⟨_, a, e⟩ := CongruenceRelated.toPaired .one2 r (h _ β.2) (h _ α.2); e ▸ CongruenceRelated.one2.left a, fun r r' => one_mul (1 : SquareMatrix D.n ℤ) ▸ r'.mul r⟩
  choose A hA using fun α : 𝒜 => smul_mem_integral_of_den_dvd (h _ α.2).1.2
  obtain ⟨f, l⟩ := finite_card_le_of_injective_mod q0 (fun ω : Quotient s => A ω.out) fun a b c => Quotient.out_equiv_out.1
    (lift q0 (h _ a.out.2) (hA _) (hA _) (congruence_unit_of_mem_level_three (one_mem _)) (by simpa using sameValueAt_symm c))
  let e := (Finite.equivFin (Quotient s)).symm
  exact ⟨_, fun ω => (e ω).out.1, l, fun ω => (e ω).out.2, fun ω ω' ⟨_, a, k⟩ => e.injective (Quotient.out_equiv_out.1
    ((congrArg (CongruenceRelated q 1 _) k).mpr (CongruenceRelated.one2.left a))), fun β b => ⟨e.symm ⟦⟨β, b⟩⟧, CongruenceRelated.toPaired .one2 (by
      simp only [Equiv.apply_symm_apply]; exact Quotient.mk_out (s := s) ⟨β, b⟩) (h β b) (h _ (e _).out.2)⟩⟩
omit q0

theorem exists_coset_representatives4 (exists_iterated_contraction : BoundedSymplecticDiagonalization) (c2 : F.hTwoLeC) : FiniteCosetRepresentatives := fun D q q0 => by
  classical
  obtain ⟨k, a, a1, a2, -, hReps⟩ := exists_coset_representatives3 q0 (𝒜 := {α | DomainSizeBound D q α}) fun _ => id
  obtain ⟨⟨U, -, u1, hUProp⟩, -⟩ := exists_iterated_contraction D
  have m : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.subspaceSlice U D.y₀ = D.X := Set.ext fun y => and_iff_left_of_imp fun h => sub_mem (hUProp y h).2.1 (hUProp _ m).2.1
  refine ⟨Finset.univ.image a, Finset.card_image_le.trans ((Finset.card_fin k).trans_le a1), Finset.forall_mem_image.2
    fun ω _ => a2 ω, fun α h => ⟨?_, fun γ g => ⟨⟨basisChange_mul h.1.1 (basisChange_of_mem_congruence g), den_dvd_of_smul_mem_integral q0 ?_⟩, ⟨basisChange_inv (basisChange_mul h.1.1 (basisChange_of_mem_congruence g)),
      den_dvd_of_smul_mem_integral q0 ?_⟩, fun z k => ?_⟩⟩⟩
  · obtain ⟨ω, δ, b, e⟩ := hReps α h
    exact ⟨_, Finset.mem_image_of_mem a (Finset.mem_univ ω), δ⁻¹, inv_mem b, by
      rw [e, ← mul_assoc, castMap2, castMap2, (cast_integral_matrix_inv_products δ).2, one_mul]⟩
  · exact smul_mul_assoc q α _ ▸ mul_mem (smul_mem_integral_of_den_dvd h.1.2) ⟨_, rfl⟩
  · rw [Matrix.mul_inv_rev, ← mul_smul_comm, inv_eq_right_inv (A := castMap2 γ) (cast_integral_matrix_inv_products γ).1]
    exact mul_mem ⟨_, rfl⟩ (smul_mem_integral_of_den_dvd h.2.1.2)
  rw [← mulVec_mulVec, (c2 D U _ γ g (hUProp _ m).1 (e.symm ▸ (UniformStatement.isAut_unipotent_real g).2)).2 z ((u1 z).2 k), h.2.2 z k]

theorem main_theorem8 : BoundedLocalDataPrimes := fun D C σ x x' u y y' v α β q m m' l i h => by
  obtain ⟨u', w, -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ x x' u m).1
  obtain ⟨v', w', -⟩ := (inverse_matching_holds D (correspondenceOfDatum C) σ y y' v m').1
  rw [ratCongr_iff_limMatrix_intertwines w.c w'.c] at l
  have z : ∀ {u v' : ℕ → SquareMatrix D.n ℤ} {α β}, IsCoherentSeq u → IsCoherentSeq v' → smooth_hypersurfaces_result u * ratMatrixToAlgebra α * smooth_hypersurfaces_result v' = ratMatrixToAlgebra β → (∀ i j, (α i j).den ∣ q) →
      ∀ i j, (β i j).den ∣ q := fun {u v' α β} c c' e d => q.eq_zero_or_pos.elim (fun k _ _ => k ▸ dvd_zero _) fun q0 => by
    obtain ⟨A, a⟩ := smul_mem_integral_of_den_dvd d
    exact den_dvd_of_smul_mem_integral q0 ((exists_int_of_limMatrix_eq_rat ((c.mul (.const A)).mul c') (by
      rw [limMatrix_mul, limMatrix_mul, preservesLie_complexify, show queryKey A = _ from a, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, e])).imp
        fun _ => Eq.symm)
  have f : ∀ {x x' u}, C.GaloisCompatibleData σ x x' u → ∀ a, (∀ x ∈ D.X, IsKilledByAd D x a) → smooth_hypersurfaces_result u *ᵥ auxWidth a = auxWidth a := fun m a k =>
    let ⟨d, A, _, p, e, _⟩ := exists_common_denominator_vec a a
    (transports_iff_limMatrix (C.wf _ _ _ _ m).2.2.2.1).1 ⟨d, A, A, p, e, e, fun N p => ((C.wf _ _ _ _ m).2.2.2.2 N p A).2 fun x b => by
      rw [e, show countable_algebraicClosure_rat ((d : ℚ) • a) = (d : ℝ) • countable_algebraicClosure_rat a from funext fun i => by simp [countable_algebraicClosure_rat], mulVec_smul, k x b, smul_zero]⟩
  refine ⟨⟨i, z w'.c w.symm.c (by rw [l, mul_assoc, w.i, mul_one]) h.1.2⟩, ⟨basisChange_inv i, z w.c w'.symm.c ?_ h.2.1.2⟩,
    fun a k => ratVecEmbed_injective ?_⟩
  · rw [← one_mul (smooth_hypersurfaces_result u), ← ratEmbed_one, ← nonsing_inv_mul _ (isUnit_det_of_basisChange i), ratEmbed_mul, mul_assoc (ratMatrixToAlgebra β⁻¹), ← l, mul_assoc (ratMatrixToAlgebra β⁻¹),
      mul_assoc (smooth_hypersurfaces_result v), ← ratEmbed_mul, mul_eq_one_comm.1 (nonsing_inv_mul_eq_one h), ratEmbed_one, mul_one, mul_assoc, w'.i, mul_one]
  rw [← ratEmbed_mulVec, ← f m a k, mulVec_mulVec, ← l, ← mulVec_mulVec, ratEmbed_mulVec, h.2.2 a k, f m' a k, f m a k]

theorem component2 : WitnessOfCongruenceData := fun D C ζ l q j Y 𝒜 m b h => by
  obtain ⟨q0, lq, hY⟩ := h.coordWeight
  obtain ⟨k, a, a1, a2, a3, hReps⟩ := exists_coset_representatives3 q0 fun α i => (h.den α i).1
  have d := fun ω => (h.den _ (a2 ω)).1
  have hPos : 0 < 3 * q ^ 3 := by positivity
  have hqDvd : q ∣ 3 * q ^ 3 := (dvd_pow_self q three_ne_zero).mul_left 3
  let M : Submonoid (SquareMatrix D.n ℤ × Equiv.Perm (Fin k)) :=
    { carrier := {p | IsCongruenceUnit q p.1 ∧ (∀ z, sameValueAt q (p.1 * ad D.L ℤ z) (ad D.L ℤ (p.1 *ᵥ z) * p.1) ∧
        ((∀ x ∈ D.X, IsKilledByAd D x (matrixCentralizer z)) → ∀ i, (q : ℤ) ∣ (p.1 *ᵥ z - z) i)) ∧ ∀ ω, CongruenceRelated q p.1 (a ω) (a (p.2 ω))}
      one_mem' := ⟨congruence_unit_of_mem_level_three (one_mem _), fun z => ⟨by simpa using congr_refl2, fun _ i => by simp⟩, fun _ => .one2⟩
      mul_mem' := fun {p p'} r r' => ⟨r.1.mul r'.1, fun z => ⟨by
        have := sameValueAt_mul2 (congr_refl2 (A := p.1)) (r'.2.1 z).1
        rw [← mul_assoc, ← mul_assoc] at this
        simpa only [mul_assoc, mulVec_mulVec, Prod.fst_mul] using sameValueAt_trans this (sameValueAt_mul2 (r.2.1 _).1 congr_refl2), fun c i => by
        have := dvd_add (UniformStatement.dvd_mul_vec_of_dvd p.1 ((r'.2.1 z).2 c) i) ((r.2.1 z).2 c i)
        rwa [← Pi.add_apply, mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] at this⟩, fun ω => (r.2.2 _).mul (r'.2.2 ω)⟩ }
  have hMod : ∀ {σ x x' u}, C.GaloisCompatibleData σ x x' u → IsCongruenceUnit q (u (3 * q ^ 3)) := fun m =>
    let ⟨_, _, c⟩ := C.inv _ _ _ _ m
    ⟨sameValueAt_trans (sameValueAt_symm ((C.wf _ _ _ _ m).2.2.2.1 3 _ hPos (dvd_mul_right _ _))) (C.wf _ _ _ _ m).2.2.1, .of_mul_eq_one _
      ((map_mul (matrixReductionMod _ q) _ _).symm.trans ((congr_iff_reduce_eq2.1 (sameValueAt_of_dvd hqDvd (congr_one_mul_comm (c _ hPos)))).trans (map_one (matrixReductionMod _ q))))⟩
  obtain ⟨G, red, g1, g2⟩ := dual_apply_sum_mul_eval ((MonoidHom.snd _ _).comp M.subtype) (((matrixReductionMod D.n l).toMonoidHom.comp (.fst _ _)).comp M.subtype)
    fun p e => (congr_iff_reduce_eq2.1 (h.core p.1.1 (isCoprime_det_of_isUnit_reduction p.2.1.2) (fun z => (p.2.2.1 z).1) (fun z => (p.2.2.1 z).2) fun α i => by
      obtain ⟨ω, δ, c, f⟩ := hReps α i
      obtain ⟨s, -, r⟩ := p.2.2.2 ω
      rw [show p.1.2 = 1 from e, Equiv.Perm.one_apply, f] at r
      refine ⟨δ⁻¹.1 * s * δ.1, show α * height_mul2 _ _ = height_mul2 _ _ * α from ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← show _ = height_mul2 _ s * (height_mul2 _ δ.1 * α) from r, ← mul_assoc, ← mul_assoc,
        show height_mul2 _ δ⁻¹.1 * castMap2 δ = 1 from (cast_integral_matrix_inv_products δ).2, one_mul])).trans (map_one (matrixReductionMod _ l))
  have hPermUnique : ∀ {w w'} {π π' : Equiv.Perm (Fin k)}, (w, π) ∈ M → (w', π') ∈ M → sameValueAt (3 * q ^ 3) w w' → π = π' := fun r r' c =>
    Equiv.ext fun ω => a3 _ _ (snd q0 (r.2.2 ω) (r'.2.2 ω) c (d _) (d _) (d _))
  have mk : ∀ {σ x x' u} (P : Fin k → Fin k → Prop), C.GaloisCompatibleData σ x x' u → (∀ ω, ∃ ω', CongruenceRelated q (u (3 * q ^ 3)) (a ω) (a ω') ∧ P ω ω') →
      ∃ g : G, (u (3 * q ^ 3), g.1) ∈ M ∧ red g = gatherAt l (u l) ∧ ∀ ω, P ω (g.1 ω) := fun {_ _ _ u} P m e => by
    choose f f1 f2 using e
    have r : (u (3 * q ^ 3), Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun ω ω' e =>
        a3 _ _ ((f1 ω).toPaired (e ▸ f1 ω') (d _) (d _)))) ∈ M := ⟨hMod m, fun z => ((C.wf _ _ _ _ m).2.2.2.2 _ hPos z).imp (sameValueAt_of_dvd hqDvd)
      fun c k i => (Int.natCast_dvd_natCast.2 hqDvd).trans (c k i), f1⟩
    obtain ⟨g, e, e'⟩ := g2 ⟨_, r⟩
    exact ⟨g, e ▸ r, e'.trans (congr_iff_reduce_eq2.1 ((C.wf _ _ _ _ m).2.2.2.1 l _ hPos (lq.trans hqDvd))).symm, e ▸ f2⟩
  choose ι one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant using fun γ : D.level2 3 => mk (fun ω ω' => ∃ δ ∈ D.level2 3, a ω' * castMap2 γ.1 = castMap2 δ * a ω)
    ((correspondenceOfDatum C).one' (mem_connectedComponentIn D.mem) γ.2) fun ω => by
      obtain ⟨ω', δ, c, e⟩ := hReps _ (h.sigma_equivariant _ (a2 ω) _ (inv_mem γ.2)).1
      replace e : a ω' * castMap2 γ.1 = castMap2 δ * a ω := by
        rw [e, mul_assoc, mul_assoc, show castMap2 γ.1⁻¹ * castMap2 γ.1 = 1 from (cast_integral_matrix_inv_products γ.1).2, mul_one]
      exact ⟨ω', ⟨_, congruence_unit_of_mem_level_three c, e⟩, δ, c, e⟩
  choose t ht using fun g : G => g1 g g.2
  obtain ⟨p, p1, p2⟩ := h.small
  refine ⟨⟨k, j, G, red, .mk' ι fun γ δ => Subtype.ext (hPermUnique (one_le_I_two _) (M.mul_mem (one_le_I_two γ) (one_le_I_two δ)) congr_refl2), fun x p => b (a p.2) p.1 x,
    ⟨a1.trans hY, (finite_card_le_of_injective_mod q0 (fun g => (t g).1.1) fun g g' c => Subtype.ext ((ht g).symm.trans ((hPermUnique (t g).2 (t g').2 c).trans
      (ht g')))).2.trans hY⟩, fun p => (h.den _ (a2 _)).2 _, alpha_add_three_le_two_pow_I_two, fun γ x c z ω i => ?_, fun σ x x' u c m => ?_,
    fun i => ⟨p, p1, fun x c z s => p2 _ (a2 _) i x c z _⟩, fun x c ω ω' e => a3 _ _ (h.sep _ (a2 _) _ (a2 _) x c e)⟩⟩
  · obtain ⟨δ, f, e⟩ := one_le_second_constant γ ω
    have := ((h.sigma_equivariant _ (a2 ((ι γ).1 ω)) _ γ.2).2 z x c).2 i
    rwa [e, ((h.sigma_equivariant _ (a2 ω) δ f).2 z x c).1] at this
  refine (mk (fun ω ω' => ∀ i z, σ (b (a ω) z x / C.θ 3 x i ^ j) = b (a ω') z x' / C.θ 3 x' i ^ j) m fun ω => ?_).imp
    fun g r => ⟨r.2.1, fun i z ω => r.2.2 ω i z⟩
  obtain ⟨β, f, ⟨y, y', v, m', e⟩, r⟩ := h.is_galois_of_algebraic_alg_closed σ x x' u c m _ (a2 ω)
  obtain ⟨ω', δ, f', e'⟩ := hReps β f
  obtain ⟨A, hA⟩ := smul_mem_integral_of_den_dvd (d ω).1.2
  obtain ⟨B, hB⟩ := smul_mem_integral_of_den_dvd (h.den β f).1.1.2
  have c1 := (C.wf _ _ _ _ m).2.2.2.1
  have c2 := (C.wf _ _ _ _ m').2.2.2.1
  refine ⟨ω', e' ▸ (lift q0 (d ω) hA hB (hMod m') (sameValueAt_symm ((intCongr_iff_limMatrix_intertwines c1 c2).2 ?_ _ hPos))).left f', fun i z => ?_⟩
  · rw [show queryKey A = _ from hA, show queryKey B = _ from hB, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, (ratCongr_iff_limMatrix_intertwines c1 c2).1 e]
  rw [r, e', ((h.sigma_equivariant β f δ f').2 z x' (C.wf _ _ _ _ m).2.1).1]

end PureShimura2.heightSubmodule.E
