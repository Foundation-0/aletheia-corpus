/- Reading edition
Records how the Frobenius-type automorphisms act on the uniformizers and tensor powers,
and derives a Lang-type solvability property from complete local rings. Also constructs
integral twisted conjugators under divisibility and bounded-weight hypotheses.
-/

import P.PureShimura.V.ValuationIwasawaDecompositionLemmas
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex IsLocalRing
open Transfer4 (WeightedLieData)
open LatticeModel (AdmissibleSubspaceSequence)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ Λ' : AuxVar2 l} {ν μ : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : AdmissibleSubspaceSequence p ε K F)
  {g b : SquareMatrix n K} {ϱ rhoInv : SquareMatrix n F}
variable (H) in
def LangSurjectivity : Prop := ∀ Λ, ∀ g ∈ G H Λ E.O.toSubring, ((List.range ε).map fun j => g.map (E.τ ^ j : F ≃+* F)).prod = 1 →
  ∃ k ∈ G H Λ E.O.toSubring, ∃ ν, k * g = H.scale2 ν E.ζ * k.map E.τ
variable (H) in
def LangSolvable : Prop := ∀ Λ, ∀ g ∈ G H Λ E.W.toSubring, ∃ h ∈ G H Λ E.W.toSubring, h * g = h.map E.σ
theorem sigma_mem (a) (h : a ∈ E.W.toSubring) : E.σ a ∈ E.W.toSubring := (E.int _).1 (E.is_galois_of_algebraic_alg_closed.1 a ▸ (E.iso _).1.2 ((E.int a).2 h))
theorem smallCols (g : SquareMatrix n K) : (g.map E.σ).map E.ι = (g.map E.ι).map E.s := Matrix.ext fun _ _ => (E.is_galois_of_algebraic_alg_closed.1 _).symm
theorem map_tau_map_iota (g : SquareMatrix n K) : (g.map E.ι).map E.τ = g.map E.ι := Matrix.ext fun _ _ => (E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.2.1 _).2 ⟨_, rfl⟩
theorem frobenius_map_v : Units.map (E.s : F →+* F) E.v = 1 * E.v := Units.ext (E.is_galois_of_algebraic_alg_closed.2.1.trans (one_mul _).symm)
theorem hLt2 : Units.map (E.τ : F →+* F) E.v = E.ζ * E.v := Units.ext E.is_galois_of_algebraic_alg_closed.2.2.1
theorem sigma_map_uniformizer : Units.map (E.σ : K →+* K) E.ϖ = E.ϖ := Units.ext (show E.σ E.ϖ.1 = _ by rw [E.basics2.2.2.1, map_natCast])
theorem tensorPow_map_s (ν) : (H.scale2 ν E.v).map E.s = H.scale2 ν E.v := (mapMatrix_tensorPow (E.s : F →+* F) ν _).trans (by rw [frobenius_map_v, one_mul])
theorem tensorPow_map_tau (ν) : (H.scale2 ν E.v).map E.τ = H.scale2 ν E.ζ * H.scale2 ν E.v := (mapMatrix_tensorPow (E.τ : F →+* F) ν _).trans (by rw [hLt2, tensorPow_mul])
theorem map_sigma_tensorPow (ν) : (H.scale2 ν E.ϖ).map E.σ = H.scale2 ν E.ϖ := (mapMatrix_tensorPow (E.σ : K →+* K) ν _).trans (by rw [sigma_map_uniformizer])
theorem twistedConj_map_sigma : slotDegree H ν E (g.map E.σ) = (slotDegree H ν E g).map E.s := by simp only [slotDegree_eq_head_add, Matrix.map_mul, tensorPow_map_s, smallCols]
variable (γ : degreeFactor3 H E.W.toSubring)
include γ
theorem langSolvable_of_complete_local {c} (u : IsUnit (c.factorial : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : SquareMatrix _ O), 2 ≤ q →
    withinBounds c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → Lie.isAutomorphismMatrix H.L θ → (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ) : LangSolvable H E := fun Λ g a => by
  obtain ⟨M, m, rfl⟩ := SecondAuxIndex.group_le_map γ.d.two a
  have := E.basics2.1.1
  have := E.torsion_bound_of_projection_inputs.1
  have := E.torsion_bound_of_projection_inputs.2.2.1
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := h Λ E.W (((E.σ : K →+* K).comp E.W.subtype).codRestrict E.W fun a => sigma_mem E _ a.2) p 1
    E.basics2.2.2.2.2.1.two_le (withinBounds_top_of_factorial u) (fun a => (residue_eq_zero_iff10 E.basics2.1 _).2 (inverseTransport_of_fixing E (r := ε - 1) (by
      have := ((E.iso _).2.2 ((E.int _).2 a.2)).1
      rw [E.is_galois_of_algebraic_alg_closed.1, ← map_pow, ← map_sub, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← _root_.zpow_neg_one] at this
      rwa [map_mul, ← _root_.zpow_neg_one, embed_uniformizer_zpow2, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, mul_comm,
        show (ε : ℤ) * -1 + (ε - 1) = -1 by ring]) (by omega))) ⟨isUnit_one, limMatrix_const_one⟩
    (fun i j f => by rw [show i = j from by_contra fun z => f (one_apply_ne z)]) M m
  rw [mul_one, one_mul] at y2
  exact ⟨_, map_mem_G2 γ.d.two theta_mem_projective_cone, (map_mul _ _ _).symm.trans (congrArg E.W.toSubring.subtype.mapMatrix y2)⟩
theorem langSurjectivity_of_complete {c} (u : IsUnit (c.factorial : E.W.toSubring)) (u' : IsUnit (ε : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ),
    withinBounds c (⊤ : Subring O) → IsUnit (e : O) → IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 →
    (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O), ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 →
    ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.scale2 ν ζ * k.map τ) : LangSurjectivity H E := fun Λ g a b => by
  obtain ⟨M, m, rfl⟩ := SecondAuxIndex.group_le_map (mem_ring E γ).d.two a
  have := E.torsion_bound_of_projection_inputs.2.1
  have := E.torsion_bound_of_projection_inputs.2.2.2
  obtain ⟨τ, t1⟩ : ∃ τ : E.O →+* E.O, ∀ a, (τ a).1 = E.τ a :=
    ⟨((E.τ : F →+* F).comp E.O.subtype).codRestrict E.O fun a => (E.iso _).2.1.2 a.2, fun _ => rfl⟩
  have t2 : ∀ (j : ℕ) a, ((τ ^ j) a).1 = (E.τ ^ j : F ≃+* F) a := fun j a => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ']; exact (t1 _).trans (congrArg _ ih)
  obtain ⟨ζ, hZetaMap⟩ : ∃ ζ : E.Oˣ, Units.map (E.O.subtype : E.O →* F) ζ = E.ζ := ⟨⟨⟨_, (zeta_mem_units E).1⟩, ⟨_, (zeta_mem_units E).2⟩,
    Subtype.ext E.ζ.mul_inv, Subtype.ext E.ζ.inv_mul⟩, rfl⟩
  have hZetaPow : ζ ^ ε = 1 := Units.map_injective (f := (E.O.subtype : E.O →* F)) Subtype.val_injective (by
    rw [map_pow, hZetaMap, map_one, E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.1])
  obtain ⟨k, k1_2, ν, k2⟩ := h Λ E.O τ ε ζ (withinBounds_top_of_factorial (map_natCast (integralInclusion E) _ ▸ u.map (integralInclusion E) :)) (map_natCast (integralInclusion E) _ ▸ u'.map (integralInclusion E) :)
    ⟨by rw [← map_pow, ← Units.val_pow_eq_pow_val, hZetaPow, Units.val_one, map_one], fun i f => E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.2.2 i (by
      rw [← map_pow, ← sub_eq_zero, ← map_one (residue E.O), ← map_sub, residue_eq_zero_iff, residue_eq_zero_iff10 E.basics2.2.1] at f
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← hZetaMap])⟩ hZetaPow
    (RingHom.ext fun a => Subtype.ext ((t2 ε a).trans (by rw [E.is_galois_of_algebraic_alg_closed.2.2.2.2.1]; rfl))) (fun a => (residue_eq_zero_iff10 E.basics2.2.1 _).2 (by
      have := ((E.iso _).2.2 a.2).2.1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← t1] at this)) M m
    (map_injective Subtype.val_injective (show E.O.subtype.mapMatrix _ = E.O.subtype.mapMatrix _ by
      rw [map_list_prod, List.map_map, map_one, ← b]
      exact congrArg _ (List.map_congr_left fun j _ => Matrix.ext fun _ _ => t2 j _)))
  refine ⟨_, map_mem_G2 (mem_ring E γ).d.two k1_2, ν, (map_mul _ _ _).symm.trans ((congrArg E.O.subtype.mapMatrix k2).trans ?_)⟩
  rw [map_mul, mapMatrix_tensorPow, hZetaMap]
  exact congrArg _ (Matrix.ext fun _ _ => t1 _)
theorem exists_decomp_of_langSurjectivity (ta : LangSurjectivity H E) (le : Λ' ≤ Λ) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * rhoInv = 1) (a : rhoInv * ϱ.map E.τ ∈ G H Λ' E.O.toSubring) :
    ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ ∃ k ∈ G H Λ' E.O.toSubring, ϱ = g.map E.ι * (H.scale2 ν E.v * k) := by
  have c : ∀ N, ((List.range N).map fun j => (rhoInv * ϱ.map E.τ).map (E.τ ^ j : F ≃+* F)).prod = rhoInv * ϱ.map (E.τ ^ N : F ≃+* F) :=
    fun N => by
      induction N with
      | zero => exact (mul_eq_one_comm.1 e).symm
      | succ N ih => rw [List.prod_range_succ, ih, Matrix.map_mul, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one _ e), pow_succ]; rfl
  obtain ⟨k, k1_2, ν, k2⟩ := ta _ _ a (by rw [c, E.is_galois_of_algebraic_alg_closed.2.2.2.2.1]; exact mul_eq_one_comm.1 e)
  obtain ⟨η, b⟩ := exists_close_lattice_approx γ.d.standard_statement (ramification_pos E) ν
  rw [← sub_add_cancel ν ((ε : ℤ) • η), ← tensorPow_add, tensorPow_zsmul, zpow_natCast, E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.1, tensorPow_one, mul_one] at k2
  generalize ν - (ε : ℤ) • η = ν at b k2
  obtain ⟨hLower8, hPowEq19, hFinal⟩ := inv_mem_and_mul_inv_eq_one (degreeFactor_extension E γ).d.toTaggedIndex k1_2
  obtain ⟨g, hg⟩ := down2 E (M := ϱ * (k⁻¹ * H.scale2 (-ν) E.v)) (by
    rw [Matrix.map_mul, Matrix.map_mul, tensorPow_map_tau, ← mul_mul_cancel_left e (ϱ.map _), ← mul_mul_cancel_left hFinal (rhoInv * _), k2]
    simp only [mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.τ hPowEq19), mul_mul_cancel_left (tensorPow_mul_neg ν E.ζ)])
  exact ⟨g, mem_of_map_mem (degreeFactor_restrict E γ) E.ι (hg ▸ mul_mem h (mul_mem (G_mono le (mem_G_of_le le_top hLower8)) (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _)))), ν, b, k, k1_2, by
    simp only [hg, mul_assoc, mul_mul_cancel_left (tensorPow_neg_mul ν E.v), hFinal, mul_one]⟩
theorem exists_twistedConj_preimage_of_dvd (L : ∀ v ∈ Λ', (ε : ℤ) ∣ v ⬝ᵥ ν) (h : g ∈ G H Λ' ⊤) : ∃ j ∈ G H Λ' (⊤ : Subring K), slotDegree H ν E j = g.map E.ι := by
  obtain ⟨j, hj⟩ := down2 E (M := H.scale2 ν E.v * g.map E.ι * H.scale2 (-ν) E.v) (Matrix.ext fun a b => by
    rw [map_apply, coweight_conj_apply, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, map_apply]
    refine (E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.2.1 _).2 ((eq_or_ne (g a b) 0).elim (fun z => ⟨0, by simp [z]⟩) fun z => ?_)
    obtain ⟨r, e⟩ := L _ (by_contra fun f => z (mem_weightSpace_of_mem h a b f))
    exact ⟨_, by rw [e, ← embed_uniformizer_zpow2, ← map_mul]⟩)
  exact ⟨j, mem_of_map_mem (degreeFactor_restrict E γ) E.ι (hj ▸ mul_mem (mul_mem (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _)) (map_mem_G_top E γ h)) (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _))), by
    simp only [slotDegree_eq_head_add, hj, mul_assoc, mul_mul_cancel_left (tensorPow_neg_mul ν E.v), tensorPow_neg_mul, mul_one]⟩
theorem exists_integral_conj_of_lang (la : LangSolvable H E) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (h : IwasawaForm H Λ E.W.toSubring E.ϖ g 0) (c : slotDegree H ν E g ∈ integralMatrices E.O.toSubring) :
    ∃ j ∈ G H Λ (⊤ : Subring K), slotDegree H ν E j ∈ G H Λ E.O.toSubring ∧ j⁻¹ * g * j.map E.σ ∈ G H Λ E.W.toSubring := by
  have hTagged2 := (degreeFactor_restrict E γ).d.toTaggedIndex
  obtain ⟨Λ', L⟩ : ∃ Λ' : AuxVar2 l, ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν := ⟨Λ ⊓ (AddSubgroup.zmultiples (ε : ℤ)).comap
    (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν), fun v => and_congr_right' Int.mem_zmultiples_iff⟩
  have le : Λ' ≤ Λ := fun v a => ((L v).1 a).1
  obtain ⟨k, k1_2, k2⟩ := eq_of_mutual_pairing_two E γ hν L h c
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := la _ k k1_2
  obtain ⟨witness, hWitness, hRest⟩ := inv_mem_and_mul_inv_eq_one hTagged2 theta_mem_projective_cone
  obtain ⟨j, hFirstCond, hSum8⟩ := exists_twistedConj_preimage_of_dvd E γ (ν := ν) (fun v a => ((L v).1 a).2) (mem_G_of_le le_top witness)
  replace hFirstCond := G_mono le hFirstCond
  obtain ⟨hStep53, hFixed53, hMemConj⟩ := inv_mem_and_mul_inv_eq_one hTagged2 hFirstCond
  refine ⟨j, hFirstCond, hSum8 ▸ map_mem_G_integral E γ (G_mono le witness), mem_of_approx_one E γ hν (mul_mem (mul_mem hStep53 h.mem_G)
    (G_map (E.σ : K →+* K) hTagged2.two (fun _ _ => trivial) hFirstCond)) ?_⟩
  have := k2.powAct ((map_entrywise_iff E).2 (G_mem_entrywise γ theta_mem_projective_cone)) ((map_entrywise_iff E).2 (G_mem_entrywise γ (G_map (E.σ : K →+* K) hTagged2.two (sigma_mem E) witness)))
  rw [← Matrix.map_mul, ← Matrix.map_mul, y2, RingHom.coe_coe, map_mul_eq_one_of_mul_eq_one E.σ hWitness, Matrix.map_one _ E.ι.map_zero E.ι.map_one] at this
  rwa [map_mul, map_mul, twistedConj_map_sigma, hSum8, ← smallCols, left_inv_eq_right_inv (show slotDegree H ν E j⁻¹ * y⁻¹.map E.ι = 1 by
    rw [← hSum8, ← map_mul, hMemConj, map_one]) (map_mul_eq_one_of_mul_eq_one E.ι hRest)]
theorem exists_fixed_lift (ta : LangSurjectivity H E) (la : LangSolvable H E) (hp : 2 * ε < p) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hb : PadicFrobeniusLift.InDoubleCoset H Λ E.W.toSubring E.ϖ μ b) (bs : b.map E.σ = b) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * rhoInv = 1)
    (d : rhoInv * b.map E.ι * ϱ ∈ T H ⊤) (a : rhoInv * ϱ.map E.s ∈ N H Λ E.O.toSubring) (a' : rhoInv * ϱ.map E.τ ∈ N H Λ E.O.toSubring) :
    ∃ (w : IntLatticeAut l) (m : ℕ → Fin l → ℤ), WittMultiIndex H w (rhoInv * ϱ.map E.τ) ∧ (∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) ∧ m ε = m 0 ∧
      (∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1) ∧ (∃ s ∈ G H Λ E.W.toSubring, ∃ w, WittMultiIndex H w s ∧ ∀ v, w v ⬝ᵥ m 0 = v ⬝ᵥ μ) ∧
      ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ (∃ k ∈ G H (hPrimeCase Λ (∑ i ∈ Finset.range ε, m i)) E.O.toSubring,
        ϱ = g.map E.ι * (H.scale2 ν E.v * k)) ∧ ∃ y : SquareMatrix n K, g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring ∧
        rhoInv * y.map E.ι * ϱ ∈ T H E.O.toSubring ∧ rhoInv * y.map E.ι * ϱ * torusElement2 H (unitPowProd E m) = rhoInv * b.map E.ι * ϱ := by
  have σ := γ.d.standard_statement
  have hTagged2 := (degreeFactor_restrict E γ).d.toTaggedIndex
  have hRightData := (degreeFactor_extension E γ).d.toTaggedIndex
  have hGammaInput := mem_ring E γ
  have φ := isUniformizer_of_dvr E.basics2.2.1
  have ψ := isUniformizer_of_dvr E.basics2.1
  obtain ⟨w, hw⟩ := exists_weyl_of_mem_normalizer hGammaInput a'
  obtain ⟨w', hw'⟩ := exists_weyl_of_mem_normalizer hGammaInput a
  have o : toLinearEnd w ^ ε = 1 := eq_one_of_fixes_all_weights σ fun i => by_contra fun f => one_ne_zero ((one_apply_eq i).symm.trans
    ((partitionEntropy (show 1 = rhoInv * ϱ.map (E.τ ^ ε : F ≃+* F) by rw [E.is_galois_of_algebraic_alg_closed.2.2.2.2.1]; exact (mul_eq_one_comm.1 e).symm) i i).trans
      (apply_eq_zero_of_wt_ne E.τ e hw ε i i (Ne.symm f))))
  obtain ⟨χ, x1, hChiSpec⟩ := ratIndicator (H := H) E.basics2.2.2.2.2.2 o
  have lv : ∀ {M : SquareMatrix n F} {w η}, M ∈ N H Λ E.O.toSubring → WittMultiIndex H w M → (∀ v, w v ⬝ᵥ η = v ⬝ᵥ η) → M ∈ G H (hPrimeCase Λ η) E.O.toSubring :=
    fun a b c => mem_levi_of_block_diagonal hGammaInput.x hGammaInput.d a.1 fun i j f => b i j fun z => f (by rw [z, c])
  obtain ⟨g, hgMem, ν, hν, k, k1_2, r⟩ := exists_decomp_of_langSurjectivity E γ ta (Λ' := hPrimeCase Λ χ) inf_le_left h e (lv a' hw x1)
  obtain ⟨g1, g2, hDecomp⟩ := inv_mem_and_mul_inv_eq_one hTagged2 hgMem
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = H.scale2 ν E.v * k := ⟨_, rfl⟩
  have hThetaMem : θ ∈ G H (hPrimeCase Λ χ) ⊤ := hθ ▸ mul_mem (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _)) (mem_G_of_le le_top k1_2)
  obtain ⟨hBoundZero, hBoundOne, hBoundTwo⟩ := inv_mem_and_mul_inv_eq_one hRightData hThetaMem
  rw [← hθ] at r
  obtain rfl : rhoInv = θ⁻¹ * g⁻¹.map E.ι := left_inv_eq_right_inv (mul_eq_one_comm.1 e) (r ▸ mul_inv_pair (map_mul_eq_one_of_mul_eq_one E.ι g2) hBoundOne)
  have hConjMap : ∀ y : SquareMatrix n K, θ⁻¹ * g⁻¹.map E.ι * y.map E.ι * ϱ = θ⁻¹ * (g⁻¹ * y * g).map E.ι * θ := fun y => by
    simp only [r, Matrix.map_mul, mul_assoc]
  obtain ⟨μ', t1, t2, hMuSpec⟩ := segmentProfile γ ψ c hb hgMem (η := χ) (mem_of_map_mem (degreeFactor_restrict E γ) E.ι (by
    have := mul_mem (mul_mem hThetaMem (SecondAuxIndex.T_le_G d)) hBoundZero
    rwa [hConjMap, mul_assoc θ⁻¹, mul_mul_cancel_left hBoundOne, mul_assoc _ θ, hBoundOne, mul_one] at this))
  choose D hD using exists_dual_of_addEquiv w
  have m1 : ∀ i v, w v ⬝ᵥ D^[i + 1] μ' = v ⬝ᵥ D^[i] μ' := fun i v => by rw [Function.iterate_succ_apply', hD]
  have hIterateEq : D^[ε] μ' = D^[0] μ' := by
    have : ∀ i v, (toLinearEnd w ^ i) v ⬝ᵥ D^[i] μ' = v ⬝ᵥ μ' := fun i v => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', ← ih]; exact m1 i _
    exact dotProduct_eq _ _ fun v => by rw [dotProduct_comm, dotProduct_comm _ v]; exact (o ▸ this ε v :)
  have hWtDotLeOne : ∀ i a, |H.wt a ⬝ᵥ D^[i] μ'| ≤ 1 := fun i => by
    induction i with
    | zero => exact t2
    | succ i ih =>
      intro j
      obtain ⟨j', f, -⟩ := (hw.inv2 (inv_mem_and_mul_inv_eq_one hRightData a'.1).2.1).ex hRightData (inv_mem_and_mul_inv_eq_one hRightData a'.1).1 j
      rw [← w.apply_symm_apply (H.wt j), m1, ← f]
      exact ih j'
  refine ⟨w, fun i => D^[i] μ', hw, m1, hIterateEq, hWtDotLeOne, hMuSpec, ?_⟩
  change IwasawaForm _ _ _ _ _ ((fun i => D^[i] μ') 0) at t1
  change ∀ i v, _ ⬝ᵥ (fun i => D^[i] μ') (i + 1) = _ ⬝ᵥ (fun i => D^[i] μ') i at m1
  change (fun i => D^[i] μ') ε = (fun i => D^[i] μ') 0 at hIterateEq
  change ∀ i a, |_ ⬝ᵥ (fun i => D^[i] μ') i| ≤ 1 at hWtDotLeOne
  generalize (fun i => D^[i] μ') = m at *
  have hSumFixed : ∀ v, w v ⬝ᵥ ∑ i ∈ Finset.range ε, m i = v ⬝ᵥ ∑ i ∈ Finset.range ε, m i := fun v => by
    conv_lhs => rw [← sum_range_shift_of_end_eq_start m hIterateEq]
    simp only [dotProduct_sum, m1]
  obtain ⟨t, s1, s2, k₀, hKZeroSpec, hFrame, -⟩ := exists_torus_lift_decomposition E hBoundOne (w := w) (by
    rwa [r, Matrix.map_mul, map_tau_map_iota, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one E.ι hDecomp)] at hw) γ hν k1_2 hθ m1 hIterateEq hWtDotLeOne (fun i f => hChiSpec _ hSumFixed i f.2) hp
  obtain ⟨hSplitLeft, hSplitMid, hSplitRight⟩ := inv_mem_and_mul_inv_eq_one hTagged2 s1
  have hCodeBitZero : IwasawaForm H (hPrimeCase Λ χ) E.W.toSubring E.ϖ (g⁻¹ * b * g * t⁻¹) 0 := add_neg_cancel (m 0) ▸ t1.mul (IwasawaForm.inv2 hTagged2 (by
    have := ((IwasawaForm.G hFrame).mul20 (.scale2 (ϖ := E.ϖ) (m 0))).mul_tag_zero_right (.G (inv_mem_and_mul_inv_eq_one hTagged2 hKZeroSpec).1)
    rwa [mul_assoc _ (H.scale2 (-m 0) _), tensorPow_neg_mul, mul_one, mul_assoc, (inv_mem_and_mul_inv_eq_one hTagged2 hKZeroSpec).2.1, mul_one] at this) hSplitMid)
  have f1 : θ⁻¹ * (g⁻¹ * b * g * t⁻¹).map E.ι * θ * torusElement2 H (unitPowProd E m) = θ⁻¹ * g⁻¹.map E.ι * b.map E.ι * ϱ := by
    rw [hConjMap, mul_assoc _ θ, ← mul_one (θ * _), ← hBoundTwo, ← mul_assoc (θ * _), ← s2, ← mul_assoc, mul_assoc θ⁻¹, ← Matrix.map_mul,
      mul_assoc _ t⁻¹, hSplitRight, mul_one]
  generalize g⁻¹ * b * g * t⁻¹ = y at hCodeBitZero f1
  obtain ⟨η, u, u1, hEtaSpec⟩ := torus_eq_integral_mul_coweight φ d
  have hTauLift := etaOfScale hGammaInput φ (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (zeta_mem_units E) (hLt2 E) e (map_tau_map_iota E b) a'.1 hw u1 hEtaSpec
  have hSLift := etaOfScale hGammaInput φ (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (frobenius_map_v E) e ((smallCols E b).symm.trans (by rw [bs])) a.1 hw' u1 hEtaSpec
  obtain ⟨u', hUMemT, u4⟩ : ∃ u' ∈ T H E.O.toSubring, θ⁻¹ * y.map E.ι * θ = u' * H.scale2 (η - ∑ i ∈ Finset.range ε, m i) E.v := by
    refine ⟨_, mul_mem u1 (mem_torus_iff.2 ⟨fun s => (∏ i ∈ Finset.range ε, (-E.ζ ^ i) ^ m i s)⁻¹, fun s => inv_mem (prod_mem fun i _ =>
      zpow_mem (show -E.ζ ^ i ∈ E.O.toSubring.toSubmonoid.units from ⟨E.O.toSubring.neg_mem (pow_mem (zeta_mem_units E) i).1,
        E.O.toSubring.neg_mem (pow_mem (zeta_mem_units E) i).2⟩) _), rfl⟩),
      (IsUnit.of_mul_eq_one _ (torusElement_mul_inv (H := H) (unitPowProd E m))).mul_right_cancel ?_⟩
    rw [f1, hEtaSpec, tensorPow_eq_torusElt, tensorPow_eq_torusElt, mul_assoc, mul_assoc, torusElement_mul, torusElement_mul]
    refine congrArg (u * torusElement2 H ·) (funext fun s => ?_)
    simp only [Pi.mul_apply, unitPowProd, traceOrthogonalCenter, ← neg_mul, mul_zpow, Finset.prod_mul_distrib, Pi.sub_apply, Finset.sum_apply]
    rw [mul_left_comm (E.v ^ _), inv_mul_cancel_left, show ∏ i ∈ Finset.range ε, E.v ^ m i s = E.v ^ ∑ i ∈ Finset.range ε, m i s by
      induction Finset.range ε using Finset.cons_induction <;> simp [*, _root_.zpow_add], ← _root_.zpow_add, sub_add_cancel]
  obtain rfl : η = ∑ i ∈ Finset.range ε, m i := sub_eq_zero.1 (coroot_span_eq_zero_of_orthogonal (Λ := hPrimeCase Λ χ) σ (sub_zero (η - _) ▸ coweight_diff_mem_coroot_span φ hGammaInput
    ((IwasawaForm.G (SecondAuxIndex.T_le_G hUMemT)).mul20 (.scale2 _)) (u4 ▸ IwasawaForm.powAct φ hRightData hThetaMem hBoundOne (hCodeBitZero.map E.ι hTagged2.two fun a => (E.int a).2).change_uniformizer))
      fun i f => hChiSpec _ (fun v => by rw [dotProduct_sub, dotProduct_sub]; exact congrArg₂ _ (hTauLift v) (hSumFixed v)) i f.2)
  rw [sub_self, coweight_zero_eq_one, mul_one] at u4
  have le : ∀ i, H.wt i ∈ hPrimeCase Λ χ → H.wt i ∈ hPrimeCase Λ (∑ i ∈ Finset.range ε, m i) := fun i f => mem_kernel_lattice_iff.2 ⟨f.1, hChiSpec _ hSumFixed i f.2⟩
  have n1 := lv a hw' hSLift
  have f2 : (g⁻¹ * g.map E.σ).map E.ι = θ * (θ⁻¹ * g⁻¹.map E.ι * ϱ.map E.s) * θ⁻¹.map E.s := by
    simp only [r, Matrix.map_mul, smallCols, mul_assoc, mul_mul_cancel_left hBoundOne, map_mul_eq_one_of_mul_eq_one E.s hBoundOne, mul_one]
  obtain ⟨k2, hLower8, hPowEq19⟩ := inv_mem_and_mul_inv_eq_one hRightData k1_2
  obtain ⟨j, hFirstCond, hSum8, hStep53⟩ := exists_integral_conj_of_lang E γ la hν ((codeBit_zero_of_fixes_uniformizer γ ψ (E.σ : K →+* K) (sigma_mem E) (sigma_map_uniformizer E) hgMem (mem_of_map_mem (degreeFactor_restrict E γ) E.ι (f2.symm ▸
    mul_mem (mul_mem (G_mono_lattice hThetaMem le) (mem_G_of_le le_top n1)) (G_map (E.s : F →+* F) hRightData.two (fun _ _ => trivial) (G_mono_lattice hBoundZero le))))).mul20
      ((hCodeBitZero.mono le).map (E.σ : K →+* K) hTagged2.two (sigma_mem E)).change_uniformizer) (by
    convert G_mem_entrywise hGammaInput (mul_mem (mul_mem (G_mono_lattice k1_2 le) n1) (G_map (E.s : F →+* F) hRightData.two (fun a => (E.iso a).1.2)
      (mul_mem (SecondAuxIndex.T_le_G hUMemT) (G_mono_lattice k2 le)))) using 1
    rw [RingHom.coe_coe, RingHom.coe_coe, slotDegree_eq_head_add, Matrix.map_mul, f2, smallCols, ← u4, mul_assoc _ θ k⁻¹,
      show θ * k⁻¹ = H.scale2 ν E.v by rw [hθ, mul_assoc, hLower8, mul_one], show k = H.scale2 (-ν) E.v * θ by rw [hθ, mul_mul_cancel_left (tensorPow_neg_mul _ _)]]
    simp only [Matrix.map_mul, tensorPow_map_s, mul_assoc])
  obtain ⟨hFixed53, hMemConj, hRightThird⟩ := inv_mem_and_mul_inv_eq_one hRightData hSum8
  have hConjCancel : g⁻¹ * (g * y * g⁻¹) * g = y := by rw [mul_assoc g, mul_mul_cancel_left hDecomp, mul_assoc, hDecomp, mul_one]
  refine ⟨_, mul_mem hgMem (G_mono inf_le_left hFirstCond), ν, hν, ⟨_, mul_mem hFixed53 (G_mono_lattice k1_2 le), ?_⟩, g * y * g⁻¹, ?_,
    by rw [hConjMap, hConjCancel, u4]; exact hUMemT, by rw [hConjMap, hConjCancel, f1]⟩
  · rw [r, hθ, Matrix.map_mul, mul_assoc, ← mul_assoc (j.map _), ← mul_mul_cancel_left (tensorPow_mul_neg ν E.v) (j.map E.ι * _), ← mul_assoc (H.scale2 (-ν) _),
      ← slotDegree_eq_head_add, mul_assoc, mul_mul_cancel_left hMemConj]
  · convert G_mono inf_le_left hStep53 using 1
    simp only [Matrix.mul_inv_rev, mul_assoc, mul_mul_cancel_left hDecomp, Matrix.map_mul, RingHom.coe_coe]
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
