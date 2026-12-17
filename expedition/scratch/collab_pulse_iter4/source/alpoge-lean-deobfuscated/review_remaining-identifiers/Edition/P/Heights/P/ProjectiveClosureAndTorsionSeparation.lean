/- Reading edition
Shows that proportional coordinates preserve homogeneous vanishing tests and uses equality
of bounded degree closures to force a prime torsion translate to vanish under additional
hypotheses.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.A.AutomorphismDataAndFieldDegreeBounds
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.IsMollifier
open Module Matrix Set
variable {ι T D Y : Type} {u v w : ι → Q}

theorem proportional_symm2 (h : NonzeroScalarProportional u v) : NonzeroScalarProportional v u := h.elim fun c p => ⟨c⁻¹, inv_ne_zero p.1, by rw [p.2, inv_smul_smul₀ p.1]⟩
theorem proportional_trans2 (h : NonzeroScalarProportional u v) (h' : NonzeroScalarProportional v w) : NonzeroScalarProportional u w := by
  obtain ⟨c, p, rfl⟩ := h
  obtain ⟨c', q, rfl⟩ := h'
  exact ⟨c * c', mul_ne_zero p q, smul_smul _ _ _⟩
theorem proportional_map_ringEquiv (s : Q ≃+* Q) (h : NonzeroScalarProportional u v) : NonzeroScalarProportional (s ∘ u) (s ∘ v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨s c, (map_ne_zero s).2 p, funext fun i => map_mul s c (v i)⟩
theorem proportional_tensor_left (h : NonzeroScalarProportional u v) : NonzeroScalarProportional (toTensor2 w u) (toTensor2 w v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨c, p, funext fun i => mul_left_comm (w i.1) c (v i.2)⟩
theorem ratio_eq_of_proportional_images {s s' : Q ≃+* Q} (h : NonzeroScalarProportional (s ∘ u) (s' ∘ u)) (i o : ι) : s (u i / u o) = s' (u i / u o) := by
  obtain ⟨c, p, e⟩ := h
  have e' : ∀ j, s (u j) = c * s' (u j) := congrFun e
  rw [map_div₀, map_div₀, e', e', mul_div_mul_left _ _ p]
variable [Fintype ι]
theorem homogeneous_zero_iff_proportional2 (h : NonzeroScalarProportional u v) (n : ℕ) (p : HomogeneousFormCoeffs n ι) : p ⬝ᵥ tensorPower n u = 0 ↔ p ⬝ᵥ tensorPower n v = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  have e : tensorPower n (c • v) = c ^ n • tensorPower n v := funext fun j => by
    simp only [tensorPower, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, dotProduct_smul, smul_eq_zero, or_iff_right (pow_ne_zero n c0)]
theorem degree_closure_eq_preimage {y y' : Y → ι → Q} (φ : Y → Y) (h : ∀ z, NonzeroScalarProportional (y' z) (y (φ z))) (n : ℕ) (A : Set Y) : degreeClosure n y' A = φ ⁻¹' degreeClosure n y (φ '' A) :=
  Set.ext fun z => forall_congr' fun p => imp_congr ((forall₂_congr fun a _ => homogeneous_zero_iff_proportional2 (h a) n p).trans
    (forall_mem_image (p := fun a => p ⬝ᵥ tensorPower n (y a) = 0)).symm) (homogeneous_zero_iff_proportional2 (h z) n p)
theorem exists_conjugate_tensor_pullback (s : Q ≃+* Q) (w : ι → Q) (n : ℕ) (p : HomogeneousFormCoeffs n (ι × ι)) : ∃ p' : HomogeneousFormCoeffs n ι, ∀ u, p ⬝ᵥ tensorPower n (toTensor2 w (s ∘ u)) = s (p' ⬝ᵥ tensorPower n u) := by
  classical
  refine ⟨∑ j, Pi.single (Prod.snd ∘ j) (s.symm (p j * tensorPower n w (Prod.fst ∘ j))), fun u => ?_⟩
  rw [sum_dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_dotProduct, map_mul, s.apply_symm_apply]
  simp only [tensorPower, toTensor2, map_prod, Finset.prod_mul_distrib, Function.comp_apply, mul_assoc]

variable [AddCommGroup T] [AddCommGroup D] {k : GroundField} {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T}

theorem one2 (consequence_of_local_separation : PrimeTorsionVanishingByClosure) (is_galois_of_algebraic_alg_closed : GaloisActionOnDomainPoints) (M : ProjectiveHeightData k R β x ξ τ) (x0 : ∀ a, x a ≠ 0) {s : Q ≃+* Q} {Z l : ℕ} {S : Set T} {t U : ℝ} (hBlockSpec2 : ClosedSubgroupAndTorsionBounds x R)
    (hDataZ : finrank ℚ k + 1 ≤ Z) (hBlock9 : IsHeightControlled k x S t U) (hCorresponds3 : ∀ a ∈ AddSubgroup.closure S, Corresponds k (x a)) (hThetaChar : thetaChar k s (U / Z)) (pl : l.Prime) {b : T} (hb : l • b = 0)
    (hU : ((Z * l ^ (R + 1) : ℕ) : ℝ) ^ slotDegree 4 R * (t + 1) ≤ U) (h : ∀ n ≤ (Z * l ^ (R + 1)) ^ slotDegree 3 R,
      degreeClosure n (hGram x s) (degree4 (AddSubgroup.closure S) b) = degreeClosure n (hGram x s) (degree4 (AddSubgroup.closure S) 0)) : b = 0 := by
  classical
  have := M.fd
  have : NeZero l := ⟨pl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Q l
  obtain ⟨P, hP, H⟩ := hThetaChar
  choose! a σ h1 h2 h3 using H
  choose ρ hρ using is_galois_of_algebraic_alg_closed ι T D k R β x ξ τ M
  obtain ⟨C, c1, c2⟩ : ∃ C : Finset (T × Q), C.card ≤ l ^ (R + 1) ∧ ∀ (c : T) (γ : Q ≃+* Q), l • c = 0 → (c, γ ζ) ∈ C := by
    have e := hBlockSpec2.2 l pl.pos
    have f := finite_of_encard_le_coe e
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at e
    refine ⟨f.toFinset ×ˢ (Polynomial.nthRoots l (1 : Q)).toFinset, ?_, fun c γ z => Finset.mem_product.2 ⟨f.mem_toFinset.2 z,
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots pl.pos).2 (by rw [← map_pow, hζ.pow_eq_one, map_one]))⟩⟩
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul e ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots l 1))
  have ex : ∀ p, ∃ r : T ≃+ T, p ∈ P → ∀ c, NonzeroScalarProportional (σ p ∘ x c) (s ∘ x (r c)) := fun p => by
    by_cases m : p ∈ P
    · refine ⟨ρ ((σ p).trans s.symm) fun z e => by rw [RingEquiv.trans_apply, h3 p m z e, s.symm_apply_apply], fun _ c => proportional_symm2 (proportional_trans2 (proportional_map_ringEquiv s (hρ _ _ c)) ?_)⟩
      exact ⟨1, one_ne_zero, funext fun i => (s.apply_symm_apply _).trans (one_mul _).symm⟩
    · exact ⟨.refl T, fun m' => (m m').elim⟩
  choose r hr using ex
  have hZPos : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
  obtain ⟨q, hq, P', hWidthBound, hPowMem⟩ := exists_fiber_sum_ge_div P C (fun p => ((r p).symm b, σ p ζ)) (fun p => Real.log p) (fun p _ => c2 _ _ (by rw [← map_nsmul, hb, map_zero]))
    (div_pos (one_pos.trans_le hBlock9.2.1) hZPos) c1 hP
  obtain ⟨c, rfl⟩ := (r q).surjective b
  have hc : l • c = 0 := (r q).injective (by rw [map_nsmul, hb, map_zero])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (x0 c)
  obtain ⟨k', hkFiniteExt, hkAddTwo, hLower, hWeightedLe, hDiffMem⟩ := exists_intermediate_field_finrank_le_card (k := k) ((finite_range fun i => x c i / x c o).insert ζ) C (fun γ e => (ρ γ e c, γ ζ))
    (fun γ e => c2 _ _ (by rw [← map_nsmul, hc, map_zero])) fun γ e γ' e' z => forall_mem_insert.2 ⟨congrArg Prod.snd z, forall_mem_range.2 fun i =>
      ratio_eq_of_proportional_images (proportional_trans2 (proportional_symm2 (hρ γ e c)) (by rw [show ρ γ e c = ρ γ' e' c from congrArg Prod.fst z]; exact hρ γ' e' c)) i o⟩
  have fx : ∀ g ∈ AddSubgroup.closure S, r q g = g := fun g m => by
    obtain ⟨y, hyMem, y2⟩ := hCorresponds3 g m
    have e : σ q ∘ y = s ∘ y := funext fun i => h3 q hq _ (hyMem i)
    have e1 := proportional_map_ringEquiv s.symm (proportional_trans2 (proportional_symm2 (hr q hq g)) (proportional_trans2 (e ▸ proportional_map_ringEquiv (σ q) y2) (proportional_symm2 (proportional_map_ringEquiv s y2))))
    have e2 : ∀ z : ι → Q, s.symm ∘ s ∘ z = z := fun z => funext fun i => s.symm_apply_apply _
    rw [e2, e2] at e1
    exact M.inj _ _ e1
  have im : ∀ g, (fun z : T × T => (z.1, r q z.2)) '' degree4 (AddSubgroup.closure S) g = degree4 (AddSubgroup.closure S) (r q g) := fun g =>
    (image_image _ _ _).trans (image_congr fun z m => by rw [map_add, fx z m])
  have l1 : l ≤ l ^ (R + 1) := Nat.le_self_pow (Nat.succ_ne_zero R) l
  rw [consequence_of_local_separation ι T D k R β x ξ τ M k' (σ q) l (Z * l ^ (R + 1)) c ζ S t U hkFiniteExt hLower
    ((add_le_add (hWeightedLe.trans (Nat.mul_le_mul_left _ c1)) l1).trans ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ hDataZ)))
    ⟨hBlock9.1, hBlock9.2.1, fun g m => ⟨(hBlock9.2.2.1 g m).1.imp fun y e => ⟨fun i => hkFiniteExt (e.1 i), e.2⟩, (hBlock9.2.2.1 g m).2⟩, hBlock9.2.2.2⟩ hU
    ⟨P', by rw [Nat.cast_mul, ← div_div]; exact hWidthBound, fun p m => ⟨a p (hPowMem p m).1, σ p, h1 p (hPowMem p m).1, h2 p (hPowMem p m).1, hDiffMem _ _
      (fun z e => (h3 p (hPowMem p m).1 z e).trans (h3 q hq z e).symm) (forall_mem_insert.2 ⟨congrArg Prod.snd (hPowMem p m).2, forall_mem_range.2 fun i =>
        ratio_eq_of_proportional_images (proportional_trans2 (hr p (hPowMem p m).1 c) ?_) i o⟩)⟩⟩ pl hc hζ (hkAddTwo (mem_insert _ _))
    ⟨fun i => x c i / x c o, fun i => hkAddTwo (mem_insert_of_mem _ ⟨i, rfl⟩), x c o, ho, funext fun i => (mul_div_cancel₀ _ ho).symm⟩ fun n e => ?_, map_zero]
  · have e : (r p).symm (r q c) = (r q).symm (r q c) := congrArg Prod.fst (hPowMem p m).2
    rw [(r q).symm_apply_apply, (r p).symm_apply_eq] at e
    rw [← e]
    exact proportional_symm2 (hr q hq c)
  · have f := degree_closure_eq_preimage (y := hGram x s) (y' := hGram x (σ q)) (fun z => (z.1, r q z.2)) (fun z => proportional_tensor_left (hr q hq z.2)) n
    rw [f, f, im, im, map_zero, h n e]

end CanonicalHeights2.P.IsMollifier

open CanonicalHeights2 CanonicalHeights2.P.IsMollifier Set in
theorem CanonicalHeights2.P.nsmul_eq_zero_of_mem_kernel (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (mod : CanonicalHeights2.DefiningMatrixHeightBound) (extended_group_law_consequences : CanonicalHeights2.SubgroupClosureAndRationality) (consequence_of_local_separation : CanonicalHeights2.PrimeTorsionVanishingByClosure) (hLocalBound32 : CanonicalHeights2.TwistedTensorAdditionAndSpans) (degree_closure_realization : CanonicalHeights2.SubgroupClosureProperty) (explicit_cardinality_bound_at_zero : CanonicalHeights2.FiniteDegreeClosureCardBound) (is_galois_of_algebraic_alg_closed : CanonicalHeights2.GaloisActionOnDomainPoints) : CanonicalHeights2.TwistedTorsionFiberOfHeightBounds := by
  intro ι T D _ _ _ k R β x ξ τ M s Z S t U hBlockSpec2 hDataZ hBlock9 hU hThetaChar b hb _
  have := M.fd
  obtain ⟨L, G, E, hEmbed, -⟩ := mod ι T D k R β x ξ τ M
  have hSpanIff := (extended_group_law_consequences ι T x L E.ResidueVector).2 k E.hSupported6
  have hCorresponds3 : ∀ a ∈ AddSubgroup.closure S, Corresponds k (x a) := fun a m => by
    induction m using AddSubgroup.closure_induction with
    | mem a m => exact (hBlock9.2.2.1 a m).1
    | zero => exact hEmbed
    | add a c _ _ p q => exact (hSpanIff a c p q).1
    | neg a _ p => rw [← zero_sub]; exact (hSpanIff 0 a hEmbed p).2
  obtain ⟨L', hLiftSpec⟩ := (hLocalBound32 ι T x L s E.ResidueVector).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (T × T), (Δ : Set (T × T)) = degree4 (AddSubgroup.closure S) 0 :=
    ⟨(AddSubgroup.closure S).map ((AddMonoidHom.id T).prod (.id T)), image_congr fun a _ => Prod.ext rfl (add_zero a).symm⟩
  choose H h1 h2 h3 using fun e => degree_closure_realization (ι × ι) (T × T) (hGram x s) L' Δ e hLiftSpec
  have m0 : ∀ e, (0, b) ∈ H e := fun e => h2 e fun p z => hb _ p fun a m => z a (h1 e (hΔ.ge m))
  have hTwoLeZ : 2 ≤ Z := (Nat.succ_le_succ Module.finrank_pos).trans hDataZ
  have key : ∀ l c, l.Prime → l ≤ (4 * (Z * 2 ^ (R + 1)) ^ slotDegree 3 R + β + 2) ^ 2 ^ Fintype.card ι → l • c = 0 → (0, c) ∈ H ((Z * l ^ (R + 1)) ^ slotDegree 3 R) → c = 0 :=
    fun l c pl le z m => by
      have a1 := slot_degree_growth_bounds.2.1 4 R
      have a2 := slot_degree_growth_bounds.1 4 5 R R (Nat.le_succ 4) le_rfl
      have a3 := slot_degree_growth_bounds.1 3 4 R R (Nat.le_succ 3) le_rfl
      have hTwoLeSlot : 2 ≤ slotDegree 4 R := ((by decide : 2 ≤ 65536).trans (Nat.le_add_left _ R)).trans a1
      have hPowLeSlot : 2 ^ R ≤ slotDegree 5 R := ((Nat.pow_le_pow_left hTwoLeSlot R).trans (Nat.pow_le_pow_right (two_pos.trans_le hTwoLeSlot) ((Nat.le_add_right R _).trans a1))).trans
        (up hTwoLeSlot (slot_degree_growth_bounds.2.2.1 4 R _ le_rfl))
      have hAckBound := pow_mul_pow_le_of_self_pow_le hTwoLeZ M.le.1 (((Nat.add_le_add_left (by decide : 9 ≤ 65536) R).trans a1).trans a2) (a3.trans a2) a2 hPowLeSlot
        (up (hTwoLeSlot.trans a2) (slot_degree_growth_bounds.2.2.1 5 R _ le_rfl)) le
      refine IsMollifier.one2 consequence_of_local_separation is_galois_of_algebraic_alg_closed M E.ResidueVector.ne hBlockSpec2 hDataZ hBlock9 hCorresponds3 hThetaChar pl z (le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg hBlock9.1 zero_le_one)) hU) fun n e => ?_
      · rw [← Nat.cast_pow, ← Nat.cast_pow]
        exact Nat.cast_le.2 hAckBound
      · have f := h3 _ _ m n e
        rw [hΔ, show (· + ((0 : T), c)) '' degree4 (AddSubgroup.closure S) 0 = degree4 (AddSubgroup.closure S) c from
          (image_image _ _ _).trans (image_congr fun a _ => Prod.ext (add_zero a) (congrArg (· + c) (add_zero a)))] at f
        exact f
  have hk : ∀ A : AddSubgroup (T × T), ∃ K : AddSubgroup T, ∀ c, c ∈ K ↔ (0, c) ∈ A := fun A => ⟨A.comap (AddMonoidHom.inr T T), fun _ => Iff.rfl⟩
  generalize slotDegree 3 R = degExp at key
  obtain ⟨K, hK⟩ := hk (H ((Z * 2 ^ (R + 1)) ^ degExp))
  have hSubset : degreeClosure (4 * (Z * 2 ^ (R + 1)) ^ degExp) x K ⊆ K := fun c m => (hK c).2 (h2 _ fun p z => by
    obtain ⟨p', e⟩ := exists_conjugate_tensor_pullback s (x 0) _ p
    exact (e (x c)).trans ((map_eq_zero s).2 (m p' fun a u => (map_eq_zero s).1 ((e (x a)).symm.trans (z (0, a) ((hK a).1 u))))))
  have hPullBound := hBlockSpec2.1 K (fun c m => hSubset (m _)) fun c m z => key 2 c Nat.prime_two
    ((Nat.le_add_left 2 _).trans (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) _)) z ((hK c).1 m)
  by_contra hBNe9
  obtain ⟨l, n, pl, le, z, nz⟩ := exists_prime_order_multiple (explicit_cardinality_bound_at_zero ι T x β _ K E.ResidueVector.ne M.inj M.cut hSubset hPullBound) ((hK b).2 (m0 _)) hBNe9
  refine nz (key l _ pl le z ?_)
  have := nsmul_mem (m0 ((Z * l ^ (R + 1)) ^ degExp)) n
  rwa [Prod.smul_mk, smul_zero] at this
