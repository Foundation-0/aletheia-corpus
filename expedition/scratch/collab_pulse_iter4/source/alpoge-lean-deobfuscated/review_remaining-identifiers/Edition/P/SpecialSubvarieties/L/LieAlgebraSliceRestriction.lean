/- Reading edition
Restricts a Lie subalgebra on block matrices to its single-block slice and shows
membership, orbit, normality and conjugacy conditions transfer between the slice and the
full block algebra.
-/

import P.SpecialSubvarieties.B.BlockDiagonalSiegelEmbedding
import P.AdditionalResults.S.SiegelActionSpecialSetCounting

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.U.SliceLieAlgebra
open Siegel2 Matrix GrowthBounds.U.BlockDiagonalCompat GrowthBounds.Polynomial5 Module Function
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def sliceSubalgebra (𝔥 : Lie (j * g)) (i : Fin j) : Lie g where
  carrier := {A | φ ℚ (Pi.single i A) ∈ 𝔥}
  add_mem' a b := by rw [Set.mem_setOf_eq, Pi.single_add, map_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, Pi.single_zero, map_zero]; exact zero_mem _
  smul_mem' c A a := by rw [Set.mem_setOf_eq, Pi.single_smul, map_smul]; exact 𝔥.smul_mem c a
  lie_mem' {A B} a b := by
    show φ ℚ (Pi.single i (A * B - B * A)) ∈ 𝔥
    rw [Pi.single_sub, Pi.single_mul, Pi.single_mul, map_sub, map_mul, map_mul]
    exact 𝔥.lie_mem a b
variable {𝔥 : Lie (j * g)} {i : Fin j}
theorem block_single_map {R R' : Type} [CommRing R] [CommRing R'] (f : R → R') (h : f 0 = 0) (A : MatrixFamily g R) :
    (φ R (Pi.single i A)).map f = φ R' (Pi.single i (A.map f)) := (map_blockDiagonal _ _ h _).trans (congrArg _ (funext fun k =>
  Pi.apply_single (fun _ (A : MatrixFamily g R) => A.map f) (fun _ => Matrix.map_zero _ h) i A k))
theorem mem_real_span_slice_iff (Y : MatrixFamily g ℝ) : Y ∈ project2 (sliceSubalgebra 𝔥 i) ↔ φ ℝ (Pi.single i Y) ∈ project2 𝔥 := by
  simp only [mem_reduceInteger_iff]
  exact forall_congr' fun l => by rw [block_single_map _ (map_zero l)]; rfl
theorem slice_condition_of_block {q : Fin j → CoordinateFamily g} (hq : ∀ k, q k ∈ siegelProof g) (h : TorsionMatrixCompatibility 𝔥 (shiftedVertexProduct q)) : TorsionMatrixCompatibility (sliceSubalgebra 𝔥 i) (q i) := by
  refine ⟨hq i, fun A hA => by simpa using (block_infinitesimally_symplectic_iff _).1 (h.2.1 _ hA) i, fun A hA => (mem_real_span_slice_iff _).2 ?_⟩
  have := h.2.2 _ hA
  rw [block_real_part_eq hq, toR, block_single_map _ Rat.cast_zero, ← map_mul, ← map_mul, ← map_sub, ← Pi.single_mul_right,
    ← Pi.single_mul_left, ← Pi.single_sub] at this
  exact this
theorem update_mem_upperHalf {p : Fin j → CoordinateFamily g} (hp : ∀ k, p k ∈ siegelProof g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (k) : update p i τ k ∈ siegelProof g := by
  rw [update_apply]; split_ifs; exacts [h, hp k]
theorem mem_orbit_slice_iff {p : Fin j → CoordinateFamily g} (hp : ∀ k, p k ∈ siegelProof g) {τ τ' : CoordinateFamily g} (h : τ ∈ siegelProof g) (h' : τ' ∈ siegelProof g) :
    τ' ∈ lieLocus (sliceSubalgebra 𝔥 i) τ ↔ shiftedVertexProduct (update p i τ') ∈ lieLocus 𝔥 (shiftedVertexProduct (update p i τ)) := by
  have e : hcLe2 (shiftedVertexProduct (update p i τ')) - hcLe2 (shiftedVertexProduct (update p i τ)) = φ ℝ (Pi.single i (hcLe2 τ' - hcLe2 τ)) := by
    rw [block_real_part_eq (update_mem_upperHalf hp h), block_real_part_eq (update_mem_upperHalf hp h'), ← map_sub]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]
  exact ⟨fun a => ⟨blockDiagonal_mem_upperHalf (update_mem_upperHalf hp h'), e ▸ (mem_real_span_slice_iff _).1 a.2⟩, fun a => ⟨h', (mem_real_span_slice_iff _).2 (e ▸ a.2)⟩⟩
theorem slice_conjugate_compat (hGram3 : GramDeterminantBounds) (δ : Fin j → SubFamily g) {hPrime7 : Lie (j * g)} (h : HasBoundedDuplicationModel (intToRat (blockSymplectic δ).1) 𝔥 hPrime7) :
    HasBoundedDuplicationModel (intToRat (δ i).1) (sliceSubalgebra 𝔥 i) (sliceSubalgebra hPrime7 i) := fun A => (h _).trans (by
  rw [show intToRat (blockSymplectic δ).1 = φ ℚ fun k => intToRat (δ k).1 from map_blockDiagonal _ _ Int.cast_zero _,
    inv_blockDiagonal _ fun k => SymplecticGroup.symplectic_det ((hGram3 g).2.1 (δ k)).1, ← map_mul, ← map_mul, ← Pi.single_mul_right,
    ← Pi.single_mul_left]
  rfl)
theorem subset_of_countable_closed_cover (f : IsTrivialOn) {M : ℕ} {𝒯} (hl : GradingRep g M 𝒯) {V : Set (CoordinateFamily g)} (hV : Sub M V) {ι : Type} [Countable ι]
    (Z : ι → Set (CoordinateFamily g)) (hDataZ : ∀ a, Closed2 (thetaForms M) (Z a)) (h : ∀ τ ∈ V, ∃ a, τ ∈ Z a) : ∃ a, V ⊆ Z a := by
  by_contra! n
  have : ∀ a, ∃ (k : ℕ) (P : MvPolynomial (LayeredIndex g M) ℂ), P.IsHomogeneous k ∧ (∀ τ ∈ Z a, MvPolynomial.eval (thetaConstantAtLevel M τ) P = 0) ∧
      ∃ τ ∈ V, MvPolynomial.eval (thetaConstantAtLevel M τ) P ≠ 0 := fun a => by
    obtain ⟨T, t, e⟩ := hDataZ a
    obtain ⟨τ, a1, a2⟩ := Set.not_subset.1 (n a)
    obtain ⟨T', -, e'⟩ := hV.1
    by_contra! H
    refine a2 (e ▸ ⟨(e'.subset a1).1, fun F hF => ?_⟩)
    obtain ⟨k, P, p1, -, rfl⟩ := t hF
    exact H k P p1 (fun x hx => (e.subset hx).2 _ hF) τ a1
  choose k P p1 p2 hStep16 using this
  obtain ⟨q, hQCondition, hQSpec⟩ := (f.binaryTag _ _ _ _ _ (f.bounded8 g M 𝒯 hl)).1 V _ hV
    (Set.countable_range fun x : ι × (LayeredIndex g M →₀ ℕ) => (P x.1).coeff x.2)
  obtain ⟨a, ha⟩ := h q hQCondition
  obtain ⟨τ, t1, t2⟩ := hStep16 a
  exact t2 ((hQSpec t1).2 _ ⟨k a, P a, p1 a, fun m => ⟨(a, m), rfl⟩, rfl⟩ (p2 a q ha))

theorem low (f : IsTrivialOn) (hLocalUnif4 : LocalUniformization) (alg : LieDomainAlgebraicityAndIrreducibility) : DuplicationModelHeightLowerBound := by
  intro g j M V p k hl hV hp hk h
  have hVSubset : V ⊆ siegelProof g := fun τ hτ => let ⟨_, _, e⟩ := hV.1; (e.subset hτ).1
  have hs : ∀ i, p i ∈ siegelProof g := fun i => hVSubset (hp i)
  have hGram3 := f.hLTwo
  have ad : ∀ {G : ℕ} {x : CoordinateFamily G}, x ∈ siegelProof G → IsAdmissibleExtension (partner x) x := fun hx => ((hLocalUnif4 _).2.2.2.2 _ hx).1
  have hPredicateImp : ∀ {G : ℕ} {x : CoordinateFamily G} {𝔪}, IsAdmissibleExtension 𝔪 x → TorsionMatrixCompatibility 𝔪 x := fun hx => ((f.hStabilizer _ _).2.1 _ hx).1
  have hBoxCoordLower : ∀ i, k ≤ hFinMod (sliceSubalgebra (partner (shiftedVertexProduct p)) i) (p i) := fun i => by
    choose 𝔪 hMem70 using fun γ : SubFamily (j * g) => (f.hRouting2 _ _ ((hGram3 _).2.1 γ).1).1 (partner (shiftedVertexProduct p))
    let Y : SubFamily (j * g) → CoordinateFamily g → Prop := fun γ τ => τ ∈ siegelProof g ∧ IsAdmissibleExtension (𝔪 γ) (shiftedVertexProduct (update p i τ)) ∧
      hFinMod (𝔪 γ) (shiftedVertexProduct (update p i τ)) = sd (shiftedVertexProduct p)
    have hYImp : ∀ γ τ, Y γ τ → TorsionMatrixCompatibility (sliceSubalgebra (𝔪 γ) i) τ := fun γ τ y => by
      simpa using slice_condition_of_block (i := i) (update_mem_upperHalf hs y.1) (hPredicateImp y.2.1)
    haveI : Countable (MatrixFamily (j * g) ℤ) := inferInstanceAs (Countable (SymplecticIndex (j * g) → SymplecticIndex (j * g) → ℤ))
    obtain ⟨⟨γ, hγ⟩, c⟩ := subset_of_countable_closed_cover f hl.1 hV (fun a : {γ // ∃ τ, Y γ τ} => orbitSet (diagonal_equalizer_stable g M) (lieLocus (sliceSubalgebra (𝔪 a.1) i) a.2.choose))
      (fun a => ((alg g M _ hl.1).1 _ _ (hYImp _ _ a.2.choose_spec)).1.1) fun τ hτ => by
        obtain ⟨γ, -, x, hx, e⟩ := h (update p i τ) fun l => by rw [update_apply]; split_ifs; exacts [hτ, hp l]
        obtain ⟨n0, d, -, a, -⟩ := (f.hStabilizer _ _).2.1 _ (ad (blockDiagonal_mem_upperHalf hs))
        obtain ⟨-, -, hXCondition, -, hXBound⟩ := ((f.hRouting2 _ _ ((hGram3 _).2.1 γ).1).2.2 _ _ (hMem70 γ)).2.2 x hx.1
        rw [← (hGram3 _).1, ← e] at hXCondition hXBound
        have y : Y γ τ := ⟨hVSubset hτ, hXCondition ((a x).1 hx), hXBound.trans ((f.domain_spec _ _ _ n0).2.1 x (d ▸ hx)).2.2⟩
        have y' := (⟨τ, y⟩ : ∃ τ, Y γ τ).choose_spec
        exact ⟨⟨γ, τ, y⟩, 1, one_mem _, τ, (mem_orbit_slice_iff hs y'.1 y.1).2 ⟨y.2.1.1, sub_mem y.2.1.2.2 y'.2.1.2.2⟩,
          (arithmetic_action_one3 hGram3 τ).symm⟩
    have y := hγ.choose_spec
    dsimp only at c
    generalize hγ.choose = τ₁ at c y
    obtain ⟨δ, -, τ₂, t, e⟩ := c (hp i)
    have k₁ := (hk _ _ (hYImp γ τ₁ y) c).trans_eq ((f.domain_spec _ _ _ (hYImp γ τ₁ y)).2.1 τ₂ t).2.2.symm
    have w := (mem_orbit_slice_iff hs y.1 t.1).1 t
    obtain ⟨n₂, -, m₂⟩ := (f.domain_spec _ _ _ (hPredicateImp y.2.1)).2.1 _ w
    have hUpdateCancel : rationalSymplecticAction (intToRat (blockSymplectic (update 1 i δ)).1) (shiftedVertexProduct (update p i τ₂)) = shiftedVertexProduct p := by
      rw [← (hGram3 _).1, action_blockDiagonal hGram3 _ (update_mem_upperHalf hs t.1)]
      refine congrArg _ (funext fun l => ?_)
      by_cases hl : l = i
      · rw [hl, update_self, update_self, e]
      · rw [update_of_ne hl, update_of_ne hl]; exact arithmetic_action_one3 hGram3 _
    obtain ⟨c₁, c₂, -⟩ := (f.hRouting2 _ _ ((hGram3 _).2.1 (blockSymplectic (update 1 i δ))).1).2.1 _ w.1
    rw [hUpdateCancel] at c₁ c₂
    have le : partner (shiftedVertexProduct (update p i τ₂)) ≤ 𝔪 γ := sInf_le (by simpa using add_mem w.2 y.2.1.2.2)
    have r := ((f.domain_spec _ _ _ n₂).2.2.2.1 _ (hPredicateImp (ad w.1))).1.1 ((((f.domain_spec _ _ _ (hPredicateImp (ad w.1))).2.2.2.1 _ n₂).2
      fun x hx => ⟨hx.1, reduceInteger_mono le hx.2⟩).2 (m₂.trans (y.2.2.trans c₂)).le).ge
    have c₃ := slice_conjugate_compat (i := i) hGram3 _ c₁
    rw [update_self] at c₃
    have m₃ := (((f.hRouting2 _ _ ((hGram3 _).2.1 δ).1).2.2 _ _ c₃).2.2 τ₂ t.1).2.2.2.2
    rw [← (hGram3 _).1, ← e] at m₃
    rw [m₃]
    refine k₁.trans (Nat.div_le_div_right (Submodule.finrank_mono fun X hX => ⟨(mem_real_span_slice_iff _).2 (r ⟨(mem_real_span_slice_iff _).1 hX.1,
      (block_mem_tangent_iff (update_mem_upperHalf hs t.1) _).2 fun l => ?_⟩), hX.2⟩))
    by_cases hl : l = i
    · rw [hl, update_self, Pi.single_eq_same]; exact hX.2
    · rw [Pi.single_eq_of_ne hl]; exact zero_mem _
  have h₁ : ∑ i, finrank ℝ ↥(project2 (sliceSubalgebra (partner (shiftedVertexProduct p)) i) ⊓ anticommutingSubmodule (p i)) ≤ finrank ℝ ↥(project2 (partner (shiftedVertexProduct p)) ⊓ anticommutingSubmodule (shiftedVertexProduct p)) := by
    rw [← finrank_pi_fintype]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ ((φ ℝ).toLinearMap.comp
      (LinearMap.pi fun i => (Submodule.subtype _).comp (LinearMap.proj i))) fun X => ⟨?_, (block_mem_tangent_iff hs _).2 fun i => (X i).2.2⟩)
      fun X Z e => funext fun i => Subtype.ext (congrFun (blockMatrix_injective _ (congrArg Subtype.val e)) i)
    show φ ℝ (fun i => (X i).1) ∈ project2 (partner (shiftedVertexProduct p))
    rw [← Finset.univ_sum_single fun i => (X i).1, map_sum]
    exact sum_mem fun i _ => (mem_real_span_slice_iff _).1 (X i).2.1
  have h₂ := Finset.card_nsmul_le_sum Finset.univ _ (k * 2) fun i _ => (Nat.le_div_iff_mul_le two_pos).1 (hBoxCoordLower i)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h₂
  exact (Nat.le_div_iff_mul_le two_pos).2 (h₂.trans h₁)
theorem lowerBound_of_routing (f : IsTrivialOn) (hLocalUnif4 : LocalUniformization) (alg : LieDomainAlgebraicityAndIrreducibility) : DuplicationFromBlock := fun _ => low f hLocalUnif4 alg

end GrowthBounds.U.SliceLieAlgebra
