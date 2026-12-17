/- Reading edition
Decomposes period maps, symplectic pairings and lattice membership into blocks, proves
preservation of the period matrix condition and constructs blockwise rational
endomorphisms.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces
import P.AdditionalResults.T.ThetaSeriesBasicIdentities

namespace Jacobian2

open AbelianVarietyArithmetic Torsion5 Transcendence.K Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def blockProj (i : ι) : RatCharSpace (Σ i, n i) →ₗ[ℚ] RatCharSpace (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def ratCharOfBlocks (a : ∀ i, RatCharSpace (n i)) : RatCharSpace (Σ i, n i) := (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def vectorBlock2 {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def pairBlock {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) : (n i → R) × (n i → R) :=
  (vectorBlock2 a.1 i, vectorBlock2 a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem dotProduct_eq_sum_blocks {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, vectorBlock2 x i ⬝ᵥ vectorBlock2 y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem vectorBlock_blockDiagonal_mulVec {R : Type} [CommRing R] (A : ∀ i, Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    vectorBlock2 (blockDiagonal' A *ᵥ x) i = A i *ᵥ vectorBlock2 x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [dotProduct_eq_sum_blocks, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem periodMap_blockDiagonal_block (a : V (Σ i, n i)) (i) :
    vectorBlock2 (remaining_condition (blockDiagonal' Ω) a) i = remaining_condition (Ω i) (pairBlock a i) :=
  congrArg (· + hcLe2 (vectorBlock2 a.2 i)) (vectorBlock_blockDiagonal_mulVec Ω (hcLe2 a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem siegel_blockDiagonal (h : ∀ i, CellAssignment (Ω i)) : CellAssignment (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, dotProduct_eq_sum_blocks]
  simp only [vectorBlock_blockDiagonal_mulVec]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem character_sum_eq_product {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ} {E : ℚ → k}
    {θ : RatCharSpace m → k} (h : AbstractTheta r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem ratChar_block_decomposition (a b : RatCharSpace (Σ i, n i)) (x : ∀ i, RatCharSpace (n i)) : (∀ i, blockProj i (ratCharOfBlocks x) = x i) ∧
    (ratCharOfBlocks fun i => blockProj i a) = a ∧ hyPolar a b = ∑ i, hyPolar (blockProj i a) (blockProj i b) ∧
      (a ∈ Torsion5.intLattice _ ↔ ∀ i, blockProj i a ∈ Torsion5.intLattice _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [hyPolar, dotProduct_eq_sum_blocks, ← Finset.sum_sub_distrib]
    rfl
  · simp only [Torsion5.intLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem ratSymp_eq_sum_blocks (a b : RatCharSpace (Σ i, n i)) : hyPolar a b = ∑ i, hyPolar (blockProj i a) (blockProj i b) :=
  (ratChar_block_decomposition a b 0).2.2.1

theorem mem_intLattice_iff_blocks {a : RatCharSpace (Σ i, n i)} : a ∈ Torsion5.intLattice _ ↔ ∀ i, blockProj i a ∈ Torsion5.intLattice _ :=
  (ratChar_block_decomposition a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem eq_of_blocks_eq {a b : RatCharSpace (Σ i, n i)} (h : ∀ i, blockProj i a = blockProj i b) : a = b :=
  congrArg ratCharOfBlocks (funext h)

def blockEndomorphism (U : ∀ i, RatCharSpace (n i) →ₗ[ℚ] RatCharSpace (n i)) : RatCharSpace (Σ i, n i) →ₗ[ℚ] RatCharSpace (Σ i, n i) where
  toFun a := ratCharOfBlocks fun i => U i (blockProj i a)
  map_add' a b := eq_of_blocks_eq fun i => by rw [map_add]; exact (U i ∘ₗ blockProj i).map_add a b
  map_smul' c a := eq_of_blocks_eq fun i => by rw [map_smul]; exact (U i ∘ₗ blockProj i).map_smul c a

noncomputable def rationalPeriodHom {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    RatCharSpace m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => remaining_condition Ω (withTensor a)) fun a b => by
    rw [← periodMap_add]
    congr 1
    ext <;> simp [withTensor]

end Jacobian2
