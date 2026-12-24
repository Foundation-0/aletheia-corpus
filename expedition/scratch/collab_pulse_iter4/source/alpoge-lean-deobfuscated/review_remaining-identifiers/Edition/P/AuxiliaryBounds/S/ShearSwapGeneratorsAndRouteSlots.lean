/- Reading edition
Constructs shear and swap automorphisms in the finitary linear group over ℤ/p^(j+1),
computes their action on basis vectors, and defines pair expansions, indicator weights,
spanned subfamilies and closed growth-matching slot sets.
-/

module

public import P.AuxiliaryBounds.C.CoordinatePairCorrectionModel

import P.PrimeCoordinates.C.CoordinateLinearActionsOnPoints

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (move neg2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (is_move)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.FinsuppEvaluation
export _root_.AuxiliaryTheory.PrimeCoordinates.FinsuppEvaluation (coord_eq_iff)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.FinsuppEvaluation
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (indexElement_disjoint_union rho_renaming_of_finite_support)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

section Frames

omit [Fact p.Prime]

def shearMatrix (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : LinearGroup p j :=
  let t : PrimePowerCoordSpace p j →ₗ[ZMod (p ^ (j + 1))] PrimePowerCoordSpace p j :=
    (Finsupp.lapply a).smulRight (basisVector b) + (Finsupp.lapply c).smulRight (basisVector d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem shearMatrix_apply {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : PrimePowerCoordSpace p j) :
    (shearMatrix p j h).1 x = x + (x a • basisVector b + x c • basisVector d) := rfl

def swapCoords3 (p j a b : ℕ) : LinearGroup p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem swap_coords_basis_vector (a b l : ℕ) : (swapCoords3 p j a b).1 (basisVector l) = basisVector (Equiv.swap a b l) := by
  simp [swapCoords3]

def pairShear (p j i : ℕ) : LinearGroup p j :=
  shearMatrix p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

def shearFromBase (p j i : ℕ) : LinearGroup p j :=
  shearMatrix p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

def swapBasePair (p j i : ℕ) : LinearGroup p j := swapCoords3 p j 0 (2 * i + 2) * swapCoords3 p j 1 (2 * i + 3)

theorem survives_mul (g h : LinearGroup p j) (l : ℕ) : basisImage (g * h) l = g.1 (basisImage h l) := rfl

theorem survives_shear_to_base (i : ℕ) : basisImage (pairShear p j i) (2 * i + 2) = basisVector 0 + basisVector (2 * i + 2) ∧
    basisImage (pairShear p j i) (2 * i + 3) = basisVector 1 + basisVector (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → basisImage (pairShear p j i) l = basisVector l := by
  have a₁ : 2 + 2 * i ≠ 2 * i + 3 := by omega
  have a₂ : 2 * i + 3 ≠ 2 + 2 * i := by omega
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [basisImage, pairShear, shearMatrix_apply, Finsupp.single_apply, a₁, a₂, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

theorem survives_shear_from_base (i : ℕ) :
    basisImage (shearFromBase p j i) 0 = basisVector 0 + basisVector (2 * i + 2) ∧ basisImage (shearFromBase p j i) 1 = basisVector 1 + basisVector (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → basisImage (shearFromBase p j i) l = basisVector l := by
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;> simp [basisImage, shearFromBase, shearMatrix_apply, *]

theorem survives_swapBaseWithPair (i : ℕ) :
    basisImage (swapBasePair p j i) 0 = basisVector (2 * i + 2) ∧ basisImage (swapBasePair p j i) 1 = basisVector (2 * i + 3) ∧
    basisImage (swapBasePair p j i) (2 * i + 2) = basisVector 0 ∧ basisImage (swapBasePair p j i) (2 * i + 3) = basisVector 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → basisImage (swapBasePair p j i) l = basisVector l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp [swapBasePair, survives_mul, swap_coords_basis_vector, Equiv.swap_apply_def, *]

end Frames

theorem rename_even_linear_form (g : LinearGroup p j) (a : PrimePowerCoordSpace p j) : rename2 (rho2 _ evenEmbedding g) (evenForm a) = evenForm (g.1 a) :=
  rho_apply_linear_form evenEmbedding (two_le_prime_pow_succ p j) g a

def pairExpansion (g : LinearGroup p j) (a b : ℕ) : SignedDigitExpansion := ⟨rho2 _ evenEmbedding g, pairDigitIndices p j a b⟩

private theorem rename_pair_input_coord2 (g : LinearGroup p j) (a b : ℕ) :
    rename2 (rho2 _ evenEmbedding g) (pair2 (evenBasisForm p j a) (evenBasisForm p j b)) = pair2 (evenForm (basisImage g a)) (evenForm (basisImage g b)) := by
  simp only [basisImage, ← rename_even_linear_form]; rfl

theorem pair_expansion_is_pair (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) :
    (pairExpansion g a b).Is (pair2 (evenForm (basisImage g a)) (evenForm (basisImage g b))) := by
  simpa [SignedDigitExpansion.move, SignedDigitExpansion.copySupport, pairExpansion, rename_pair_input_coord2] using
    Locality.is_move (generalPosition_pair_evenBasisForm (p := p) (j := j) h).is (rho2 _ evenEmbedding g)

theorem pair_expansion_neg_eq_box_sum (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) :
    (pairExpansion g a b).neg2 W = (coordinateExpansion evenEmbedding g a).neg2 W ⊞₂ (coordinateExpansion evenEmbedding g b).neg2 W := by
  simp only [SignedDigitExpansion.neg2, pairExpansion, coordinateExpansion, pairDigitIndices]
  rw [indexElement_disjoint_union (by simpa [evenDigitIndex_inj (p := p) (j := j)] using h)]
  exact W.actOn_add _ _ _

theorem nondegenerate_pair_evenLinearForm (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) :
    Uniform2 (pair2 (evenForm (basisImage g a)) (evenForm (basisImage g b))) :=
  rename_pair_input_coord2 g a b ▸ (generalPosition_pair_evenBasisForm (p := p) (j := j) h).exists_uniform_multiplier_of_lifts.rename2 (rho2 _ evenEmbedding g)

theorem pair_expansion_neg_shear_to_base (i : ℕ) : (pairExpansion (pairShear p j i) 0 1).neg2 W = jointPairPartition W j (2 * i + 2) (2 * i + 3) := by
  have hAdjacentPair := generalPosition_pair_evenBasisForm (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (pairDigitIndices p j 0 1) (pairDigitIndices p j (2 * i + 2) (2 * i + 3)) :=
    disjoint_pairDigitIndices (by omega)
  have hR : Renaming (rho2 _ evenEmbedding (pairShear p j i)).1
      (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j (2 * i + 2) (2 * i + 3)) := by
    refine (rho_renaming_of_finite_support evenEmbedding (two_le_prime_pow_succ p j) (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl => ?_).mono ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (survives_shear_to_base i).2.2 l (by omega) (by omega)
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [pairDigitIndices, evenDigitIndex]
      · simp only [pairShear, shearMatrix_apply, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [pairDigitIndices, evenDigitIndex]
  simp only [SignedDigitExpansion.neg2, pairExpansion]
  rw [hAdjacentPair.indexElement_eq_box_union hd]
  have hSmulPairUnion : rho2 _ evenEmbedding (pairShear p j i) • indexElement W (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j (2 * i + 2) (2 * i + 3)) =
      indexElement W (pairDigitIndices p j 0 1 ∪ pairDigitIndices p j (2 * i + 2) (2 * i + 3)) :=
    (SignedDigitExpansion.neg_eq_of_agreeOff_eq (B := ⟨_, _⟩) (B' := SignedDigitExpansion.copySupport _) hR.agreeOn_move.2).trans (one_smul _ _)
  rw [show ∀ (g : RenamingGroup) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.actOn_add, hSmulPairUnion,
    smul_partitionElement _ hAdjacentPair.is.compare_of_coordinate_dependence, jointPairPartition, jointPartition]
  congr 2
  rw [rename_pair_input_coord2, (survives_shear_to_base i).1, (survives_shear_to_base i).2.1]
  funext ω
  exact Prod.ext (by simp [linear_form_add]) (by simp [linear_form_add])

theorem shear_to_base_expansion_is_input_var (i : ℕ) : (pairExpansion (pairShear p j i) 0 1).Is (evenBasisPair p j 0 1) := by
  have := pair_expansion_is_pair (pairShear p j i) (a := 0) (b := 1) zero_ne_one
  rwa [(survives_shear_to_base i).2.2 0 (by omega) (by omega), (survives_shear_to_base i).2.2 1 (by omega) (by omega)] at this

theorem coord_eq_iff {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : SampleDomain) :
    coord2 q l x = coord2 q l y ↔ x (digitIndex q l) = y (digitIndex q l) :=
  FinsuppEvaluation.coord_eq_iff hq

theorem pair_expansion_agree_off_of_base_images {g : LinearGroup p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : basisImage g m = basisVector 0)
    (h₁ : basisImage g m' = basisVector 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → basisImage g l = basisVector l) :
    (pairExpansion g 0 1).offBlockPartition = agreeOff (pairDigitIndices p j m m') := by
  obtain ⟨d, hd⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
  set σ := (rho2 _ evenEmbedding g).1.symm
  have hSigmaFixesOutside : ∀ n, (∀ l, evenDigitIndex p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z =>
    congrFun ((rho_renaming_of_supportedOn evenEmbedding (two_le_prime_pow_succ p j) hd).inv2.1 z) ⟨n, fun hm => by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have hBasisImageRelation : ∀ {l l'}, basisImage g l = basisVector l' → ∀ x y : SampleDomain,
      (σ x (evenDigitIndex p j l) = σ y (evenDigitIndex p j l) ↔ x (evenDigitIndex p j l') = y (evenDigitIndex p j l')) := fun {l l'} e x y => by
    rw [← coord_eq_iff (two_le_prime_pow_succ p j), ← coord_eq_iff (two_le_prime_pow_succ p j), ← evenBasisForm_eq_coord, ← evenBasisForm_eq_coord]
    have t := rename_even_linear_form g (basisVector l)
    rw [show g.1 (basisVector l) = basisVector l' from e] at t
    rw [evenBasisForm, evenBasisForm, ← t]; rfl
  have hNotMemPairIndexSet : ∀ {a b n}, (∀ l, evenDigitIndex p j l ≠ n) → n ∉ pairDigitIndices p j a b := fun hn => by
    simp [pairDigitIndices, fun l => (hn l).symm]
  have out : ∀ {a b l}, evenDigitIndex p j l ∉ pairDigitIndices p j a b ↔ l ≠ a ∧ l ≠ b := by simp [pairDigitIndices, evenDigitIndex_inj]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, evenDigitIndex p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl; simpa [pairExpansion, σ, hSigmaFixesOutside n hl] using congrFun e ⟨n, hNotMemPairIndexSet hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | hIdx6
    · exact (hBasisImageRelation h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (hBasisImageRelation h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (hBasisImageRelation (h l hIdx6 l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨hIdx6, l1⟩⟩)
  · obtain ⟨hIdx6, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (hBasisImageRelation h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | lambdaMap2
    · exact (hBasisImageRelation h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (hBasisImageRelation (h l hIdx6 l1 lm lambdaMap2) x y).2 (congrFun e ⟨_, out.2 ⟨lm, lambdaMap2⟩⟩)

omit [Fact p.Prime] in
theorem exists_doubling_element (I : Finset CoordSlot) :
    ∃ m, ∀ i ≥ m, Disjoint (pairDigitIndices p j (2 * i + 2) (2 * i + 3)) I := by
  have hE : ∀ l, evenEmbedding l = 2 * l := fun _ => rfl
  refine ⟨I.sup Prod.snd + 1, fun i hi => Finset.disjoint_left.2 fun n hn hI => ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [pairDigitIndices, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [evenDigitIndex, digitIndex, hE] at h₁ <;> omega

theorem signed_coordinate_sum_single_neg (g : LinearGroup p j) (a : ℕ) (θ : ℝ≥0) :
    weightedBoxSum W evenEmbedding g (Finsupp.single a (-(θ : ℝ))) = θ • (coordinateExpansion evenEmbedding g a).neg2 W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [weightedBoxSum, coneSum]
  · rw [weightedBoxSum, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [coneSum, level2, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

def constantWeight (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem constant_weight_apply (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    constantWeight s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [constantWeight, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem constant_weight_pair {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    constantWeight {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [constantWeight, Finset.sum_pair h]

abbrev SubFamily (g : LinearGroup p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s)

omit [Fact p.Prime] in
theorem subfamily_pair_eq_of_survives_eq {g g' : LinearGroup p j} {a b a' b' : ℕ} (h : basisImage g a = basisImage g' a') (h' : basisImage g b = basisImage g' b') :
    SubFamily g {a, b} = SubFamily g' {a', b'} := by
  simp [SubFamily, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem survives_mem_subFamily (g : LinearGroup p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : basisImage g l ∈ SubFamily g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem subFamily_eq_of_mutual_mem {g g' : LinearGroup p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, basisImage g l ∈ SubFamily g' s')
    (h' : ∀ l ∈ s', basisImage g' l ∈ SubFamily g s) : SubFamily g s = SubFamily g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h' l hl)

def constantWeightGrowthClosure (G : DigitFamily W j) (g : LinearGroup p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | IsEventualGramLift G g (constantWeight s ϱ) x}

theorem constantWeightGrowthClosure.mem_growth_matching_closure {G : DigitFamily W j} {g : LinearGroup p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ constantWeightGrowthClosure G g s ϱ) : x ∈ eventualGramLiftClosure G g :=
  closure_mono (fun y (hy : IsEventualGramLift G g (constantWeight s ϱ) y) => (⟨constantWeight s ϱ, hy⟩ : ∃ β, IsEventualGramLift G g β y)) h

theorem mem_closure_of_eventually_matches_growth {G : DigitFamily W j} {g : LinearGroup p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : IsEventualGramLift G g β x) :
    x ∈ eventualGramLiftClosure G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j} (hG : Good D η l j G)
  {g g' : LinearGroup p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

theorem eventually_matches_growth_of_subfamily_eq (e : SubFamily g s = SubFamily g' s') (hx : IsEventualGramLift G g (constantWeight s ϱ) x) : IsEventualGramLift G g' (constantWeight s' ϱ) x :=
  hx.congr h hG (signed_coordinate_sum_eq_of_span_eq h hG g g' s s' e ϱ _ _ (constant_weight_apply s ϱ) (constant_weight_apply s' ϱ))

theorem constantWeightGrowthClosure.toFamily2 (e : SubFamily g s = SubFamily g' s') (hx : x ∈ constantWeightGrowthClosure G g s ϱ) : x ∈ constantWeightGrowthClosure G g' s' ϱ :=
  closure_mono (fun _ hy => eventually_matches_growth_of_subfamily_eq h hG e hy) hx

theorem constantWeightGrowthClosure.move (hx : x ∈ constantWeightGrowthClosure G g s ϱ) (g' : LinearGroup p j) : rho2 _ evenEmbedding g' • x ∈ constantWeightGrowthClosure G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (rho2 _ evenEmbedding g')).continuous hx fun y hy =>
    hy.move h hG g'

theorem constantWeightGrowthClosure.box (hd : Disjoint s s') (hx : x ∈ constantWeightGrowthClosure G g s ϱ) (hy : y ∈ constantWeightGrowthClosure G g s' ϱ) :
    x ⊞₂ y ∈ constantWeightGrowthClosure G g (s ∪ s') ϱ := by
  rw [constantWeightGrowthClosure, show constantWeight (s ∪ s') ϱ = constantWeight s ϱ + constantWeight s' ϱ by simp [constantWeight, Finset.sum_union hd]]
  exact map_mem_closure₂ continuous_box hx hy fun a ha b hb => ha.box h hG hb

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
