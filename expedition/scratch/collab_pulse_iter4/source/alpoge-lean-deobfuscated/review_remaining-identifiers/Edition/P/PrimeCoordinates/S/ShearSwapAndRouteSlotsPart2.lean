/- Reading edition
Defines shear and swap automorphisms of level vectors, computes their action on basis
vectors and pair expansions, and proves route slot sets are stable under spans, motion and
disjoint sums.
-/

module

public import P.PrimeCoordinates.D.DigitPairCorrectionTermsPart2

import P.PrimeCoordinates.C.CoordinateLinearActionsOnPoints

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

section Frames

omit [Fact p.Prime]

def shearMatrix (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : LinearGroup p j :=
  let t : LevelVector p j →ₗ[ZMod (p ^ (j + 1))] LevelVector p j :=
    (Finsupp.lapply a).smulRight (basisVector b) + (Finsupp.lapply c).smulRight (basisVector d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem transvection_apply {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : LevelVector p j) :
    (shearMatrix p j h).1 x = x + (x a • basisVector b + x c • basisVector d) := rfl

def swapBasis (p j a b : ℕ) : LinearGroup p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem swapNodes_basis (a b l : ℕ) : (swapBasis p j a b).1 (basisVector l) = basisVector (Equiv.swap a b l) := by
  simp [swapBasis]

def shearToBase (p j i : ℕ) : LinearGroup p j :=
  shearMatrix p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

def shearFromBase (p j i : ℕ) : LinearGroup p j :=
  shearMatrix p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

def swapBaseWithPair (p j i : ℕ) : LinearGroup p j := swapBasis p j 0 (2 * i + 2) * swapBasis p j 1 (2 * i + 3)

theorem survives_mul (g h : LinearGroup p j) (l : ℕ) : survives (g * h) l = g.1 (survives h l) := rfl

theorem survives_shearToBase (i : ℕ) : survives (shearToBase p j i) (2 * i + 2) = basisVector 0 + basisVector (2 * i + 2) ∧
    survives (shearToBase p j i) (2 * i + 3) = basisVector 1 + basisVector (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → survives (shearToBase p j i) l = basisVector l := by
  have a₁ : 2 + 2 * i ≠ 2 * i + 3 := by omega
  have a₂ : 2 * i + 3 ≠ 2 + 2 * i := by omega
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [survives, shearToBase, transvection_apply, Finsupp.single_apply, a₁, a₂, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

theorem survives_shearFromBase (i : ℕ) :
    survives (shearFromBase p j i) 0 = basisVector 0 + basisVector (2 * i + 2) ∧ survives (shearFromBase p j i) 1 = basisVector 1 + basisVector (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → survives (shearFromBase p j i) l = basisVector l := by
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;> simp [survives, shearFromBase, transvection_apply, *]

theorem survives_swapBaseWithPair (i : ℕ) :
    survives (swapBaseWithPair p j i) 0 = basisVector (2 * i + 2) ∧ survives (swapBaseWithPair p j i) 1 = basisVector (2 * i + 3) ∧
    survives (swapBaseWithPair p j i) (2 * i + 2) = basisVector 0 ∧ survives (swapBaseWithPair p j i) (2 * i + 3) = basisVector 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → survives (swapBaseWithPair p j i) l = basisVector l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp [swapBaseWithPair, survives_mul, swapNodes_basis, Equiv.swap_apply_def, *]

end Frames

theorem rename_evenLinearForm (g : LinearGroup p j) (a : LevelVector p j) : rename2 (rho2 _ evenEmbedding g) (evenLinearForm a) = evenLinearForm (g.1 a) :=
  rho_apply_linear_form evenEmbedding (two_le_prime_pow_succ p j) g a

def pairExpansion (g : LinearGroup p j) (a b : ℕ) : SignedDigitExpansion := ⟨rho2 _ evenEmbedding g, pairIndexSet p j a b⟩

private theorem rename_pair_input_coord (g : LinearGroup p j) (a b : ℕ) :
    rename2 (rho2 _ evenEmbedding g) (pair2 (inputCoord p j a) (inputCoord p j b)) = pair2 (evenLinearForm (survives g a)) (evenLinearForm (survives g b)) := by
  simp only [survives, ← rename_evenLinearForm]; rfl

theorem pairExpansion_is (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) :
    (pairExpansion g a b).Is (pair2 (evenLinearForm (survives g a)) (evenLinearForm (survives g b))) := by
  simpa [SignedDigitExpansion.move, SignedDigitExpansion.copySupport, pairExpansion, rename_pair_input_coord] using
    Locality.is_move (generalPosition_pair (p := p) (j := j) h).is (rho2 _ evenEmbedding g)

theorem pairExpansion_neg_eq_box (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) :
    (pairExpansion g a b).neg2 W = (coordinateExpansion evenEmbedding g a).neg2 W ⊞₂ (coordinateExpansion evenEmbedding g b).neg2 W := by
  simp only [SignedDigitExpansion.neg2, pairExpansion, coordinateExpansion, pairIndexSet]
  rw [indexElement_disjoint_union (by simpa [evenPairIndex_inj (p := p) (j := j)] using h)]
  exact W.actOn_add _ _ _

theorem nondegenerate_basis_pair (g : LinearGroup p j) {a b : ℕ} (h : a ≠ b) :
    Uniform2 (pair2 (evenLinearForm (survives g a)) (evenLinearForm (survives g b))) :=
  rename_pair_input_coord g a b ▸ (generalPosition_pair (p := p) (j := j) h).exists_uniform_multiplier_of_lifts.rename2 (rho2 _ evenEmbedding g)

theorem pairExpansion_shear_neg (i : ℕ) : (pairExpansion (shearToBase p j i) 0 1).neg2 W = coordinatePairCorrection W j (2 * i + 2) (2 * i + 3) := by
  have hAdjacentPair := generalPosition_pair (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (pairIndexSet p j 0 1) (pairIndexSet p j (2 * i + 2) (2 * i + 3)) :=
    disjoint_pairIndexSet (by omega)
  have hR : Renaming (rho2 _ evenEmbedding (shearToBase p j i)).1
      (pairIndexSet p j 0 1 ∪ pairIndexSet p j (2 * i + 2) (2 * i + 3)) := by
    refine (rho_renaming_of_finite_support evenEmbedding (two_le_prime_pow_succ p j) (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl => ?_).mono ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (survives_shearToBase i).2.2 l (by omega) (by omega)
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [pairIndexSet, evenPairIndex]
      · simp only [shearToBase, transvection_apply, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [pairIndexSet, evenPairIndex]
  simp only [SignedDigitExpansion.neg2, pairExpansion]
  rw [hAdjacentPair.indexElement_eq_box_union hd]
  have hSmulPairUnion : rho2 _ evenEmbedding (shearToBase p j i) • indexElement W (pairIndexSet p j 0 1 ∪ pairIndexSet p j (2 * i + 2) (2 * i + 3)) =
      indexElement W (pairIndexSet p j 0 1 ∪ pairIndexSet p j (2 * i + 2) (2 * i + 3)) :=
    (SignedDigitExpansion.neg_eq_of_agreeOff_eq (B := ⟨_, _⟩) (B' := SignedDigitExpansion.copySupport _) hR.agreeOn_move.2).trans (one_smul _ _)
  rw [show ∀ (g : RenamingGroup) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.actOn_add, hSmulPairUnion,
    smul_partitionElement _ hAdjacentPair.is.compare_of_coordinate_dependence, coordinatePairCorrection, jointPartition]
  congr 2
  rw [rename_pair_input_coord, (survives_shearToBase i).1, (survives_shearToBase i).2.1]
  funext ω
  exact Prod.ext (by simp [linear_form_add]) (by simp [linear_form_add])

theorem pairExpansion_shear_is_input (i : ℕ) : (pairExpansion (shearToBase p j i) 0 1).Is (digitCoordPair p j 0 1) := by
  have := pairExpansion_is (shearToBase p j i) (a := 0) (b := 1) zero_ne_one
  rwa [(survives_shearToBase i).2.2 0 (by omega) (by omega), (survives_shearToBase i).2.2 1 (by omega) (by omega)] at this

theorem coord_eq_iff {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : SampleDomain) :
    coord2 q l x = coord2 q l y ↔ x (digitIndex q l) = y (digitIndex q l) :=
  FinsuppEvaluation.coord_eq_iff hq

theorem pairExpansion_agree_off {g : LinearGroup p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : survives g m = basisVector 0)
    (h₁ : survives g m' = basisVector 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → survives g l = basisVector l) :
    (pairExpansion g 0 1).offBlockPartition = agreeOff (pairIndexSet p j m m') := by
  obtain ⟨d, hd⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
  set σ := (rho2 _ evenEmbedding g).1.symm
  have hSigmaFixesOutside : ∀ n, (∀ l, evenPairIndex p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z =>
    congrFun ((rho_renaming_of_supportedOn evenEmbedding (two_le_prime_pow_succ p j) hd).inv2.1 z) ⟨n, fun hm => by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have hBasisImageRelation : ∀ {l l'}, survives g l = basisVector l' → ∀ x y : SampleDomain,
      (σ x (evenPairIndex p j l) = σ y (evenPairIndex p j l) ↔ x (evenPairIndex p j l') = y (evenPairIndex p j l')) := fun {l l'} e x y => by
    rw [← coord_eq_iff (two_le_prime_pow_succ p j), ← coord_eq_iff (two_le_prime_pow_succ p j), ← inputCoord_eq_coord, ← inputCoord_eq_coord]
    have t := rename_evenLinearForm g (basisVector l)
    rw [show g.1 (basisVector l) = basisVector l' from e] at t
    rw [inputCoord, inputCoord, ← t]; rfl
  have hNotMemPairIndexSet : ∀ {a b n}, (∀ l, evenPairIndex p j l ≠ n) → n ∉ pairIndexSet p j a b := fun hn => by
    simp [pairIndexSet, fun l => (hn l).symm]
  have out : ∀ {a b l}, evenPairIndex p j l ∉ pairIndexSet p j a b ↔ l ≠ a ∧ l ≠ b := by simp [pairIndexSet, evenPairIndex_inj]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, evenPairIndex p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl; simpa [pairExpansion, σ, hSigmaFixesOutside n hl] using congrFun e ⟨n, hNotMemPairIndexSet hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | relativeMass
    · exact (hBasisImageRelation h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (hBasisImageRelation h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (hBasisImageRelation (h l relativeMass l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨relativeMass, l1⟩⟩)
  · obtain ⟨relativeMass, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (hBasisImageRelation h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | lambdaMap2
    · exact (hBasisImageRelation h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (hBasisImageRelation (h l relativeMass l1 lm lambdaMap2) x y).2 (congrFun e ⟨_, out.2 ⟨lm, lambdaMap2⟩⟩)

omit [Fact p.Prime] in
theorem exists_doubling_element (I : Finset CoordSlot) :
    ∃ m, ∀ i ≥ m, Disjoint (pairIndexSet p j (2 * i + 2) (2 * i + 3)) I := by
  have hE : ∀ l, evenEmbedding l = 2 * l := fun _ => rfl
  refine ⟨I.sup Prod.snd + 1, fun i hi => Finset.disjoint_left.2 fun n hn hI => ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [pairIndexSet, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [evenPairIndex, digitIndex, hE] at h₁ <;> omega

theorem weighted_boxSum_single_neg_one (g : LinearGroup p j) (a : ℕ) (θ : ℝ≥0) :
    weightedBoxSum W evenEmbedding g (Finsupp.single a (-(θ : ℝ))) = θ • (coordinateExpansion evenEmbedding g a).neg2 W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [weightedBoxSum, coneSum]
  · rw [weightedBoxSum, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [coneSum, level2, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

def indicatorWeight3 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem indicatorWeight_apply (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    indicatorWeight3 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [indicatorWeight3, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem indicatorWeight_pair {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    indicatorWeight3 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [indicatorWeight3, Finset.sum_pair h]

abbrev SubFamily (g : LinearGroup p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s)

omit [Fact p.Prime] in
theorem subFamily_pair_eq_of_survives {g g' : LinearGroup p j} {a b a' b' : ℕ} (h : survives g a = survives g' a') (h' : survives g b = survives g' b') :
    SubFamily g {a, b} = SubFamily g' {a', b'} := by
  simp [SubFamily, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem survives_mem_subFamily (g : LinearGroup p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : survives g l ∈ SubFamily g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem subFamily_eq_of_mutual_mem {g g' : LinearGroup p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, survives g l ∈ SubFamily g' s')
    (h' : ∀ l ∈ s', survives g' l ∈ SubFamily g s) : SubFamily g s = SubFamily g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h' l hl)

def closedLevelSet (G : LevelFunction W j) (g : LinearGroup p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | EventuallyMatchesGrowth G g (indicatorWeight3 s ϱ) x}

theorem closedLevelSet.mem_growth_matching_closure {G : LevelFunction W j} {g : LinearGroup p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ closedLevelSet G g s ϱ) : x ∈ growthMatchingClosure G g :=
  closure_mono (fun y (hy : EventuallyMatchesGrowth G g (indicatorWeight3 s ϱ) y) => (⟨indicatorWeight3 s ϱ, hy⟩ : ∃ β, EventuallyMatchesGrowth G g β y)) h

theorem mem_growth_closure_of_matches {G : LevelFunction W j} {g : LinearGroup p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : EventuallyMatchesGrowth G g β x) :
    x ∈ growthMatchingClosure G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {g g' : LinearGroup p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

theorem matches_growth_of_subFamily_eq (e : SubFamily g s = SubFamily g' s') (hx : EventuallyMatchesGrowth G g (indicatorWeight3 s ϱ) x) : EventuallyMatchesGrowth G g' (indicatorWeight3 s' ϱ) x :=
  hx.congr h hG (weightedSum_eq_of_span_eq h hG g g' s s' e ϱ _ _ (indicatorWeight_apply s ϱ) (indicatorWeight_apply s' ϱ))

theorem closedLevelSet.toFamily2 (e : SubFamily g s = SubFamily g' s') (hx : x ∈ closedLevelSet G g s ϱ) : x ∈ closedLevelSet G g' s' ϱ :=
  closure_mono (fun _ hy => matches_growth_of_subFamily_eq h hG e hy) hx

theorem closedLevelSet.move (hx : x ∈ closedLevelSet G g s ϱ) (g' : LinearGroup p j) : rho2 _ evenEmbedding g' • x ∈ closedLevelSet G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (rho2 _ evenEmbedding g')).continuous hx fun y hy =>
    hy.move h hG g'

theorem closedLevelSet.box (hd : Disjoint s s') (hx : x ∈ closedLevelSet G g s ϱ) (hy : y ∈ closedLevelSet G g s' ϱ) :
    x ⊞₂ y ∈ closedLevelSet G g (s ∪ s') ϱ := by
  rw [closedLevelSet, show indicatorWeight3 (s ∪ s') ϱ = indicatorWeight3 s ϱ + indicatorWeight3 s' ϱ by simp [indicatorWeight3, Finset.sum_union hd]]
  exact map_mem_closure₂ continuous_box hx hy fun a ha b hb => ha.box h hG hb

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
