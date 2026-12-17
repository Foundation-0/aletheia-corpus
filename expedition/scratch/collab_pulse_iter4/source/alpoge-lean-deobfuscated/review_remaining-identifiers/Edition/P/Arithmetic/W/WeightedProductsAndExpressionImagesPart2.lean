/- Reading edition
Establishes weight bounds for submodule products and powers, reduces null submodule
estimates to individual stages, and relates expression images to lattice operations and
prefixes.
-/

import P.Arithmetic.S.StageProductMembershipCriteriaPart2
import P.Arithmetic.H.HeightBoundOffsetArithmeticPart2
import P.CoordinateModels.W.WeightFiltrationDegreeCalculus

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

namespace CoverStage

section filtrationScore
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (CoordPolynomial K dep)}

theorem weightAtMost_mono5 (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h
theorem weightAtMost_mul_le3 : weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mul_mem_weightAtMost h h'
theorem pow_le_weightAtMost_mul (h : S ≤ weightAtMost p dep K ω x) (b : ℕ) : S ^ b ≤ weightAtMost p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weight_le (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans weightAtMost_mul_le3
theorem pow_le_weightAtLeast_mul (h : S ≤ weightAtLeast p dep K ω x) (b : ℕ) : S ^ b ≤ weightAtLeast p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using pow_mem_weight_ge (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mul_mem_weight_ge h h')

theorem gradedPiece (e f : ℕ) : (S * weightAtMost p dep K ω x) ^ e * weightAtMost p dep K ω y ^ f ≤ S ^ e * weightAtMost p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (pow_le_weightAtMost_mul le_rfl e) (pow_le_weightAtMost_mul le_rfl f)).trans weightAtMost_mul_le3)

theorem exists_common_frame_coordinates {E b c : ℕ} (h : S ≤ weightAtMost p dep K ω y) (h' : S' ≤ weightAtMost p dep K ω y) (h'' : S'' ≤ weightAtMost p dep K ω y)
    (z₁ : S ^ E * weightAtMost p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * weightAtMost p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * weightAtMost p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * weightAtMost p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (CoordPolynomial K dep)}, T ≤ weightAtMost p dep K ω y → T * weightAtMost p dep K ω x ≤ weightAtMost p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans weightAtMost_mul_le3
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (sup_pow_add_le2 (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((gradedPiece _ _).trans z₃))
  refine (mul_le_mul' (sup_pow_add_le2 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((gradedPiece _ _).trans z₁) ((gradedPiece _ _).trans z₂)
end filtrationScore

section ModPrime
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n}

theorem null_succ (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ stageSubmodule p n k r τ γ U j := rfl
theorem stageSpace_le_weightAtMost (j : ℕ) : stageSubmodule p n k r τ γ U j ≤ weightAtMost p _ _ 1 k := inf_le_left.trans inf_le_left
theorem null_le_weightAtMost2 (j : ℕ) : null p _ n k r τ γ U j ≤ weightAtMost p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [null_succ]; exact sup_le ih (stageSpace_le_weightAtMost j)

theorem null_pow_mul_le_of_stages (m : ℕ → ℕ) {Z : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, stageSubmodule p n k r τ γ U j ^ m j *
      weightAtMost p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * weightAtMost p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [null_succ]
    refine (mul_le_mul' (sup_pow_add_le2 (null_le_weightAtMost2 i) (stageSpace_le_weightAtMost i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (pow_le_weightAtMost_mul le_rfl _) le_rfl).trans weightAtMost_mul_le3)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (weightAtMost_mono5 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (pow_le_weightAtMost_mul le_rfl _) le_rfl).trans weightAtMost_mul_le3).trans
        (weightAtMost_mono5 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end ModPrime

section CMFieldProperties2
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)

def LevelVector (w : LatticeExpression (Constraint L V)) : Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) :=
  (expressionSubmodule p dep N y w).map (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype
variable {p dep N y}
theorem mem_expression_image_iff {w : LatticeExpression (Constraint L V)} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep} : Q ∈ LevelVector p dep N y w ↔
    ∃ h : Q ∈ truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N, (⟨Q, h⟩ : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N) ∈ expressionSubmodule p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
theorem expression_image_inf_eq_sup (w w' : LatticeExpression (Constraint L V)) : LevelVector p dep N y (w ⊓ w') = LevelVector p dep N y w ⊔ LevelVector p dep N y w' :=
  Submodule.map_sup _ _ _
theorem mem_expression_image_joinExpressions {w : LatticeExpression (Constraint L V)} {l : List (LatticeExpression (Constraint L V))} {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep}
    (h : Q ∈ LevelVector p dep N y w) (hl : ∀ x ∈ l, Q ∈ LevelVector p dep N y x) : Q ∈ LevelVector p dep N y (.joinExpressions w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := mem_expression_image_iff.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := mem_expression_image_iff.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact mem_expression_image_iff.2 ⟨h1, h2, h3⟩
end CMFieldProperties2

section ModularReduction
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem copy_index_mem_weight_at_most_iff {Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n} {x : ℝ} :
    copyIndex (κ := κ) (φ := φ) (s := s) p n Q ∈ weightAtMost p (coordinateDepth ι κ φ n s) _ 1 x ↔ Q ∈ weightAtMost p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = coordinateDepth ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => mem_weightAtMost_iff.2 fun a ha => ?_, fun hQ => SevenSlotEmbedding.rename_mem_weightedSubmodule h (ω := 1) hQ⟩
  have inj : Function.Injective (includeWittCoord (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : AuxiliaryBounds ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (includeWittCoord (κ := κ) (φ := φ) (s := s) n v).1.2 = (includeWittCoord (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := mem_weightAtMost_iff.1 hQ (Finsupp.mapDomain (includeWittCoord n) a) (by
    rw [copyIndex, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SevenSlotEmbedding.indexWeight_mapDomain_reindex h 1 a).symm.trans_le this

theorem indicator_weight_cover_mono {i j : Fin s} (h : j ≤ i) (l : AuxiliaryBounds ι κ φ s) : indicatorWeight2 (stageSlots2 κ j) l ≤ indicatorWeight2 (stageSlots2 κ i) l := by
  have sub : l ∈ stageSlots2 (ι := ι) (φ := φ) κ j → l ∈ stageSlots2 (ι := ι) (φ := φ) κ i := by
    simp only [stageSlots2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold indicatorWeight2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem stage_image_le_later_prefix_image {N : ℝ} {y : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ} (x : RuleParameters ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : LevelVector p (coordinateDepth ι κ φ n s) N y (leftConstraintExpr κ n x j) ≤ LevelVector p (coordinateDepth ι κ φ n s) N y (stageExpression2 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [stageExpression2, dif_pos j.2, expression_image_inf_eq_sup]
    exact le_sup_right
  | succ i _ ih =>
    rw [stageExpression2]
    split_ifs
    · rw [expression_image_inf_eq_sup]
      exact le_sup_of_le_left ih
    · exact ih
end ModularReduction

end CoverStage
end ArithmeticCore.ConstantTuple2
