/- Reading edition
Combines height domination, bounded approximation, translation estimates, and admissible
coordinate enlargement to derive an explicit uniform bound over the complex numbers.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.H.HypersurfaceRelationsAndHeightBounds
import P.UniformPoints.H.HypersurfaceDegreeAndMultiplierBounds
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.UniformBoundReduction.W
open MvPolynomial IntermediateField Set Module UniformPoints2.W
open UniformBounds2 (TaggedIndex inWidth ht height_pos ht_mono_of_range_subset exists_mem_valuation_eq_height one_le_height7)
open BoundContext (Over)
open Fintype (card)
open scoped Classical
theorem composed_coordinate_bound_le_ack {a R W B : ℕ → ℕ} (ha : ∀ s, a s ≤ E (100 ^ 1) s) (hR : ∀ s, R s ≤ E (100 ^ 1) s) (hW : ∀ s, W s ≤ E (100 ^ 1) s) (hB : ∀ s, B s ≤ E (100 ^ 5) s) (s : ℕ) :
    ∃ c₁ s₁ s₂ s₃ s₄, (s + 2 + a s) * (a s + 1) = c₁ ∧ s * c₁ + s = s₁ ∧ s + 2 + a s + R s₁ = s₂ ∧ s * (c₁ * (W s₂ + 1)) + s = s₃ ∧ W s₂ + s₃ + R s₃ + 1 = s₄ ∧ B s₄ ≤ E (100 ^ 6) s := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hLinA : Control 7 100 s (a s) := Control.mono (ha s)
  have n1 : Control 7 102 s (s + 2 + a s) := .add (.succ_of_scale_by_q .pairSub) hLinA.mono
  have c1 : Control 7 103 s ((s + 2 + a s) * (a s + 1)) := .mul n1 (.succ_of_scale_by_q hLinA.mono)
  generalize (s + 2 + a s) * (a s + 1) = c₁ at c1 ⊢
  have s1 : Control 7 105 s (s * c₁ + s) := .add (.mul .pairSub c1) .pairSub
  have r1 : Control 7 205 s (R (s * c₁ + s)) := Control.mono (Control.map_mem2 (hR _) s1)
  have s2 : Control 7 206 s (s + 2 + a s + R (s * c₁ + s)) := .add n1.mono r1
  generalize s + 2 + a s + R (s * c₁ + s) = s₂ at s2 ⊢
  have w : Control 7 306 s (W s₂) := Control.mono (Control.map_mem2 (hW _) s2)
  have hLinC : Control 7 310 s (s * (c₁ * (W s₂ + 1)) + s) := .add (.mul .pairSub (.mul c1.mono (.succ_of_scale_by_q w))) .pairSub
  generalize s * (c₁ * (W s₂ + 1)) + s = s₃ at hLinC ⊢
  have hLinR : Control 7 410 s (R s₃) := Control.mono (Control.map_mem2 (hR _) hLinC)
  have hLinSum : Control 7 413 s (W s₂ + s₃ + R s₃ + 1) := .succ_of_scale_by_q (.add (.add w.mono hLinC.mono) hLinR.mono)
  exact Control.mono (Control.map_mem2 (hB _) hLinSum)
section
variable {k K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem localVectors {s s' l c : ℕ} {z : ι → K} {x : κ → K} {u : K} (h : hasSectionGrowth D s l z u) (d : Db k z c x) (c0 : 0 < c) (e : s * c ≤ s') : ∃ u', hasSectionGrowth D s' (l * c) x u' := by
  obtain ⟨hPos, u0, hBound, v⟩ := h
  obtain ⟨φ, hPhiNe12, hφ⟩ := d
  refine ⟨φ * u ^ c, Nat.mul_pos hPos c0, mul_ne_zero hPhiNe12 (pow_ne_zero _ u0), HypersurfaceHeightEstimates.hRelation3 hBound φ c fun O o => ?_, fun j hjMem => ?_⟩
  · rw [inv_pow, mul_inv_le_iff₀ (pow_pos (height_pos z O) c), mul_comm, le_mul_inv_iff₀ (height_pos x O)]
    exact hφ O o
  · rw [mul_assoc]
    refine (v _ (Nat.mul_pos c0 hjMem)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ e
theorem hDA2 {n s : ℕ} {z : Fin (n + 1) → K} (hnLe5 : n ≤ s) (tb : IsTranscendenceBasis k (z ∘ Fin.succ)) (top : adjoin k (range z) = ⊤) {P : MvPolynomial (Fin (n + 1)) k} (P0 : P ≠ 0)
    (Ps : P.totalDegree ≤ s) (hEvalZero88 : aeval z P = 0) : UniformPoints2.W.hRankMul k s (z ∘ Fin.succ) (z 0) ∅ := by
  have t : adjoin k (insert (z 0) (range (z ∘ Fin.succ))) = ⊤ := (congrArg (adjoin k) (Fin.range_fin_succ z).symm).trans top
  obtain ⟨f, φ, hPhiNe12, h⟩ := hyp tb.1 t P0 Ps hEvalZero88
  refine ⟨hnLe5, tb, t, f, Nat.zero_le _, Finset.notMem_empty _, fun τ m => ⟨φ, hPhiNe12, fun O o => ?_⟩⟩
  obtain rfl : τ = z 0 := (Finset.mem_insert.1 m).resolve_right (Finset.notMem_empty _)
  obtain ⟨a, b⟩ := h O _ fun q e => HypersurfaceHeightEstimates.valuation_aeval_le_height_pow o (z ∘ Fin.succ) e
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := exists_mem_valuation_eq_height ![z 0] O
  · rwa [← e, map_one, mul_one]
  · rwa [← e, Matrix.cons_val_fin_one]
theorem hUpperEstimate2 (uniform_height_bound_rules : HeightDominationRules) [CharZero k] {n B : ℕ} (z : Fin (n + 1) → K) (Ξ : Finset K) (h : ∀ ξ ∈ Ξ, Db k (z ∘ Fin.succ) B ![ξ]) : ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → K),
    card ι = n + 2 + Ξ.card ∧ 1 ∈ range ξ ∧ range z ⊆ range ξ ∧ (Ξ : Set K) ⊆ range ξ ∧ Db k z (card ι * (B + 1)) ξ := by
  refine ⟨Option (Fin (n + 1)) ⊕ Ξ, inferInstance, Sum.elim (·.elim 1 z) Subtype.val, by simp, ⟨.inl none, rfl⟩, range_subset_iff.2 fun i => ⟨.inl (some i), rfl⟩,
    fun a m => ⟨.inr ⟨a, m⟩, rfl⟩, ((uniform_height_bound_rules k K _ _ z _ (B + 1) 0).2.2.1 fun i => ?_).1⟩
  have o : ∀ a ∈ insert 1 (range z), Db k z (B + 1) ![a] := fun a m =>
    ((uniform_height_bound_rules k K _ _ z ![a] 1 (B + 1)).2.1 ((uniform_height_bound_rules k K _ _ z ![a] 0 0).1 (range_subset_iff.2 fun i => by rwa [Matrix.cons_val_fin_one]))).1 (Nat.le_add_left 1 B)
  rcases i with (_ | i) | ⟨a, m⟩
  · exact o _ (.inl rfl)
  · exact o _ (.inr ⟨i, rfl⟩)
  · exact ((uniform_height_bound_rules k K _ _ z ![a] (1 * B) (B + 1)).2.1 (((uniform_height_bound_rules k K _ _ z (z ∘ Fin.succ) 1 B).2.1 ((uniform_height_bound_rules k K _ _ z _ 0 0).1
      ((range_comp_subset_range _ z).trans (subset_insert _ _)))).2.2 _ _ (h a m))).1 (by omega)
end
theorem height_domination_assembly (uniform_height_bound_rules : UniformPoints2.W.HeightDominationRules) (uniformApproximationBound : UniformPoints2.W.UniformApproximationBound) (relation_degree_bound : UniformPoints2.W.RelationDegreeFromSectionGrowth) (boundedAdmissibleExtension : UniformPoints2.W.BoundedAdmissibleExtension) (core : UniformPoints2.W.uniformLevelBound) : UniformPoints2.W.complexLevelBound := by
  obtain ⟨a, haBound, ha⟩ := uniformApproximationBound
  obtain ⟨R, hRAuxiliary, hR⟩ := relation_degree_bound
  obtain ⟨W, hOffset, hW⟩ := boundedAdmissibleExtension
  obtain ⟨B, hTowerBound, hB⟩ := core
  refine ⟨_, fun _ => le_rfl, ?_⟩
  rintro s K _ _ - n hnLe5 z D l u n0 coordForm top ⟨P, P0, Ps, hEvalZero88⟩ v hExists
  obtain ⟨c₁, s₁, s₂, s₃, s₄, e1, e2, hPairBound, hSumEq63, hStep, fin⟩ := composed_coordinate_bound_le_ack haBound hRAuxiliary hOffset hTowerBound s
  obtain ⟨Ξ, hXiProp, hXiSpec, hLocalApprox⟩ := ha s n ℂ K _ _ _ (hDA2 hnLe5 coordForm.tb top P0 Ps hEvalZero88)
  obtain ⟨ι, _, ξ, hXiCard, hXiLe, hEnlargement2, hXiSubsetRange, d1⟩ := hUpperEstimate2 uniform_height_bound_rules z Ξ hXiSpec
  have c0 : 0 < c₁ := e1 ▸ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have cn : card (Fin n) ≤ s := (Fintype.card_fin n).trans_le hnLe5
  replace d1 : Db ℂ z c₁ ξ := ((uniform_height_bound_rules ℂ K _ _ z ξ _ c₁).2.1 d1).1 (e1 ▸ Nat.mul_le_mul_right _ (by omega))
  have hAdjoinTop : ∀ {T : Set K}, range z ⊆ T → adjoin ℂ T = ⊤ := fun h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ h))
  obtain ⟨u₁, v₁⟩ := localVectors v d1 c0 (Nat.le.intro e2)
  obtain ⟨M, MatrixGroup, x, hxSpec, d2, tm⟩ := hW s₂ ℂ K coordForm.fg _ _ D coordForm ι ξ (hAdjoinTop hEnlargement2) (by omega) hXiLe
    (HypersurfaceHeightEstimates.rel (hR s₁ ℂ K coordForm.fg _ _ D coordForm ι ξ (hAdjoinTop hEnlargement2) (by omega) _ _ v₁) (by omega) subset_rfl le_rfl) fun O o => by
      obtain ⟨A, β, h, p, q, r⟩ := hLocalApprox O o
      rw [Finset.coe_empty] at r
      exact ⟨A, β, h, p.trans hXiSubsetRange, q, r⟩
  have d3 : Db ℂ z (c₁ * (W s₂ + 1)) x := ((uniform_height_bound_rules ℂ K _ _ z ξ c₁ _).2.1 d1).2.2 _ x (((uniform_height_bound_rules ℂ K _ _ ξ x _ _).2.1 d2).1 (Nat.le_succ _))
  have hCPos : 0 < c₁ * (W s₂ + 1) := Nat.mul_pos c0 (Nat.succ_pos _)
  generalize c₁ * (W s₂ + 1) = c₃ at d3 hCPos hSumEq63
  obtain ⟨u₃, v₃⟩ := localVectors v d3 hCPos (Nat.le.intro hSumEq63)
  obtain ⟨u₄, huSpec⟩ := localVectors (s' := s₄) v d3 hCPos (by omega)
  refine (Nat.le_mul_of_pos_right l hCPos).trans (le_trans (hB s₄ ℂ K coordForm.fg _ _ D coordForm inferInstance complex_uncountable ⟨⟨0, n0⟩⟩ M (by omega) x _ u₄ (hxSpec hXiLe) (hAdjoinTop (hEnlargement2.trans hxSpec)) tm
    (HypersurfaceHeightEstimates.rel (hR s₃ ℂ K coordForm.fg _ _ D coordForm _ x (hAdjoinTop (hEnlargement2.trans hxSpec)) (by omega) _ _ v₃) (by omega) subset_rfl le_rfl) huSpec fun m m0 => ?_) fin)
  obtain ⟨g, hgMem, hg⟩ := hExists trivial m m0
  exact ⟨g, hgMem, fun O o => (hg O o).mono ((pow_le_pow_left' (ht_mono_of_range_subset (hEnlargement2.trans hxSpec)) _).trans (pow_le_pow_right' (one_le_height7 x O) (by omega)))⟩
end UniformPoints2.UniformBoundReduction.W
