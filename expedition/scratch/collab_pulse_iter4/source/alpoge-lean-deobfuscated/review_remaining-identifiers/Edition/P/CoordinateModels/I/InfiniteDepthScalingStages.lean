/- Reading edition
Shows that stages produced by infinite-depth scaling keep admissible atoms, commute with
zero-preserving maps, and combines these facts to approximate relative valuations of
lattice expressions by scaled distances.
-/

module
public import P.CoordinateModels.A.AbcExceptionalTripleConstraints
public import P.Auxiliary.P.PrimeWindowDensityFilter

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open GrowthScaleModels

variable {X : ExponentVector} {D : ExpressionDistance} {R : GrowthScale} {τ : Fin 7 → ℝ≥0}

private theorem exists_index_with_slot {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : SignedDigitExpansion n, β.slot = l := by
  by_cases h : l = 6
  · exact ⟨none, h ▸ rfl⟩
  · refine ⟨some (⟨l, ?_⟩, ⟨0, hn⟩), Fin.ext rfl⟩
    have : (l : ℕ) ≠ 6 := fun e => h (Fin.ext e)
    omega

private theorem ne_zero_of_apply_ne_zero2 {n : ℕ} {t : SignedDigitExpansion n → ℝ≥0} (β : SignedDigitExpansion n) (h : t β ≠ 0) : t ≠ 0 :=
  fun e => h (by simp [e])

private theorem every_atom_admissible_M (s : InfiniteDepthScaling) (h0 : IsAdmissibleExtension R τ 0) :
    (s.M (V := CoordinateFamily IntegerSequence) R.n).everyAtom fun a => IsAdmissibleExtension R τ a.y ∧ a.SlotIndex := by
  simp only [InfiniteDepthScaling.M, LatticeExpression.everyAtom_infList, LatticeExpression.everyAtom_atom, List.mem_map]
  refine ⟨⟨h0, Or.inl (ne_zero_of_apply_ne_zero2 none (by simp [InfiniteDepthScaling.volume3]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨⟨h0, Or.inl (ne_zero_of_apply_ne_zero2 β (by simp [InfiniteDepthScaling.volume3]))⟩, h0, Or.inr (ne_zero_of_apply_ne_zero2 β (by simp))⟩

private theorem every_atom_admissible_witt_polynomial (s : InfiniteDepthScaling) (h0 : IsAdmissibleExtension R τ 0) :
    (s.CoordPolynomial (V := CoordinateFamily IntegerSequence) R.n).everyAtom fun a => IsAdmissibleExtension R τ a.y ∧ a.SlotIndex := by
  refine ⟨every_atom_admissible_M s h0, ?_⟩
  simp only [LatticeExpression.everyAtom_supList, LatticeExpression.everyAtom_atom, List.mem_map]
  refine ⟨⟨h0, Or.inr (ne_zero_of_apply_ne_zero2 none (by simp [InfiniteDepthScaling.cut2]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨h0, Or.inl (ne_zero_of_apply_ne_zero2 β (by simp [InfiniteDepthScaling.volume3]))⟩

theorem InfiniteDepthScaling.every_atom_admissible_S (s : InfiniteDepthScaling) (h0 : IsAdmissibleExtension R τ 0) (hn : 0 < R.n) {x : Constraint (CoordinateFamily IntegerSequence)} (hx : x.withinBounds ∧ x.IsAdmissibleExtension R τ) :
    (s.S R.n x).everyAtom fun a => IsAdmissibleExtension R τ a.y ∧ a.SlotIndex := by
  obtain ⟨hxMem, hadm⟩ := hx
  cases x with
  | t z T θ =>
    obtain ⟨l, hl⟩ := hxMem.1
    obtain ⟨β, hβ⟩ := exists_index_with_slot hn l
    refine ⟨⟨every_atom_admissible_M s h0, hadm, Or.inl (ne_zero_of_apply_ne_zero2 β ?_)⟩, every_atom_admissible_witt_polynomial s h0⟩
    simp [InfiniteDepthScaling.slotSubsetStageDatum, hβ, hl]
  | c ω γ =>
    obtain ⟨l, hl⟩ := hxMem.2.1
    obtain ⟨β, hβ⟩ := exists_index_with_slot hn l
    refine ⟨⟨every_atom_admissible_M s h0, h0, Or.inr (ne_zero_of_apply_ne_zero2 β ?_)⟩, every_atom_admissible_witt_polynomial s h0⟩
    have : ω l ≠ 0 := fun e => by simp [e] at hl
    simpa [InfiniteDepthScaling.cut2, hβ] using this

private theorem map_M (s : InfiniteDepthScaling) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.M (V := V) n).map (StageDatum.map f) = s.M n := by
  simp [InfiniteDepthScaling.M, LatticeExpression.map, LatticeExpression.infList_compose, LatticeExpression.compose_inf, LatticeExpression.compose_atom, List.map_map, Function.comp_def,
    StageDatum.map, InfiniteDepthScaling.volume3, hf]

private theorem map_witt_coordinate_polynomial (s : InfiniteDepthScaling) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.CoordPolynomial (V := V) n).map (StageDatum.map f) = s.CoordPolynomial n := by
  rw [InfiniteDepthScaling.CoordPolynomial, InfiniteDepthScaling.CoordPolynomial, LatticeExpression.map, LatticeExpression.compose_inf, ← LatticeExpression.map, map_M s n f hf]
  simp [LatticeExpression.supList_compose, LatticeExpression.compose_atom, List.map_map, Function.comp_def, StageDatum.map, InfiniteDepthScaling.volume3,
    InfiniteDepthScaling.cut2, hf]

private theorem map_S (s : InfiniteDepthScaling) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (a : Constraint V) : (s.S n a).map (StageDatum.map f) = s.S n (a.map f) := by
  have hM := map_M s n f hf
  have hO := map_witt_coordinate_polynomial s n f hf
  simp only [LatticeExpression.map] at hM hO
  cases a <;>
    simp only [InfiniteDepthScaling.S, Constraint.map, LatticeExpression.map, LatticeExpression.compose_sup, LatticeExpression.compose_inf, LatticeExpression.compose_atom, hM, hO] <;>
    simp [StageDatum.map, InfiniteDepthScaling.slotSubsetStageDatum, InfiniteDepthScaling.cut2, hf]

theorem InfiniteDepthScaling.map_compose_stages_comm (s : InfiniteDepthScaling) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (x : LatticeExpression (Constraint V)) : (x.compose_sum (s.S n)).map (StageDatum.map f) = (x.map (Constraint.map f)).compose_sum (s.S n) := by
  rw [LatticeExpression.map, LatticeExpression.map, LatticeExpression.compose_compose, LatticeExpression.compose_compose]
  congr 1
  funext a
  rw [LatticeExpression.compose_atom, ← LatticeExpression.map, map_S s n f hf]

private theorem upper_companion_zero (i m : ℕ) : upper_companion i m 0 = 0 := by
  funext l
  simp [upper_companion]

private theorem eventually_upper_companion_error_le (W : LatticeModel X R τ) (s : InfiniteDepthScaling) (hn : 0 < R.n) (h0 : IsAdmissibleExtension R τ 0) {q : ConstraintPair (CoordinateFamily IntegerSequence)}
    (hq : (q.1.everyAtom fun x => x.withinBounds ∧ x.IsAdmissibleExtension R τ) ∧ q.2.everyAtom fun x => x.withinBounds ∧ x.IsAdmissibleExtension R τ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in R.indexedPrimeFilter, |ValuedLattice.rel (W.ev s q.1) (W.ev s q.2) -
      ValuedLattice.rel (((q.1.map (Constraint.map (upper_companion p.1 _))).compose_sum (s.S R.n)).eval (stageSubspace (W.ζ p) (W.E p) (W.σ p)))
        (((q.2.map (Constraint.map (upper_companion p.1 _))).compose_sum (s.S R.n)).eval (stageSubspace (W.ζ p) (W.E p) (W.σ p)))| ≤ δ := by
  have hAll : ∀ x : LatticeExpression (Constraint (CoordinateFamily IntegerSequence)), x.everyAtom (fun x => x.withinBounds ∧ x.IsAdmissibleExtension R τ) →
      (x.compose_sum (s.S R.n)).everyAtom fun a => IsAdmissibleExtension R τ a.y ∧ a.SlotIndex :=
    fun x hx => LatticeExpression.everyAtom.compose_sum (fun _ ha => s.every_atom_admissible_S h0 hn ha) hx
  filter_upwards [Metric.tendsto_nhds.1 (W.red _ _ (hAll _ hq.1) (hAll _ hq.2)) δ hδ] with p hp
  rw [Real.dist_eq, InfiniteDepthScaling.map_compose_stages_comm s R.n _ (upper_companion_zero p.1 _), InfiniteDepthScaling.map_compose_stages_comm s R.n _ (upper_companion_zero p.1 _)] at hp
  rw [abs_sub_comm]
  exact hp.le

theorem LatticeModel.approx (W : LatticeModel X R τ) (hD : ApproximatesDistance X D) (hn : 0 < R.n) (h0 : IsAdmissibleExtension R τ 0) (𝒲 : List (ConstraintPair (CoordinateFamily IntegerSequence)))
    (hRegular39 : ∀ q ∈ 𝒲, (q.1.everyAtom fun x => x.withinBounds ∧ x.IsAdmissibleExtension R τ) ∧ q.2.everyAtom fun x => x.withinBounds ∧ x.IsAdmissibleExtension R τ) {η : ℝ} (hη : 0 < η) :
    ∃ s : InfiniteDepthScaling, ∀ᶠ p in R.indexedPrimeFilter, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |ValuedLattice.rel (W.ev s q.1) (W.ev s q.2) - ℓ * D p.2 R.n (s.N * W.σ p)
        (q.1.map (Constraint.map (upper_companion p.1 _))) (q.2.map (Constraint.map (upper_companion p.1 _)))| ≤ η * ℓ := by
  obtain ⟨s, v₀, σ₀, hv₀, hs⟩ := hD R.n 𝒲 (η / 2) hn
    (fun q hq => ⟨(hRegular39 q hq).1.mono fun _ h => h.1, (hRegular39 q hq).2.mono fun _ h => h.1⟩) (half_pos hη)
  refine ⟨s, ?_⟩
  have hδ : 0 < η * v₀ / 2 := by positivity
  have hEventuallyAll := (Filter.eventually_all_finite 𝒲.finite_toSet).2
    fun q hq => eventually_upper_companion_error_le W s hn h0 (hRegular39 q hq) hδ
  have key : ∀ {a b c ℓ : ℝ}, v₀ ≤ ℓ → |a - b| ≤ η * v₀ / 2 → |b - c| ≤ η / 2 * ℓ → |a - c| ≤ η * ℓ := by
    intro a b c ℓ hℓ hab hbc
    have := abs_sub_le a b c
    have := mul_le_mul_of_nonneg_left hℓ hη.le
    linarith
  filter_upwards [W.ex, W.hundred_le_lam.eventually_ge_atTop σ₀, W.small 1, hEventuallyAll] with p hex hEventually17 hLogPowLe4 hp
  obtain ⟨qWitness, hq⟩ :=
    hs p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (upper_companion p.1 _) hex.1 hex.2 hEventually17 (by simpa using hLogPowLe4)
  exact ⟨_, hv₀.trans_le qWitness, fun q hq' => key qWitness (hp q hq') (hq q hq')⟩

end AuxiliaryTheory.CoordinateModels
