/- Reading edition
Combines tightness of evaluated constraints with finite index estimates to bound
successive lattice distances by constant multiples of the input distance bound.
-/

module
public import P.CoordinateModels.E.ExplicitInputAdmissibility
public import P.CoordinateModels.I.InfiniteDepthScalingStages

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open GrowthScaleModels

variable {X : ExponentVector} {R : GrowthScale} {δ : ℝ} {a b c : ℕ → ℕ}

section consistentBlockSum
variable {τ : Fin 7 → ℝ≥0} (W : LatticeModel X R τ) (s : InfiniteDepthScaling)
private theorem LatticeModel.ev_atom (x : Constraint (CoordinateFamily IntegerSequence)) : W.ev s (.atom x) = (s.S R.n x).eval W.val := by
  simp [LatticeModel.ev, LatticeExpression.compose_atom]
private theorem LatticeModel.ev_sup (x y : LatticeExpression (Constraint (CoordinateFamily IntegerSequence))) : W.ev s (x ⊔ y) = W.ev s x ⊔ W.ev s y := by
  simp [LatticeModel.ev, LatticeExpression.compose_sup, LatticeExpression.eval_sup]

private theorem LatticeModel.ev_up_eq_eval_map_atoms (x : LatticeExpression (Constraint (CoordinateFamily ℤ))) :
    W.ev s (up _ x) = x.eval fun a => W.ev s (.atom (a.map fun z l => (z l : IntegerSequence))) := by
  simp [LatticeModel.ev, up, LatticeExpression.eval_compose, LatticeExpression.eval_map2, LatticeExpression.compose_atom]; rfl
private theorem LatticeModel.ev_up_inf (x y : LatticeExpression (Constraint (CoordinateFamily ℤ))) :
    W.ev s (up _ (x ⊓ y)) = W.ev s (up _ x) ⊓ W.ev s (up _ y) := by
  simp only [LatticeModel.ev_up_eq_eval_map_atoms, LatticeExpression.eval_inf]
private theorem LatticeModel.ev_up_sup (x y : LatticeExpression (Constraint (CoordinateFamily ℤ))) :
    W.ev s (up _ (x ⊔ y)) = W.ev s (up _ x) ⊔ W.ev s (up _ y) := by
  simp only [LatticeModel.ev_up_eq_eval_map_atoms, LatticeExpression.eval_sup]
private theorem up_atom_c (ω : Fin 7 → ℝ≥0) (γ : ℝ) : up IntegerSequence (.atom (.c ω γ)) = .atom (.c ω γ) := rfl
private theorem up_o (γ : ℝ) : up IntegerSequence (EstimateParameters.o γ) = .atom (.t 0 {6} γ) := by
  show LatticeExpression.atom (Constraint.t (fun l => ((0 : CoordinateFamily ℤ) l : IntegerSequence)) {6} γ) = _
  congr

private theorem LatticeModel.ev_up_le_joinExpressions (x₀ : LatticeExpression (Constraint (CoordinateFamily ℤ))) (l : List (LatticeExpression (Constraint (CoordinateFamily ℤ)))) :
    W.ev s (up _ x₀) ≤ W.ev s (up _ (.joinExpressions x₀ l)) ∧ ∀ x ∈ l, W.ev s (up _ x) ≤ W.ev s (up _ (.joinExpressions x₀ l)) := by
  simp only [LatticeModel.ev_up_eq_eval_map_atoms]; exact (LatticeExpression.supList_eval_le_iff _).1 le_rfl

private theorem LatticeModel.eval_M_le_val_zero_family (t : SignedDigitExpansion R.n → ℝ≥0) : (s.M R.n).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ := by
  simp only [InfiniteDepthScaling.M]
  refine W.corner t _ fun β => (((LatticeExpression.le_infList_eval_iff W.val).1 le_rfl).2 _
    (List.mem_map.2 ⟨β, Finset.mem_toList.2 (Finset.mem_univ β), rfl⟩)).trans ?_
  rw [LatticeExpression.eval_inf, LatticeExpression.eval_atom, LatticeExpression.eval_atom]; exact inf_le_right

private def IsOrderedZeroComponent {n : ℕ} (x : StageDatum (CoordinateFamily IntegerSequence) n) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.SlotIndex
private theorem every_atom_inf_iff {α : Type} (q : α → Prop) (x y : LatticeExpression α) : (x ⊓ y).everyAtom q ↔ x.everyAtom q ∧ y.everyAtom q := Iff.rfl
private theorem generic_fiber_dist_bound_volume {n : ℕ} (β : SignedDigitExpansion n) (α : ℝ) : IsOrderedZeroComponent (InfiniteDepthScaling.volume3 n β α : StageDatum (CoordinateFamily IntegerSequence) n) :=
  ⟨rfl, le_rfl, .inl fun h => by simpa [InfiniteDepthScaling.volume3] using congrFun h β⟩
private theorem exists_signed_digit_with_slot {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : SignedDigitExpansion n, β.slot = l := by
  cases l using Fin.lastCases with
  | last => exact ⟨none, rfl⟩
  | cast i => exact ⟨some (i, ⟨0, hn⟩), rfl⟩
private theorem generic_fiber_dist_bound_cut_out_in_weight {n : ℕ} (hn : 0 < n) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    IsOrderedZeroComponent (s.cut2 n ω γ : StageDatum (CoordinateFamily IntegerSequence) n) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hω
  obtain ⟨β, rfl⟩ := exists_signed_digit_with_slot hn l
  exact ⟨rfl, zero_le, .inr fun h => hl (by simpa [InfiniteDepthScaling.cut2] using congrFun h β)⟩
private theorem every_atom_generic_bound_M (n : ℕ) : (s.M n : LatticeExpression (StageDatum (CoordinateFamily IntegerSequence) n)).everyAtom IsOrderedZeroComponent := by
  simp only [InfiniteDepthScaling.M, LatticeExpression.everyAtom_infList, LatticeExpression.everyAtom_atom, List.mem_map, Finset.mem_toList]
  refine ⟨generic_fiber_dist_bound_volume _ _, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨generic_fiber_dist_bound_volume _ _, rfl, zero_le, .inr fun h => by simpa using congrFun h β⟩
private theorem every_atom_generic_bound_witt_polynomial {n : ℕ} (hn : 0 < n) : (s.CoordPolynomial n : LatticeExpression (StageDatum (CoordinateFamily IntegerSequence) n)).everyAtom IsOrderedZeroComponent := by
  refine (every_atom_inf_iff _ _ _).2 ⟨every_atom_generic_bound_M s n, ?_⟩
  simp only [LatticeExpression.everyAtom_supList, LatticeExpression.everyAtom_atom, List.mem_map, Finset.mem_toList]
  exact ⟨generic_fiber_dist_bound_cut_out_in_weight s hn one_ne_zero 1, by rintro _ ⟨β, -, rfl⟩; exact generic_fiber_dist_bound_volume _ _⟩

private theorem LatticeModel.eval_mem_tight_of_generic_fiber_dist_bound {z} (hz : IsAdmissibleExtension R τ z) {x : LatticeExpression (StageDatum (CoordinateFamily IntegerSequence) R.n)} (hx : x.everyAtom IsOrderedZeroComponent) :
    x.eval W.val ∈ W.Tight z := by
  refine LatticeExpression.everyAtom.eval_mem2 W.val (W.supMemTight z hz) (W.infMemTight z hz) (hx.mono ?_)
  rintro ⟨y, s, t, β⟩ ⟨rfl, hst, hp⟩
  have := W.val_mem_tight ⟨z, s, t, β⟩ hz hp
  rwa [W.val_inv z s t β hz hst] at this
private theorem LatticeModel.val_nonempty_constraint_mem_tight (hn : 0 < R.n) {z} (hz : IsAdmissibleExtension R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.val (s.slotSubsetStageDatum R.n z T θ) ∈ W.Tight z := by
  obtain ⟨l, hl⟩ := hT
  obtain ⟨β, hβ⟩ := exists_signed_digit_with_slot hn l
  exact W.val_mem_tight (s.slotSubsetStageDatum R.n z T θ) hz (.inl fun h => by simpa [InfiniteDepthScaling.slotSubsetStageDatum, hβ, hl] using congrFun h β)
private theorem is_admissible_extension_zero (hτ : ∀ l, 0 < τ l) : IsAdmissibleExtension R τ 0 := by
  convert admissible_of_int_coords R hτ 0 using 1

variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g)
include hu hg

private theorem LatticeModel.finite_index_nonpos_of_le {S S' : W.𝔏} (h : S ≤ S') : W.finiteIndex u g S S' ≤ 0 :=
  (W.rel_bound u g S S' hu hg).trans (by rw [ValuedLattice.rel_eq_zero_of_le h, mul_zero])

end consistentBlockSum

section
variable {τ : Fin 7 → ℝ≥0} (W : LatticeModel X R τ) (s : InfiniteDepthScaling) (hτ : ∀ l, 0 < τ l) (hn : 0 < R.n)
include hτ hn

set_option linter.unusedSectionVars false in
theorem LatticeModel.ev_atom_t_mem_tight {z} (hz : IsAdmissibleExtension R τ z) {T : Finset (Fin 7)} (hT : T.Nonempty) (θ : ℝ) :
    W.ev s (.atom (.t z T θ)) ∈ W.Tight z := by
  rw [W.ev_atom]; simp only [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom]
  exact W.supMemTight z hz _ (W.infMemTight z hz _ (W.eval_mem_tight_of_generic_fiber_dist_bound hz (every_atom_generic_bound_M s _)) _ (W.val_nonempty_constraint_mem_tight s hn hz hT θ)) _
    (W.eval_mem_tight_of_generic_fiber_dist_bound hz (every_atom_generic_bound_witt_polynomial s hn))

set_option linter.unusedSectionVars false in
theorem LatticeModel.ev_atom_c_mem_tight {z} (hz : IsAdmissibleExtension R τ z) {ω : Fin 7 → ℝ≥0} (hω : ω ≠ 0) (γ : ℝ) :
    W.ev s (.atom (.c ω γ)) ∈ W.Tight z := by
  rw [W.ev_atom]; simp only [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom]
  exact W.supMemTight z hz _ (W.infMemTight z hz _ (W.eval_mem_tight_of_generic_fiber_dist_bound hz (every_atom_generic_bound_M s _)) _
    (W.eval_mem_tight_of_generic_fiber_dist_bound (x := .atom _) hz (generic_fiber_dist_bound_cut_out_in_weight s hn hω γ))) _ (W.eval_mem_tight_of_generic_fiber_dist_bound hz (every_atom_generic_bound_witt_polynomial s hn))

theorem LatticeModel.ev_up_mem_tight_zero {x : LatticeExpression (Constraint (CoordinateFamily ℤ))} (hx : x.everyAtom Constraint.withinBounds) : W.ev s (up _ x) ∈ W.Tight 0 := by
  have h0 : IsAdmissibleExtension R τ 0 := is_admissible_extension_zero hτ
  rw [W.ev_up_eq_eval_map_atoms]
  refine LatticeExpression.everyAtom.eval_mem2 _ (W.supMemTight 0 h0) (W.infMemTight 0 h0) (hx.mono ?_)
  rintro (⟨y, T, θ⟩ | ⟨ω, γ⟩) h
  · have := W.ev_atom_t_mem_tight s hτ hn (admissible_of_int_coords R hτ y) h.1 θ
    rwa [W.tight_zero] at this
  · obtain ⟨l, hl⟩ := h.2.1
    exact W.ev_atom_c_mem_tight s hτ hn h0 (fun h' => by simp [h'] at hl) γ

theorem LatticeModel.finite_index_last_slot_nonpos {u g z} (θ : ℝ) (hu : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R)
    (h2 : 2 * (Place2.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IsAdmissibleExtension R τ z) (e : z 6 = constantLift u) :
    W.finiteIndex u (g * s.N) (W.ev s (.atom (.t z {6} θ))) (W.ev s (up _ (EstimateParameters.o (g + θ)))) ≤ 0 := by
  have h0 : IsAdmissibleExtension R τ 0 := is_admissible_extension_zero hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.N_pos.le
  have hEvalEq : (s.slotSubsetStageDatum R.n (0 : CoordinateFamily IntegerSequence) {6} (g + θ)) =
      ⟨0, (s.slotSubsetStageDatum R.n z {6} θ).s, 0, (s.slotSubsetStageDatum R.n z {6} θ).β - g * s.N⟩ := by
    simp only [InfiniteDepthScaling.slotSubsetStageDatum, StageDatum.mk.injEq, true_and]; ring
  have hcon := W.con u (g * s.N) z (s.slotSubsetStageDatum R.n z {6} θ).s (s.slotSubsetStageDatum R.n z {6} θ).β hu hd h2 hg' hz e
    (fun b => by simp [InfiniteDepthScaling.slotSubsetStageDatum])
  rw [← hEvalEq] at hcon
  rw [up_o, W.ev_atom, W.ev_atom]; simp only [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom]
  set M := (s.M R.n).eval W.val
  set O := (s.CoordPolynomial R.n).eval W.val
  set A := W.val (s.slotSubsetStageDatum R.n z {6} θ)
  set B := W.val (s.slotSubsetStageDatum R.n (0 : CoordinateFamily IntegerSequence) {6} (g + θ))
  have hMTight : ∀ z, IsAdmissibleExtension R τ z → M ∈ W.Tight z := fun z hz => W.eval_mem_tight_of_generic_fiber_dist_bound hz (every_atom_generic_bound_M s _)
  have hATight : A ∈ W.Tight z := W.val_nonempty_constraint_mem_tight s hn hz (Finset.singleton_nonempty 6) θ
  have hBTight : B ∈ W.Tight 0 := W.val_nonempty_constraint_mem_tight s hn h0 (Finset.singleton_nonempty 6) _
  have k1_2 := W.supMono u _ z (M ⊓ B ⊔ O) hu hg' hz _ (W.infMemTight z hz _ (hMTight z hz) _ hATight) _ (W.eval_mem_tight_of_generic_fiber_dist_bound hz (every_atom_generic_bound_witt_polynomial s hn))
  have k2 := LatticeModel.finite_index_nonpos_of_le hu hg' (le_sup_right : O ≤ M ⊓ B ⊔ O)
  have hLower8 := W.finiteIndex_triangle u _ (M ⊓ A) (M ⊓ B) (M ⊓ B ⊔ O) hu hg'
  have hIndexSupLe := LatticeModel.finite_index_nonpos_of_le hu hg' (le_sup_left : M ⊓ B ≤ M ⊓ B ⊔ O)
  have hIndexLe7 := W.inf_bound u _ 0 (M ⊓ A) hu hg' h0 _ (hMTight 0 h0) _ hBTight
  have hIndexInfLe := LatticeModel.finite_index_nonpos_of_le hu hg' (inf_le_left : M ⊓ A ≤ M)
  have hTriangle5 := W.finiteIndex_triangle u _ (M ⊓ A) A B hu hg'
  have hIndexRight := LatticeModel.finite_index_nonpos_of_le hu hg' (inf_le_right : M ⊓ A ≤ A)
  have hRankLe : W.finiteIndex u (g * s.N) A B ≤ 0 := hcon
  linarith

omit hτ hn in
theorem LatticeModel.ev_le_eval_M (x : LatticeExpression (Constraint (CoordinateFamily IntegerSequence))) : W.ev s x ≤ (s.M R.n).eval W.val := by
  have hO : (s.CoordPolynomial R.n).eval W.val ≤ (s.M R.n).eval W.val := by
    simp only [InfiniteDepthScaling.CoordPolynomial, LatticeExpression.eval_inf]; exact inf_le_left
  induction x with
  | atom a =>
    rw [W.ev_atom]
    cases a <;> simp only [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom] <;> exact sup_le inf_le_left hO
  | sup x y hx hy => exact (W.ev_sup s x y).trans_le (sup_le hx hy)
  | inf x y hx hy =>
    have e : W.ev s (x ⊓ y) = W.ev s x ⊓ W.ev s y := by simp [LatticeModel.ev, LatticeExpression.compose_inf, LatticeExpression.eval_inf]
    exact e.trans_le (inf_le_of_left_le hx)

private theorem LatticeModel.finite_index_le_depth_mul_error {u g z} (θ : ℝ) (hu : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R)
    (h2 : 2 * (Place2.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IsAdmissibleExtension R τ z) (e : z 6 = constantLift u) {S S' H P K : W.𝔏} {r ρ : ℝ}
    (hSPrimeTight : S' ∈ W.Tight z) (hHTight : H ∈ W.Tight z) (hPTight : P ∈ W.Tight 0) (h₁ : ValuedLattice.rel S (S' ⊔ H) ≤ r)
    (h₂ : ValuedLattice.rel S' P ≤ ρ) (h₃ : ValuedLattice.rel S' (W.ev s (.atom (.t z {6} θ))) ≤ r) (hHLeK : H ≤ K)
    (hInfLe9 : P ⊓ W.ev s (up _ (EstimateParameters.o (g + θ))) ≤ K) :
    W.finiteIndex u (g * s.N) S K ≤ (Place2.fin u).depth R * (g * s.N) * (2 * r + ρ) := by
  have h0 : IsAdmissibleExtension R τ 0 := is_admissible_extension_zero hτ
  have hg' : 0 ≤ g * s.N := mul_nonneg hg s.N_pos.le
  have hDepthNonneg : 0 ≤ (Place2.fin u).depth R * (g * s.N) := mul_nonneg hd.le hg'
  set T := W.ev s (.atom (.t z {6} θ))
  set O := W.ev s (up _ (EstimateParameters.o (g + θ)))
  have hOTight : O ∈ W.Tight 0 := by
    simp only [O, up_o]; exact W.ev_atom_t_mem_tight s hτ hn h0 (Finset.singleton_nonempty 6) _
  have b : ∀ {X Y : W.𝔏} {t : ℝ}, ValuedLattice.rel X Y ≤ t → W.finiteIndex u (g * s.N) X Y ≤ (Place2.fin u).depth R * (g * s.N) * t :=
    fun h => (W.rel_bound u _ _ _ hu hg').trans (mul_le_mul_of_nonneg_left h hDepthNonneg)
  have k1_2 := W.finiteIndex_triangle u _ S (S' ⊔ H) K hu hg'
  have k2 := W.supMono u _ z K hu hg' hz _ hSPrimeTight _ hHTight
  have hLower8 := LatticeModel.finite_index_nonpos_of_le hu hg' hHLeK
  have hIndexSupLe := W.finiteIndex_triangle u _ S' (P ⊓ O) K hu hg'
  have hIndexLe7 := LatticeModel.finite_index_nonpos_of_le hu hg' hInfLe9
  have hIndexInfLe := W.inf_bound u _ 0 S' hu hg' h0 _ hPTight _ hOTight
  have hTriangle5 := W.finiteIndex_triangle u _ S' T O hu hg'
  have hIndexRight := W.finite_index_last_slot_nonpos s hτ hn θ hu hd h2 hg hz e
  have := b h₁; have := b h₂; have := b h₃
  linarith

omit hτ hn in
private theorem LatticeModel.rel_eval_le_weighted_depth_ratio {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ} {z} {ω : Fin 7 → ℝ≥0} {γ ρ : ℝ}
    {x y : LatticeExpression (Constraint (CoordinateFamily IntegerSequence))} (hu : ∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 ≤ g f)
    (hDisjoint7 : Pairwise fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f'))) (hz : IsAdmissibleExtension R τ z)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hOmegaNe2 : ω ≠ 0) (hGammaNonneg20 : 0 ≤ γ) (hγ : γ < ∑ f, (Place2.fin (u f)).depth R * g f)
    (hxTight : W.ev s x ∈ W.Tight z) (ty : W.ev s y ∈ W.Tight 0) (cut : W.ev s (.atom (.c ω γ)) ≤ W.ev s y)
    (rank_distance_b_c_bounds_and_depth : ∀ f, W.finiteIndex (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ (Place2.fin (u f)).depth R * (g f * s.N) * ρ) :
    ValuedLattice.rel (W.ev s x) (W.ev s y) ≤
      (∑ f, (Place2.fin (u f)).depth R * g f) / (∑ f, (Place2.fin (u f)).depth R * g f - γ) * ρ := by
  set D := ∑ f, (Place2.fin (u f)).depth R * g f
  have hN := s.N_pos
  have hSupInfLe : (W.ev s x ⊔ W.ev s y) ⊓ W.val ⟨0, 0, fun β => ω β.slot, γ * s.N⟩ ≤ W.ev s y := by
    refine le_trans ?_ cut
    rw [W.ev_atom]; simp only [InfiniteDepthScaling.S, LatticeExpression.eval_sup, LatticeExpression.eval_inf, LatticeExpression.eval_atom]
    exact le_sup_of_le_left (inf_le_inf_right _ (sup_le (W.ev_le_eval_M s x) (W.ev_le_eval_M s y)))
  have key := W.hFiniteEstimate u (fun f => g f * s.N) z ω (γ * s.N) (W.ev s x) (W.ev s y)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 hN.le⟩) hDisjoint7 hz hω hOmegaNe2 (mul_nonneg hGammaNonneg20 hN.le) hxTight ty
    ((W.ev_le_eval_M s x).trans (W.eval_M_le_val_zero_family s _)) hSupInfLe
  have hsum : ∑ f, (Place2.fin (u f)).depth R * (g f * s.N) = D * s.N := by
    simp only [D, Finset.sum_mul]; exact Finset.sum_congr rfl fun f _ => by ring
  have hSumLe : ∑ f, W.finiteIndex (u f) (g f * s.N) (W.ev s x) (W.ev s y) ≤ D * s.N * ρ := by
    calc _ ≤ ∑ f, (Place2.fin (u f)).depth R * (g f * s.N) * ρ := Finset.sum_le_sum fun f _ => rank_distance_b_c_bounds_and_depth f
      _ = D * s.N * ρ := by rw [← Finset.sum_mul, hsum]
  rw [hsum] at key
  have hk := key.trans hSumLe
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  exact le_of_mul_le_mul_right (by linarith) hN

end

section CMFieldProperties2
variable {k : EstimateParameters} (hk : k.ValidParams)
include hk
omit hk in
private theorem one_nonempty : one2.Nonempty := ⟨0, by simp [one2]⟩
omit hk in
private theorem every_atom_within_bounds_t {z : CoordinateFamily ℤ} {T : Finset (Fin 7)} (hT : T.Nonempty) {θ : ℝ} (h : 0 ≤ θ) :
    (LatticeExpression.atom (Constraint.t z T θ)).everyAtom Constraint.withinBounds := ⟨hT, h⟩
private theorem everyAtom_withinBounds_h : (k.h (V := CoordinateFamily ℤ)).everyAtom Constraint.withinBounds :=
  ⟨fun l => by fin_cases l <;> simp [EstimateParameters.tailWeights], ⟨4, by norm_num [EstimateParameters.tailWeights]⟩, hk.θ.le⟩
private theorem everyAtom_withinBounds_a (v : Fin 3) (e : ℕ) : (k.a v e).everyAtom Constraint.withinBounds := by
  simp only [EstimateParameters.a, LatticeExpression.everyAtom_supList, List.mem_map]
  refine ⟨every_atom_within_bounds_t one_nonempty (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact every_atom_within_bounds_t one_nonempty (by linarith [hk.θ])
private theorem everyAtom_withinBounds_d (v : Fin 3) : (k.d v).everyAtom Constraint.withinBounds := by
  simp only [EstimateParameters.d, LatticeExpression.everyAtom_supList, List.mem_map]
  refine ⟨every_atom_within_bounds_t Finset.univ_nonempty (by linarith [hk.θ]), ?_⟩
  rintro _ ⟨z, -, rfl⟩; exact every_atom_within_bounds_t Finset.univ_nonempty (by linarith [hk.θ])
private theorem everyAtom_withinBounds_kOne : k.k₁.everyAtom Constraint.withinBounds := by
  simp only [EstimateParameters.k₁, LatticeExpression.everyAtom_supList, List.mem_map, Finset.mem_toList]
  refine ⟨⟨everyAtom_withinBounds_h hk, fun l => by fin_cases l <;> simp [EstimateParameters.w₁, hk.alpha.2, hk.exponent9.2], ⟨1, by simpa [EstimateParameters.w₁] using hk.exponent9.1.le⟩,
    hk.γ₁⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have := (Finset.mem_filter.1 hq).2
  exact ⟨everyAtom_withinBounds_a hk _ _, every_atom_within_bounds_t (Finset.singleton_nonempty 6) (by linarith [hk.θ])⟩
private theorem everyAtom_withinBounds_kTwo : k.k₂.everyAtom Constraint.withinBounds := by
  simp only [EstimateParameters.k₂, LatticeExpression.everyAtom_supList, List.mem_map]
  refine ⟨⟨everyAtom_withinBounds_h hk, fun l => by fin_cases l <;> simp [EstimateParameters.w₂, hk.alpha.2, hk.exponent9.2], ⟨1, by simpa [EstimateParameters.w₂] using hk.exponent9.1.le⟩,
    hk.γ₂.1⟩, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  exact ⟨⟨everyAtom_withinBounds_kOne hk, everyAtom_withinBounds_d hk v⟩, every_atom_within_bounds_t (Finset.singleton_nonempty 6) (by linarith [hk.θ, hk.γ₂.1, hk.γ₂.2])⟩
private theorem tau_pos (l : Fin 7) : 0 < k.τ l := by
  have := hk.alpha.1; have := hk.exponent9.1
  fin_cases l <;> simp [EstimateParameters.τ] <;> first | assumption | exact lt_trans (by norm_num : (0 : ℝ≥0) < 1 / 2) ‹_›
omit hk in
private theorem tau_six_eq_three_halves : (k.τ 6 : ℝ) = 3 / 2 := by norm_num [EstimateParameters.τ]
omit hk in
private theorem tailWeights_ne_zero : EstimateParameters.tailWeights ≠ 0 := fun h => by simpa [EstimateParameters.tailWeights] using congrFun h 4
private theorem weight_one_ne_zero : k.w₁ ≠ 0 := fun h => by
  have := hk.exponent9.1; have h1 := congrFun h 1; simp [EstimateParameters.w₁] at h1; simp [h1] at this
private theorem weight_two_ne_zero : k.w₂ ≠ 0 := fun h => by
  have := hk.exponent9.1; have h1 := congrFun h 1; simp [EstimateParameters.w₂] at h1; simp [h1] at this

end CMFieldProperties2

section TightIndexBounds
variable {τ : Fin 7 → ℝ≥0} (W : LatticeModel X R τ) (s : InfiniteDepthScaling) (k : EstimateParameters)

private theorem LatticeModel.ev_components_le_kOne : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₁ k.γ₁)) ≤ W.ev s (up _ k.k₁) ∧ ∀ q ∈ k.types,
    W.ev s (up _ (k.a q.1 q.2)) ⊓ W.ev s (up _ (EstimateParameters.o (k.g q.2 + 4 * k.θ))) ≤ W.ev s (up _ k.k₁) := by
  have := W.ev_up_le_joinExpressions s (k.h ⊔ .atom (.c k.w₁ k.γ₁))
    (k.types.toList.map fun q => k.a q.1 q.2 ⊓ EstimateParameters.o (k.g q.2 + 4 * k.θ))
  refine ⟨by have h1 := this.1; rw [LatticeModel.ev_up_sup] at h1; exact h1, fun q hq => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩)
  rwa [LatticeModel.ev_up_inf] at this

private theorem LatticeModel.ev_components_le_kTwo : W.ev s k.h ⊔ W.ev s (.atom (.c k.w₂ k.γ₂)) ≤ W.ev s (up _ k.k₂) ∧ ∀ v ∈ [(1 : Fin 3), 2],
    W.ev s (up _ (k.k₁ ⊓ k.d v)) ⊓ W.ev s (up _ (EstimateParameters.o (k.g₂ + 2 * k.θ))) ≤ W.ev s (up _ k.k₂) := by
  have := W.ev_up_le_joinExpressions s (k.h ⊔ .atom (.c k.w₂ k.γ₂))
    ([(1 : Fin 3), 2].map fun v => k.k₁ ⊓ k.d v ⊓ EstimateParameters.o (k.g₂ + 2 * k.θ))
  refine ⟨by have h1 := this.1; rw [LatticeModel.ev_up_sup] at h1; exact h1, fun v hWitness => ?_⟩
  have := this.2 _ (List.mem_map.2 ⟨v, hWitness, rfl⟩)
  rwa [LatticeModel.ev_up_inf] at this

end TightIndexBounds

private theorem PowerFactorization.u_pos_and_le_c (h : errorSubspace R δ a b c) {r₀ : ℕ} (F : PowerFactorization R r₀ a b c) (f : F.ι) (i : ℕ) :
    0 < F.u f i ∧ F.u f i ≤ c i := by
  have key : ∀ v : Fin 3, 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
    have := h.pos i; have := h.add i
    intro v; fin_cases v <;> simp <;> omega
  obtain ⟨hp, hle⟩ := key (F.v f)
  rw [F.eq f i] at hp hle
  have he := (F.he f).1
  have hu : 0 < F.u f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_pow (by omega), zero_mul] at hp; omega
  have hu' : 0 < F.u' f i := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hp; omega
  refine ⟨hu, le_trans ?_ hle⟩
  calc F.u f i ≤ F.u f i ^ F.e f := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ hu'

variable (h : errorSubspace R δ a b c) {k : EstimateParameters} (hk : k.ValidParams) (ha : (Place2.fin a).depth R < k.alpha) (F : PowerFactorization R k.r₀ a b c)
  (hn : 0 < R.n) (W : LatticeModel X R k.τ)
include h hk ha hn

theorem exists_rel_bound_first_stage (hγ : k.γ₁ < ∑ f, (Place2.fin (F.u f)).depth R * k.g (F.e f)) : ∃ C ≥ 0, ∀ (s : InfiniteDepthScaling) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.auxiliaryConstraintPairs F, ValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    ValuedLattice.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r := by
  have hτ := tau_pos hk
  obtain ⟨h₁, -, hf, -⟩ := all_inputs_admissible h hk ha F
  set g' : F.ι → ℝ := fun f => max (k.g (F.e f)) 0
  set D := ∑ f, (Place2.fin (F.u f)).depth R * g' f
  have hD : k.γ₁ < D := hγ.trans_le (Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (le_max_left _ _) (F.ok f).2.le)
  have := hk.γ₁
  refine ⟨D / (D - k.γ₁) * 3, mul_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num),
    fun s r _ hq => ?_⟩
  have rank_distance_b_c_bounds_and_depth : ∀ f, W.finiteIndex (F.u f) (g' f * s.N) (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤
      (Place2.fin (F.u f)).depth R * (g' f * s.N) * (2 * r + r) := by
    intro f
    rcases lt_or_ge 0 (k.g (F.e f)) with hg | hg
    · rw [show g' f = k.g (F.e f) from max_eq_left hg.le]
      have hp : ∀ q ∈ k.factorConstraints F f, ValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
        simp only [EstimateParameters.auxiliaryConstraintPairs, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter]
        exact .inl (.inl ⟨f, ⟨Finset.mem_univ _, hg⟩, hq'⟩))
      have hTypeSpec := (h.depth_bounds_of_le_c (PowerFactorization.u_pos_and_le_c h F f)).2.2.1
      have hmem : (F.v f, F.e f) ∈ k.types := by simp [EstimateParameters.types, (F.he f).1, (F.he f).2, hg]
      refine W.finite_index_le_depth_mul_error s hτ hn (3 * k.θ + k.θ) (F.ok f).1 (F.ok f).2 (by rw [tau_six_eq_three_halves]; linarith) hg.le (hf f) rfl
        (S' := W.ev s (.atom (.t (alternatingTailWittFamily a b (F.u f) (F.u' f)) one2 (3 * k.θ + k.θ)))) (H := W.ev s k.h)
        (P := W.ev s (up _ (k.a (F.v f) (F.e f))))
        (W.ev_atom_t_mem_tight s hτ hn (hf f) one_nonempty _) (W.ev_atom_c_mem_tight s hτ hn (hf f) tailWeights_ne_zero _)
        (W.ev_up_mem_tight_zero s hτ hn (everyAtom_withinBounds_a hk _ _)) ?_
        (hp (.atom (.t (alternatingTailWittFamily a b (F.u f) (F.u' f)) one2 (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))) (by simp [EstimateParameters.factorConstraints]))
        (hp (.atom (.t (alternatingTailWittFamily a b (F.u f) (F.u' f)) one2 (3 * k.θ + k.θ)),
          .atom (.t (alternatingTailWittFamily a b (F.u f) (F.u' f)) {6} (3 * k.θ + k.θ))) (by simp [EstimateParameters.factorConstraints]))
        (le_sup_left.trans (W.ev_components_le_kOne s k).1) ?_
      · simpa only [LatticeModel.ev_sup] using
          hp (k.S₁ a b, .atom (.t (alternatingTailWittFamily a b (F.u f) (F.u' f)) one2 (3 * k.θ + k.θ)) ⊔ k.h) (by simp [EstimateParameters.factorConstraints])
      · rw [show k.g (F.e f) + (3 * k.θ + k.θ) = k.g (F.e f) + 4 * k.θ by ring]
        have h4 := (W.ev_components_le_kOne s k).2 (F.v f, F.e f) hmem
        exact h4
    · rw [show g' f = 0 from max_eq_right hg]; simpa using W.rel_bound (F.u f) 0 (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) (F.ok f).1 le_rfl
  have hω : ∀ l, k.w₁ l = k.τ l ∨ k.w₁ l = 0 ∧ z₁ a b l = 0 := by
    intro l; fin_cases l <;> simp [EstimateParameters.w₁, EstimateParameters.τ, z₁]
  have := W.rel_eval_le_weighted_depth_ratio s (u := F.u) (g := g') (fun f => ⟨(F.ok f).1, le_max_right _ _⟩) F.hDisjoint7 h₁ hω (weight_one_ne_zero hk) hk.γ₁
    hD (W.ev_atom_t_mem_tight s hτ hn h₁ one_nonempty _) (W.ev_up_mem_tight_zero s hτ hn (everyAtom_withinBounds_kOne hk))
    (le_sup_right.trans (W.ev_components_le_kOne s k).1) rank_distance_b_c_bounds_and_depth
  calc _ ≤ _ := this
    _ = _ := by ring

theorem exists_rel_bound_final_of_first {C : ℝ} (hC : 0 ≤ C) : ∃ C' ≥ 0, ∀ (s : InfiniteDepthScaling) (r : ℝ), 0 ≤ r →
    (∀ q ∈ k.auxiliaryConstraintPairs F, ValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r) →
    ValuedLattice.rel (W.ev s (k.S₁ a b)) (W.ev s (up _ k.k₁)) ≤ C * r →
    ValuedLattice.rel (W.ev s (k.mainConstraintPair a b).1) (W.ev s (k.mainConstraintPair a b).2) ≤ C' * r := by
  have hτ := tau_pos hk
  obtain ⟨-, h₂, -, hWitness⟩ := all_inputs_admissible h hk ha F
  obtain ⟨leftIndex3, hSlotCard, hSlotAux, hLabel, hRelation10⟩ := h.rank_distance_b_c_bounds_and_depth
  have hGammaTwo := hk.γ₂
  have hg₂ : 0 ≤ k.g₂ := hGammaTwo.1.trans hGammaTwo.2.le
  refine ⟨k.g₂ / (k.g₂ - k.γ₂) * (4 + C), mul_nonneg (div_nonneg hg₂ (by linarith)) (by linarith),
    fun s r _ hq hRel => ?_⟩
  have place_two : ∀ v ∈ [(1 : Fin 3), 2], (Place2.fin (![a, b, c] v)).withinBounds R → (Place2.fin (![a, b, c] v)).depth R = 1 / 2 →
      W.finiteIndex (![a, b, c] v) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
        (Place2.fin (![a, b, c] v)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro v hv' hu hd
    have hp : ∀ q ∈ k.termConstraints a b c v, ValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ r := fun q hq' => hq q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp [EstimateParameters.auxiliaryConstraintPairs, hq'])
    set atomFormula : LatticeExpression (Constraint (CoordinateFamily IntegerSequence)) := .atom (.t (repeatedPairWittFamily a b (![a, b, c] v)) Finset.univ (k.θ + k.θ))
    set T := W.ev s atomFormula
    have hK₁ : ValuedLattice.rel T (W.ev s (up _ k.k₁)) ≤ r + C * r := by
      have hRelLe : ValuedLattice.rel T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) ≤ r := by
        have := hp (atomFormula, .atom (.t (z₁ a b) one2 (k.θ + k.θ + k.θ)) ⊔ k.h) (by simp [atomFormula, EstimateParameters.termConstraints])
        rwa [LatticeModel.ev_sup, show k.θ + k.θ + k.θ = 3 * k.θ by ring] at this
      have hh : ValuedLattice.rel (W.ev s k.h) (W.ev s (up _ k.k₁)) = 0 :=
        ValuedLattice.rel_eq_zero_of_le (le_sup_left.trans (W.ev_components_le_kOne s k).1)
      linarith [ValuedLattice.rel_triangle T (W.ev s (k.S₁ a b) ⊔ W.ev s k.h) (W.ev s (up _ k.k₁)),
        ValuedLattice.rel_sup_left_le2 (W.ev s (k.S₁ a b)) (W.ev s k.h) (W.ev s (up _ k.k₁))]
    refine W.finite_index_le_depth_mul_error s hτ hn (k.θ + k.θ) hu (by rw [hd]; norm_num) (by rw [tau_six_eq_three_halves, hd]; norm_num) hg₂ (hWitness v) rfl
      (S' := T) (H := W.ev s k.h) (P := W.ev s (up _ (k.k₁ ⊓ k.d v)))
      (W.ev_atom_t_mem_tight s hτ hn (hWitness v) Finset.univ_nonempty _) (W.ev_atom_c_mem_tight s hτ hn (hWitness v) tailWeights_ne_zero _)
      (W.ev_up_mem_tight_zero s hτ hn ⟨everyAtom_withinBounds_kOne hk, everyAtom_withinBounds_d hk v⟩) ?_ ?_
      (hp (atomFormula, .atom (.t (repeatedPairWittFamily a b (![a, b, c] v)) {6} (k.θ + k.θ))) (by simp [atomFormula, EstimateParameters.termConstraints]))
      (le_sup_left.trans (W.ev_components_le_kTwo s k).1) ?_
    · simpa only [LatticeModel.ev_sup] using hp (k.S₂ a b, atomFormula ⊔ k.h) (by simp [atomFormula, EstimateParameters.termConstraints])
    · rw [LatticeModel.ev_up_inf]
      linarith [ValuedLattice.rel_inf_right_le2 T (W.ev s (up _ k.k₁)) (W.ev s (up _ (k.d v))),
        hp (atomFormula, up _ (k.d v)) (by simp [atomFormula, EstimateParameters.termConstraints])]
    · rw [show k.g₂ + (k.θ + k.θ) = k.g₂ + 2 * k.θ by ring]
      exact (W.ev_components_le_kTwo s k).2 v hv'
  let u : Fin 2 → ℕ → ℕ := ![b, c]
  have hD : ∑ f, (Place2.fin (u f)).depth R * k.g₂ = k.g₂ := by
    simp [Fin.sum_univ_two, u, hSlotAux, hLabel]; ring
  have hDisjoint7 : Pairwise fun f f' : Fin 2 => (Place2.fin (u f)).IsCoprime2 R (.fin (u f')) := by
    have hCoprimeSymm : (Place2.fin c).IsCoprime2 R (.fin b) := by simp only [Place2.IsCoprime2] at hRelation10 ⊢; exact hRelation10.mono fun i h => h.symm
    intro f f' hNe; fin_cases f <;> fin_cases f' <;> simp_all [u]
  have hω : ∀ l, k.w₂ l = k.τ l ∨ k.w₂ l = 0 ∧ z₂ a b l = 0 := by
    intro l; fin_cases l <;> simp [EstimateParameters.w₂, EstimateParameters.τ, z₂]
  have rank_distance_b_c_bounds_and_depth : ∀ f, W.finiteIndex (u f) (k.g₂ * s.N) (W.ev s (k.S₂ a b)) (W.ev s (up _ k.k₂)) ≤
      (Place2.fin (u f)).depth R * (k.g₂ * s.N) * (2 * r + (r + C * r + r)) := by
    intro f; fin_cases f
    · exact place_two 1 (by simp) leftIndex3 hSlotAux
    · exact place_two 2 (by simp) hSlotCard hLabel
  have := W.rel_eval_le_weighted_depth_ratio s (u := u) (g := fun _ => k.g₂) (fun f => ⟨by fin_cases f <;> assumption, hg₂⟩) hDisjoint7 h₂ hω
    (weight_two_ne_zero hk) hGammaTwo.1 (by rw [hD]; exact hGammaTwo.2) (W.ev_atom_t_mem_tight s hτ hn h₂ Finset.univ_nonempty _)
    (W.ev_up_mem_tight_zero s hτ hn (everyAtom_withinBounds_kTwo hk)) (le_sup_right.trans (W.ev_components_le_kTwo s k).1) rank_distance_b_c_bounds_and_depth
  rw [hD] at this
  calc _ ≤ _ := this
    _ = _ := by ring

end AuxiliaryTheory.CoordinateModels
