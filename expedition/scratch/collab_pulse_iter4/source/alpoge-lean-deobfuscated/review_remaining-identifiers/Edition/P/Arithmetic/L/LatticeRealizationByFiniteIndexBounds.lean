/- Reading edition
Combines tightness of constraint evaluations, finite index monotonicity and singleton
constraint estimates to prove the lattice realization inequality for a list of places.
-/

import P.Arithmetic.D.DimensionComparisonAndRuleTransfer

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open AuxiliaryTheory.CoordinateModels (LatticeExpression PrimePowerPredicate InfiniteDepthScaling)

namespace LatticeRealizationBounds
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def GenericFiberDistBound {A : Type} [Zero A] (x : StageDatum dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.SlotIndex

section Fix
variable (s : InfiniteDepthScaling) {A : Type} [Zero A]

theorem volume_admissible (β : SignedDigitExpansion dep) (α : ℝ) : GenericFiberDistBound (InfiniteDepthScaling.volume3 dep β α : StageDatum dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [InfiniteDepthScaling.volume3])⟩

theorem slot_cell_atoms_admissible (β : SignedDigitExpansion dep) : (InfiniteDepthScaling.slotCell dep s β : LatticeExpression (StageDatum dep A)).everyAtom GenericFiberDistBound :=
  ⟨volume_admissible .., rfl, by simp [Pi.le_def], .inr (by simp)⟩

theorem weight_stage_admissible {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    GenericFiberDistBound (InfiniteDepthScaling.cut2 dep s ω γ : StageDatum dep A) := by
  exact ⟨rfl, by simp [InfiniteDepthScaling.cut2, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩

theorem base_atoms_admissible (β₀ : SignedDigitExpansion dep) : (InfiniteDepthScaling.M dep s : LatticeExpression (StageDatum dep A)).everyAtom GenericFiberDistBound := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold ArithmeticCore.G.InfiniteDepthScaling.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (LatticeExpression.everyAtom_infList ..).2 ⟨slot_cell_atoms_admissible .., List.forall_mem_map.2 fun _ _ => slot_cell_atoms_admissible ..⟩

theorem cutoff_atoms_admissible (β₀ : SignedDigitExpansion dep) : (InfiniteDepthScaling.CoordPolynomial dep s : LatticeExpression (StageDatum dep A)).everyAtom GenericFiberDistBound :=
  ⟨base_atoms_admissible s β₀, (LatticeExpression.everyAtom_supList ..).2 ⟨weight_stage_admissible s (l := SignedDigitExpansion.slot β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => volume_admissible ..⟩⟩
end Fix

theorem finite_coprime_symm {R : GrowthScale} {u v : ℕ → ℕ} (h : (Place2.fin u).IsCoprime2 R (.fin v)) : (Place2.fin v).IsCoprime2 R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm

theorem sum_fin_get_eq_map_sum {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_get_eq_map_sum F l]; simp

section Setup2
variable {X : PrimePowerPredicate} {R : GrowthScale} {τ : ι → ℝ≥0} (W : InfiniteDepthModel dep X R τ) (s : InfiniteDepthScaling)

theorem eval_compose_eq {V : Type} (Y : V → ι → IntegerSequence) (x : LatticeExpression (Constraint ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := LatticeExpression.eval_compose _ _ _

theorem eval_atom_t {V : Type} (Y : V → ι → IntegerSequence) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (InfiniteDepthScaling.M dep s (V := ι → IntegerSequence)).eval W.val ⊓
      W.val (InfiniteDepthScaling.slotSubsetStageDatum dep s (Y z) T θ) ⊔ (InfiniteDepthScaling.CoordPolynomial dep s (V := ι → IntegerSequence)).eval W.val := rfl

theorem eval_le_base {V : Type} (Y : V → ι → IntegerSequence) (x : LatticeExpression (Constraint ι V)) :
    W.eval s Y x ≤ (InfiniteDepthScaling.M dep s (V := ι → IntegerSequence)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem base_le_single_corner (β : SignedDigitExpansion dep) :
    (InfiniteDepthScaling.M dep s (V := ι → IntegerSequence)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold ArithmeticCore.G.InfiniteDepthScaling.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (LatticeExpression.le_infList_eval_iff W.val).1
      (le_refl ((LatticeExpression.infList (InfiniteDepthScaling.slotCell dep s β') (l.map (InfiniteDepthScaling.slotCell dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right

theorem base_le_weighted_corner (t : SignedDigitExpansion dep → ℝ≥0) : (InfiniteDepthScaling.M dep s (V := ι → IntegerSequence)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => base_le_single_corner W s β

theorem eval_mem_tight_of_admissible_atoms {z} (hz : Admissible3 R τ z) {x : LatticeExpression (StageDatum dep (ι → IntegerSequence))} (hx : x.everyAtom GenericFiberDistBound) :
    x.eval W.val ∈ W.Tight z := by
  refine LatticeExpression.everyAtom.eval_mem2 _ (W.supMemTight z hz) (W.infMemTight z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.val_mem_tight ⟨z, σ, t, β⟩ hz hp

theorem translation_stage_weights_ne_zero {z : ι → IntegerSequence} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (InfiniteDepthScaling.slotSubsetStageDatum dep s z T θ).SlotIndex :=
  .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1

theorem translation_stage_mem_tight {z : ι → IntegerSequence} (hz : Admissible3 R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (InfiniteDepthScaling.slotSubsetStageDatum dep s z T θ) ∈ W.Tight z :=
  W.val_mem_tight _ hz (translation_stage_weights_ne_zero s hl hd θ)

section LayeredIndex
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (Place2.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g)
include hu hg

theorem finite_index_nonpos_of_le {S S' : W.𝔏} (h : S ≤ S') : W.finiteIndex u g S S' ≤ 0 := by
  simpa only [ValuedLattice.rel_eq_zero_of_le h, mul_zero] using W.rel_bound u g S S' hu hg

theorem finite_index_mono_left {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.finiteIndex u g S₁ S' ≤ W.finiteIndex u g S₂ S' := by
  linarith [W.finiteIndex_triangle u g S₁ S₂ S' hu hg, finite_index_nonpos_of_le hu hg h]

theorem finite_index_antitone_right (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.finiteIndex u g S S₂ ≤ W.finiteIndex u g S S₁ := by
  linarith [W.finiteIndex_triangle u g S S₁ S₂ hu hg, finite_index_nonpos_of_le hu hg h]
end LayeredIndex

theorem singleton_shift_finite_index_nonpos {V : Type} (Y : V → ι → IntegerSequence) (z o : V) {ϖ : ι} (hCoordinateDependence : dep ϖ = 1) (β₀ : SignedDigitExpansion dep)
    (h0 : Admissible3 R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (Place2.fin u).IsAdmissiblePlace R)
    (hd : 0 < (Place2.fin u).depth R) (h2 : 2 * (Place2.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : Admissible3 R τ (Y z))
    (e : Y z ϖ = asIntegerSequence u) :
    W.finiteIndex u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.N_pos.le
  have hϖ : 0 < dep ϖ := by omega
  have hMemSingleton : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.finiteIndex u (g * s.N) (W.val (InfiniteDepthScaling.slotSubsetStageDatum dep s (Y z) {ϖ} θ))
      (W.val (InfiniteDepthScaling.slotSubsetStageDatum dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if SignedDigitExpansion.slot β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((coordinateCountOverSlots dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ hCoordinateDependence hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (coordinateCountOverSlots dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = coordinateCountOverSlots dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [eval_atom_t W s, eval_atom_t W s, ho]
  have hEvalTight : ∀ {w}, Admissible3 R τ w → (InfiniteDepthScaling.M dep s (V := ι → IntegerSequence)).eval W.val ∈ W.Tight w :=
    fun hw => eval_mem_tight_of_admissible_atoms W hw (base_atoms_admissible s β₀)
  have hTight : ∀ {w}, Admissible3 R τ w → (InfiniteDepthScaling.CoordPolynomial dep s (V := ι → IntegerSequence)).eval W.val ∈ W.Tight w :=
    fun hw => eval_mem_tight_of_admissible_atoms W hw (cutoff_atoms_admissible s β₀)
  set M := (InfiniteDepthScaling.M dep s (V := ι → IntegerSequence)).eval W.val
  set O := (InfiniteDepthScaling.CoordPolynomial dep s (V := ι → IntegerSequence)).eval W.val
  set singleVal := W.val (InfiniteDepthScaling.slotSubsetStageDatum dep s (Y z) {ϖ} θ)
  set Y' := W.val (InfiniteDepthScaling.slotSubsetStageDatum dep s 0 {ϖ} (g + θ))
  have split := W.supMono u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ singleVal)
    (W.infMemTight _ hz _ (hEvalTight hz) _ (translation_stage_mem_tight W s hz hMemSingleton hϖ θ)) O (hTight hz)
  have meet := W.inf_bound u _ 0 (M ⊓ singleVal) hu hG h0 M (hEvalTight h0) Y' (translation_stage_mem_tight W s h0 hMemSingleton hϖ _)
  linarith [finite_index_nonpos_of_le hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), finite_index_nonpos_of_le hu hG (inf_le_left : M ⊓ singleVal ≤ M),
    finite_index_antitone_right hu hG (M ⊓ singleVal) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    finite_index_mono_left hu hG (inf_le_right : M ⊓ singleVal ≤ singleVal) Y']

theorem stageFactor {V : Type} (Y : V → ι → IntegerSequence) (z o : V) {ϖ : ι} (hCoordinateDependence : dep ϖ = 1) (β₀ : SignedDigitExpansion dep)
    (h0 : Admissible3 R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (Place2.fin u).IsAdmissiblePlace R)
    (hd : 0 < (Place2.fin u).depth R) (h2 : 2 * (Place2.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : Admissible3 R τ (Y z))
    (e : Y z ϖ = asIntegerSequence u) {S P K : W.𝔏} (hPTight2 : P ∈ W.Tight 0)
    (hTight : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (LocalApproximation : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) :
    W.finiteIndex u (g * s.N) S K ≤
      (Place2.fin u).depth R * (g * s.N) * (ValuedLattice.rel S P + ValuedLattice.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.N_pos.le
  have con := singleton_shift_finite_index_nonpos W s Y z o hCoordinateDependence β₀ h0 ho θ hu hd h2 hg hz e
  linarith [finite_index_antitone_right hu hG S LocalApproximation, W.inf_bound u _ 0 S hu hG h0 P hPTight2 _ hTight, W.rel_bound u _ S P hu hG,
    W.finiteIndex_triangle u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG,
    W.rel_bound u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end Setup2
end LatticeRealizationBounds

theorem lattice_realization (X : PrimePowerPredicate) : RuleEvaluationBound X := by
  intro R ι _ _ dep τ W s k V Y o small r hNonempty hCoordinateDependence hτ hadm hYNonneg hUpper hS hK hω hLabelBound hAux
  have hDepPos : ∀ l, 0 < dep l := fun l => (hCoordinateDependence l).1
  obtain ⟨l₀⟩ := hNonempty
  have β₀ : SignedDigitExpansion dep := ⟨(l₀, 0), hDepPos l₀⟩
  have h0 : Admissible3 R τ 0 := by rw [← hYNonneg]; exact hadm o
  have hN := s.N_pos
  have hAtomTight : ∀ a : Constraint ι V, a.withinBounds k → a.Support2 small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok hBounds2
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [LatticeRealizationBounds.eval_atom_t W s]
      exact W.supMemTight 0 h0 _ (W.infMemTight 0 h0 _ (LatticeRealizationBounds.eval_mem_tight_of_admissible_atoms W h0 (LatticeRealizationBounds.base_atoms_admissible s β₀)) _
        (W.val_mem_tight_zero (InfiniteDepthScaling.slotSubsetStageDatum dep s (Y v) T θ) (hUpper v hBounds2) (LatticeRealizationBounds.translation_stage_weights_ne_zero s hl (hDepPos l) θ))) _
        (LatticeRealizationBounds.eval_mem_tight_of_admissible_atoms W h0 (LatticeRealizationBounds.cutoff_atoms_admissible s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have hOmegaNeZero : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact LatticeRealizationBounds.eval_mem_tight_of_admissible_atoms W h0 (x := InfiniteDepthScaling.S dep s (mapConstraint Y (.c ω γ)))
        ⟨⟨LatticeRealizationBounds.base_atoms_admissible s β₀, LatticeRealizationBounds.weight_stage_admissible s hOmegaNeZero (hDepPos l) γ⟩, LatticeRealizationBounds.cutoff_atoms_admissible s β₀⟩
  have hEvalTightZero : ∀ x : LatticeExpression (Constraint ι V), x.everyAtom (fun a => a.withinBounds k ∧ a.Support2 small) → W.eval s Y x ∈ W.Tight 0 :=
    fun x hx => by
      rw [LatticeRealizationBounds.eval_compose_eq W s Y x]
      exact LatticeExpression.everyAtom.eval_mem2 _ (W.supMemTight 0 h0) (W.infMemTight 0 h0) (hx.mono fun a ha => hAtomTight a ha.1 ha.2)
  obtain ⟨hKc, hKRest⟩ := (LatticeExpression.everyAtom_supList _ _ _).1 hK
  obtain ⟨-, ⟨hKcLeft, hLinearEq⟩, hKcAux, -⟩ := hKc.1
  have hROmegaNeZero : r.ω ≠ 0 := fun e => by rw [e] at hLinearEq; norm_num at hLinearEq
  obtain ⟨⟨hSLeft, hSRight⟩, -, -⟩ := hS
  have hz := hadm r.z
  have hSTight : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [LatticeRealizationBounds.eval_atom_t W s]
    exact W.supMemTight _ hz _ (W.infMemTight _ hz _ (LatticeRealizationBounds.eval_mem_tight_of_admissible_atoms W hz (LatticeRealizationBounds.base_atoms_admissible s β₀)) _
      (LatticeRealizationBounds.translation_stage_mem_tight W s hz hSRight (hDepPos hSLeft) _)) _ (LatticeRealizationBounds.eval_mem_tight_of_admissible_atoms W hz (LatticeRealizationBounds.cutoff_atoms_admissible s β₀))
  have hsup := (LatticeExpression.supList_eval_le_iff (fun a => W.eval s Y (.atom a)) (x₀ := LatticeExpression.atom (Constraint.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ LatticeExpression.atom (Constraint.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [LatticeRealizationBounds.eval_compose_eq W s Y (r.K o)]
    exact hsup.1
  have hInfLe6 : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (SignedDigitExpansion.slot β), r.γ * s.N⟩ ≤
      W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (LatticeRealizationBounds.eval_le_base W s Y _) (LatticeRealizationBounds.eval_le_base W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have hPairwiseDisj : Pairwise fun f f' : Fin r.pl.length =>
      (Place2.fin (naturalCoordinateSequence Y r.z r.pl[f].ϖ)).IsCoprime2 R (.fin (naturalCoordinateSequence Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 hAux i j i.2 j.2 h
    · exact LatticeRealizationBounds.finite_coprime_symm (List.pairwise_iff_getElem.1 hAux j i j.2 i.2 h)
  have L := W.hFiniteEstimate (κ := Fin r.pl.length) (fun f => naturalCoordinateSequence Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(hLabelBound _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (hLabelBound _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    hPairwiseDisj hz hω hROmegaNeZero (mul_nonneg hKcAux hN.le) hSTight (hEvalTightZero _ hK)
    ((LatticeRealizationBounds.eval_le_base W s Y _).trans (LatticeRealizationBounds.base_le_weighted_corner W s _)) hInfLe6
  have hPieceBound : ∀ f : Fin r.pl.length, W.finiteIndex (naturalCoordinateSequence Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (Place2.fin (naturalCoordinateSequence Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨hLabelHead, hg, hpos, hLabelAux, hRel, h2⟩ := hLabelBound _ mem
    have hMapMem := hKRest _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = asIntegerSequence (naturalCoordinateSequence Y r.z r.pl[f].ϖ) :=
      funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have LocalApproximation : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [LatticeRealizationBounds.eval_compose_eq W s Y r.pl[f].P, LatticeRealizationBounds.eval_compose_eq W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact LatticeRealizationBounds.stageFactor W s Y r.z o hLabelHead β₀ h0 hYNonneg r.θ hLabelAux hRel h2 hg hz e (hEvalTightZero _ hMapMem.1) (hEvalTightZero _ hMapMem.2) LocalApproximation
  have L2 := L.trans (Finset.sum_le_sum fun f _ => hPieceBound f)
  have e1 : ∑ f : Fin r.pl.length, (Place2.fin (naturalCoordinateSequence Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← LatticeRealizationBounds.sum_fin_get_eq_map_sum (fun f => (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (Place2.fin (naturalCoordinateSequence Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) =
      (r.pl.map fun f => (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).depth R * f.g *
        (ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← LatticeRealizationBounds.sum_fin_get_eq_map_sum (fun f => (Place2.fin (naturalCoordinateSequence Y r.z f.ϖ)).depth R * f.g *
        (ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          ValuedLattice.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end ArithmeticCore.G
