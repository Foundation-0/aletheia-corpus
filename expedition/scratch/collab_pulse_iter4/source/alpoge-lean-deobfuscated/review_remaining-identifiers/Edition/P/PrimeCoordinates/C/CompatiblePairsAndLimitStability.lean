/- Reading edition
Proves finitaryGL transport from (f 0, h 0) to (F v, H φ) when φ v ≠ 0, orthogonality
and box-sum interchange for compatible filtration pairs, EquivariantDimensionMap
box-sum preservation under step cancellation, and limit stability of compatibility.
-/

module

public import P.PrimeCoordinates.C.CompatibleVectorHyperplaneSystems
public import P.PrimeCoordinates.C.CoordinateDualityAndProjectiveReflection
import P.Auxiliary.O.OrthogonalBoxCancellation
import P.Filtrations.O.OppositeFiltrationSumCompatibility
import P.Auxiliary.O.OppositeFiltrationsAndStepDistances

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PairCompatibility
open MetricCone EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K}
variable {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N} {X Y : EquivariantFiltrationPair a}

theorem transfer_smul {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (t : ℝ≥0) (x : M.F) :
    a.toFiltration3 g (t • x) = t • a.toFiltration3 g x := isoTransfer_smul _ _ t x
theorem transfer_box {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (x y : M.F) :
    a.toFiltration3 g (x ⊞₂ y) = a.toFiltration3 g x ⊞₂ a.toFiltration3 g y := isoTransfer_add _ _ x y
theorem continuous_toFiltration {G : Type} [Group G] (a : GroupAction2 G M) (g : G) : Continuous (a.toFiltration3 g) :=
  (isometry_mapFiltration _ _).continuous

theorem exists_gl_transport_F_H {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) :
    ∃ g : finitaryGL p, ∀ X : EquivariantFiltrationPair a, X.F v = a.toFiltration3 g (X.f 0) ∧ X.H φ = a.toFiltration3 g (X.h 0) := by
  obtain ⟨g, hWitness, hg⟩ := exists_gl_map_basis_and_normalized_dual hφ h
  refine ⟨g, fun X => ⟨by rw [X.F_equivariant g _ (e_ne_zero2 0), hWitness], ?_⟩⟩
  rw [X.G_equivariant g _ (admissible_coordForm 0), ← X.H_smul_invariant _ φ (inv_ne_zero h), ← hg]

theorem coordForm_e_ne_zero (i : ℕ) : coordForm2 p i (e p i) ≠ 0 := by simp
theorem isOpposite_f_h (X : EquivariantFiltrationPair a) (i : ℕ) : Filtration2.IsOpposite (X.f i) (X.h i) := X.isOpposite_F_H (admissible_coordForm i) (coordForm_e_ne_zero i)
theorem cancelsAt_f_of_compatible (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i (X.f j) :=
  h.cancelsOnSteps_F (admissible_coordForm i) (coordForm_e_ne_zero i) (e_ne_zero2 j) <|
    (eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem cancelsAt_h_of_compatible (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i (X.h j) :=
  h.cancelsOnSteps_H (admissible_coordForm i) (coordForm_e_ne_zero i) (admissible_coordForm j) <|
    (eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
theorem gram_f_h_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.f i) (Y.h j) = 0 := by
  rw [h.gram_F_H_of_ne_zero (admissible_coordForm j) (e_ne_zero2 i), ite_eq_left (by simp [hij.symm])]
theorem gram_h_f_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.h i) (Y.f j) = 0 := by
  rw [inner_comm, gram_f_h_eq_zero_of_ne h.symm hij.symm]
theorem gram_f_f_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.f i) (Y.f j) = 0 := by
  have := (isOpposite_f_h Y j).inner_opposite_eq_neg (cancelsAt_f_of_compatible h j i)
  rw [gram_f_h_eq_zero_of_ne h hij] at this
  exact neg_eq_zero.1 this.symm
theorem gram_h_h_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.h i) (Y.h j) = 0 := by
  rw [(isOpposite_f_h Y j).inner_opposite_eq_neg (cancelsAt_h_of_compatible h j i), gram_h_f_eq_zero_of_ne h hij, neg_zero]

section Two
variable {L : Type*} [CompleteValuedLattice L] {n n' m m' x y : Filtration2 L} (hn : Filtration2.IsOpposite n n') (hm : Filtration2.IsOpposite m m')
  (hCancelsMN : Filtration2.CancelsOnSteps m m' n) (hCancelsNX : Filtration2.CancelsOnSteps n n' x) (ny : Filtration2.CancelsOnSteps n n' y) (hCancelsMX : Filtration2.CancelsOnSteps m m' x)
  (my : Filtration2.CancelsOnSteps m m' y)
include hn hm hCancelsMN hCancelsNX ny hCancelsMX my
theorem box_box_interchange : (n ⊞₂ m) ⊞₂ (x ⊞₂ y) = (n ⊞₂ x) ⊞₂ (m ⊞₂ y) := by
  rw [box_comm n x, box_comm m y, box_comm (n ⊞₂ m),
    PairingSumZero.box_box_comm2 hn hm (hn.pairingSumZero_of_cancelsOnSteps hCancelsNX) (hn.pairingSumZero_of_cancelsOnSteps ny) (hm.pairingSumZero_of_cancelsOnSteps hCancelsMX) (hm.pairingSumZero_of_cancelsOnSteps my) (hm.pairingSumZero_of_cancelsOnSteps hCancelsMN)]
theorem gram_box_box_eq_zero (h₁ : pairing2 n x = 0) (h₂ : pairing2 n y = 0) (h₃ : pairing2 m x = 0) (h₄ : pairing2 m y = 0) :
    pairing2 (n ⊞₂ m) (x ⊞₂ y) = 0 := by
  rw [inner_comm, hm.inner_box_right_of_cancelsOnSteps hCancelsMN (hm.compatible_box hCancelsMX my), inner_comm _ n, inner_comm _ m, hn.inner_box_of_compatible hCancelsNX ny,
    hm.inner_box_of_compatible hCancelsMX my, h₁, h₂, h₃, h₄]
  simp
end Two

theorem box_interchange_F_F (h : Compatible3 X Y) {u v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hu : φ u ≠ 0) (hvSpec : v ≠ 0)
    (h₀ : φ v = 0) : (X.F u ⊞₂ Y.F u) ⊞₂ (X.F v ⊞₂ Y.F v) = (X.F u ⊞₂ X.F v) ⊞₂ (Y.F u ⊞₂ Y.F v) :=
  box_box_interchange (X.isOpposite_F_H hφ hu) (Y.isOpposite_F_H hφ hu)
    (h.cancelsOnSteps_F hφ hu (fun e => hu (by simp [e])) (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.compatible_refl.cancelsOnSteps_F hφ hu hvSpec (.inl h₀)) (h.symm.cancelsOnSteps_F hφ hu hvSpec (.inl h₀)) (h.cancelsOnSteps_F hφ hu hvSpec (.inl h₀))
    (Y.compatible_refl.cancelsOnSteps_F hφ hu hvSpec (.inl h₀))
theorem box_interchange_H_H (h : Compatible3 X Y) {u : CoordSpace p} {φ ψ : CoordDual p} (hφ : IsAdmissibleForm p φ) (hu : φ u ≠ 0)
    (hψ : IsAdmissibleForm p ψ) (h₀ : ψ u = 0) :
    (X.H φ ⊞₂ Y.H φ) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.H φ ⊞₂ X.H ψ) ⊞₂ (Y.H φ ⊞₂ Y.H ψ) :=
  box_box_interchange (X.isOpposite_F_H hφ hu).symm (Y.isOpposite_F_H hφ hu).symm
    (h.cancelsOnSteps_H hφ hu hφ (.inr ⟨1, (one_smul _ _).symm⟩)).symm
    (X.compatible_refl.cancelsOnSteps_H hφ hu hψ (.inl h₀)).symm (h.symm.cancelsOnSteps_H hφ hu hψ (.inl h₀)).symm
    (h.cancelsOnSteps_H hφ hu hψ (.inl h₀)).symm (Y.compatible_refl.cancelsOnSteps_H hφ hu hψ (.inl h₀)).symm
theorem box_interchange_F_H (h : Compatible3 X Y) {u : CoordSpace p} {ψ : CoordDual p} (hu : u ≠ 0) (hψ : IsAdmissibleForm p ψ) (h₀ : ψ u = 0) :
    (X.F u ⊞₂ Y.F u) ⊞₂ (X.H ψ ⊞₂ Y.H ψ) = (X.F u ⊞₂ X.H ψ) ⊞₂ (Y.F u ⊞₂ Y.H ψ) := by
  obtain ⟨i, hi⟩ := exists_coordForm_ne_zero hu
  have hφ := admissible_coordForm (p := p) i
  exact box_box_interchange (X.isOpposite_F_H hφ hi) (Y.isOpposite_F_H hφ hi) (h.cancelsOnSteps_F hφ hi hu (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.compatible_refl.cancelsOnSteps_H hφ hi hψ (.inl h₀)) (h.symm.cancelsOnSteps_H hφ hi hψ (.inl h₀)) (h.cancelsOnSteps_H hφ hi hψ (.inl h₀))
    (Y.compatible_refl.cancelsOnSteps_H hφ hi hψ (.inl h₀))

theorem dist_h_eq_dist_f_of_compatible (h : Compatible3 X Y) : dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.isOpposite_base.dist_eq2 Y.isOpposite_base (cancelsAt_h_of_compatible h 0 0) (cancelsAt_f_of_compatible h.symm 0 0)

section DimensionPreservingMap
variable (d : EquivariantDimensionMap a b) (hX : Filtration2.IsOpposite (d.toFiltration3 (X.f 0)) (d.toFiltration3 (X.h 0)))
include hX
theorem isOpposite_map_F_H {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) :
    Filtration2.IsOpposite (d.toFiltration3 (X.F v)) (d.toFiltration3 (X.H φ)) := by
  obtain ⟨g, hg⟩ := exists_gl_transport_F_H (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.toFiltration_equivariant, d.toFiltration_equivariant]
  exact (mapFiltration_isOpposite_iff _ _).2 hX
theorem map_box_F_of_cancels {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : Filtration2.CancelsOnSteps (X.F v) (X.H φ) z) : d.toFiltration3 (z ⊞₂ X.F v) = d.toFiltration3 z ⊞₂ d.toFiltration3 (X.F v) :=
  toFiltration_box_of_gram_le d.toDimensionPreservingMap (map_cancellation_and_gram d.toDimensionPreservingMap (isOpposite_map_F_H d hX hφ h) hz).2.1.le
theorem map_box_H_of_cancels {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) {z : M.F}
    (hz : Filtration2.CancelsOnSteps (X.F v) (X.H φ) z) : d.toFiltration3 (z ⊞₂ X.H φ) = d.toFiltration3 z ⊞₂ d.toFiltration3 (X.H φ) :=
  toFiltration_box_of_gram_le d.toDimensionPreservingMap (map_cancellation_and_gram d.toDimensionPreservingMap (isOpposite_map_F_H d hX hφ h) hz).2.2.le
end DimensionPreservingMap

section LimitStability
variable {S : ℕ → EquivariantFiltrationPair a}
theorem tendsto_F_of_tendsto_f_zero {x : M.F} (h : Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v : CoordSpace p} (hvSpec : v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X : EquivariantFiltrationPair a, X.f 0 = x → X.F v = y := by
  obtain ⟨i, hi⟩ := exists_coordForm_ne_zero hvSpec
  obtain ⟨g, hg⟩ := exists_gl_transport_F_H (a := a) (admissible_coordForm i) hi
  refine ⟨a.toFiltration3 g x, ?_, fun X e => by rw [(hg X).1, e]⟩
  simpa only [(hg _).1, Function.comp_def] using ((continuous_toFiltration a g).tendsto x).comp h
theorem tendsto_H_of_tendsto_h_zero {x : M.F} (h : Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X : EquivariantFiltrationPair a, X.h 0 = x → X.H φ = y := by
  obtain ⟨v, hWitness⟩ := exists_eval_ne_zero_of_admissible2 hφ
  obtain ⟨g, hg⟩ := exists_gl_transport_F_H (a := a) hφ hWitness
  refine ⟨a.toFiltration3 g x, ?_, fun X e => by rw [(hg X).2, e]⟩
  simpa only [(hg _).2, Function.comp_def] using ((continuous_toFiltration a g).tendsto x).comp h
theorem compatible_of_tendsto (hf : Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh : Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h : ∀ n, Compatible3 (S n) Y) : Compatible3 X Y := by
  obtain ⟨y, hy, hySpec⟩ := tendsto_F_of_tendsto_f_zero hf (e_ne_zero2 1)
  obtain ⟨z, hz, hzSpec⟩ := tendsto_H_of_tendsto_h_zero hh (admissible_coordForm 1)
  rw [← hySpec X rfl] at hy
  rw [← hzSpec X rfl] at hz
  have cl := Y.isOpposite_base.compatible_set_closed.closed
  exact ⟨cl.mem_of_tendsto hf (.of_forall fun n => (h n).1), cl.mem_of_tendsto hh (.of_forall fun n => (h n).2.1),
    cl.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1), cl.mem_of_tendsto hz (.of_forall fun n => (h n).2.2.2)⟩
end LimitStability
section Cont
variable {E : Type*} [MetricSpace E] [MetricCone E] {x y : ℕ → E} {x' y' : E}
theorem tendsto_scaled_inner (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => pairing2 (x n) (y n)) atTop (𝓝 (pairing2 x' y')) := by
  simpa only [Function.comp_def] using (continuous_inner2.tendsto (x', y')).comp (hx.prodMk_nhds hy)
theorem gram_eq_zero_of_tendsto (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) (h : ∀ n, pairing2 (x n) (y n) = 0) :
    pairing2 x' y' = 0 := tendsto_nhds_unique (tendsto_scaled_inner hx hy) (by simpa only [h] using tendsto_const_nhds)
theorem tendsto_box_add2 [CompleteCATZeroSpace E] (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using (continuous_box.tendsto (x', y')).comp (hx.prodMk_nhds hy)
end Cont

end AuxiliaryTheory.PrimeCoordinates.PairCompatibility
