/- Reading edition
Defines TransportedFamily by pushing a unit-mass ProfileRealization along a
size-preserving hom, proving additivity, Gram integrals, fibre-closed cone extension from
weight 1, and B.m = B'.m from equal total mass and B.lineNormSq l ≤ B'.lineNormSq l.
-/

module

public import P.PrimeCoordinates.E.EquivariantPairProfileExistence
public import P.PrimeCoordinates.A.AsymptoticDistanceAndCancellation
public import P.PrimeCoordinates.P.PrimePowerDigitsAndFinitaryLinearActions
import P.PrimeCoordinates.P.PairConeExtensionAlongTails
import P.PrimeCoordinates.L.LogPeriodicMeasureRigidity
import P.Auxiliary.F.FlatSubconesFromOppositePairs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable (p : ℕ) [Fact p.Prime]

abbrev PrimeFieldClosure : Type := AlgebraicClosure (ZMod p)
def isAdmissibleWeight (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)
def logMeasure : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
def fibreInterp {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  supportFiberLimit p (N.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) (embed2 p s)
def supportBelow (i : ℕ) (d : CoordSpace p) : Prop := d.support ⊆ Finset.range i
def vanishesBelow (i : ℕ) (φ : CoordDual p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0
def pencilLine (d d' : CoordSpace p) : OnePoint (ZMod p) → CoordSpace p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure TransportedFamily (M : FiniteRankModel.{0} (PrimeFieldClosure p)) where
  M₀ : FiniteRankModel.{0} (PrimeFieldClosure p)
  mass : M₀.mass2 = 1
  a : GroupAction2 (finitaryGL p) M₀
  X : EquivariantFiltrationPair a
  B : ProfileRealization X
  φ : M₀.toSubmoduleModel.Hom M.toSubmoduleModel
  size2 : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), FiniteRankModel.relativeDimension (M := M) (φ.app ι S) = FiniteRankModel.relativeDimension S

variable {p} {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)}
structure IsFibreClosedCone (𝒦 : Set M.F) : Prop where
  cone : IsBoxCone 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → fibreInterp p N z s ∈ 𝒦
structure IsPairedFibreCone (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (fibreInterp p N z s, fibreInterp p N z' s) ∈ 𝒦
set_option linter.unusedVariables false in
theorem isFibreClosedCone_gram_nonneg (hM : M.mass2 = 1) (u : M.F) : IsFibreClosedCone {x | 0 ≤ pairing2 u x} where
  cone := (inner_nonneg_closed_subcone u).1
  closed := (inner_nonneg_closed_subcone u).2
  fib N z s hz := by
    refine le_trans ?_ ((sum_gram_le_supportFiberLimit p _ _ _ u).trans_eq (inner_comm _ _))
    refine Finset.sum_nonneg fun v hWitness => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
    rw [Function.leftInverse_invFun (embed2 p).injective, inner_comm]
    exact hz w hw
set_option linter.unusedVariables false in
theorem isFibreClosedCone_cancels (hM : M.mass2 = 1) {n n' : M.F} (h : Filtration2.IsOpposite n n') : IsFibreClosedCone {x | Filtration2.CancelsOnSteps n n' x} where
  cone := ⟨(h.compatible_iff_inner_add_eq_zero _).2 (compatible_zero n n'), fun c x hx => (h.compatible_iff_inner_add_eq_zero _).2 (PairingSumZero.smul ((h.compatible_iff_inner_add_eq_zero x).1 hx) c),
    fun x hx y hy => (h.compatible_iff_inner_add_eq_zero _).2 (PairingSumZero.box h ((h.compatible_iff_inner_add_eq_zero x).1 hx) ((h.compatible_iff_inner_add_eq_zero y).1 hy))⟩
  closed := (compatible_set_closed h).closed
  fib N z s hz := support_fiber_cancels_on_steps p _ _ _ h fun v hWitness => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
    rw [Function.leftInverse_invFun (embed2 p).injective]
    exact hz w hw
private theorem IsFibreClosedCone.toPaired {𝒦 : Set M.F} (h : IsFibreClosedCone 𝒦) : IsPairedFibreCone {x : M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
private theorem IsPairedFibreCone.toPairCone {𝒦 : Set (M.F × M'.F)} (h : IsPairedFibreCone 𝒦) : IsPairCone p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩

section NumericalBounds2
set_option linter.unusedSectionVars false
theorem isAdmissibleWeight.const (c : ℝ≥0) : isAdmissibleWeight p fun _ => c := BoundedProfile.const_measurable_bounded c
theorem isAdmissibleWeight.add {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') : isAdmissibleWeight p (γ + γ') :=
  BoundedProfile.add_measurable_bounded ⟨γ, h⟩ ⟨γ', h'⟩
theorem isAdmissibleWeight.mul {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') : isAdmissibleWeight p (γ * γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
theorem isAdmissibleWeight.smul {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (c : ℝ≥0) : isAdmissibleWeight p (c • γ) := BoundedProfile.smul_measurable_bounded c ⟨γ, h⟩
omit [Fact p.Prime] in
private theorem isAdmissibleWeight.mono3 {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : Measurable γ') (le : ∀ μ, γ' μ ≤ γ μ) :
    isAdmissibleWeight p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
theorem isAdmissibleWeight.sub2 {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : Measurable γ') : isAdmissibleWeight p (γ - γ') :=
  h.mono3 (h.1.sub h') fun _ => tsub_le_self
theorem isAdmissibleWeight.min {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : Measurable γ') : isAdmissibleWeight p (γ ⊓ γ') :=
  h.mono3 (h.1.inf h') fun _ => inf_le_left
theorem isAdmissibleWeight.indicator3 {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    isAdmissibleWeight p (I.indicator γ) := h.mono3 (h.1.indicator hI) (Set.indicator_le_self I γ)
theorem isAdmissibleWeight.id2 : isAdmissibleWeight p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
private def isAdmissibleWeight.toWeight2 {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) : BoundedProfile (p := p) := ⟨γ, h⟩
end NumericalBounds2

namespace TransportedFamily
variable (B : TransportedFamily p M)
open Classical in
def F (γ : ℝ → ℝ≥0) (d : CoordSpace p) : M.F :=
  if h : isAdmissibleWeight p γ then FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.realize ⟨γ, h⟩).F d) else 0
open Classical in
def H (γ : ℝ → ℝ≥0) (φ : CoordDual p) : M.F :=
  if h : isAdmissibleWeight p γ then FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.realize ⟨γ, h⟩).H φ) else 0
def m : Measure ℝ := B.B.m
instance : IsFiniteMeasure B.m := B.B.fin
theorem measure_compl_support_eq_zero : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp
include B in
theorem lattice_unitDim_eq : M.mass2 = 1 := by
  rw [← B.mass, FiniteRankModel.mass2, FiniteRankModel.mass2, ← B.size2 Unit ⊤]
  exact congrArg FiniteRankModel.relativeDimension (B.φ.app Unit).map_top'.symm
private theorem F_eq_of_admissible {γ} (hγ : isAdmissibleWeight p γ) (d) :
    B.F γ d = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.realize hγ.toWeight2).F d) := dite_eq_left hγ
private theorem H_eq_of_admissible {γ} (hγ : isAdmissibleWeight p γ) (φ) :
    B.H γ φ = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) ((B.B.realize hγ.toWeight2).H φ) := dite_eq_left hγ
theorem F_one_eq {d} (hd : d ≠ 0) : B.F 1 d = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) (B.X.F d) :=
  (B.F_eq_of_admissible (isAdmissibleWeight.const 1) d).trans (congrArg _ (B.B.one.F hd))
theorem H_one_eq {φ} (hφ : IsAdmissibleForm p φ) : B.H 1 φ = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) (B.X.H φ) :=
  (B.H_eq_of_admissible (isAdmissibleWeight.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
include hγ
theorem F_smul_digit {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [B.F_eq_of_admissible hγ, B.F_eq_of_admissible hγ, EquivariantFiltrationPair.F_smul_invariant _ c d hc]
theorem F_smul_weight (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [B.F_eq_of_admissible (hγ.smul c), B.F_eq_of_admissible hγ, (B.B.smul c hγ.toWeight2 (hγ.smul c).toWeight2 fun _ => rfl).F hd,
    EquivariantFiltrationPair.smul_F, isoTransfer_smul]
theorem H_smul_weight (c : ℝ≥0) {φ} (hφ : IsAdmissibleForm p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.H_eq_of_admissible (hγ.smul c), B.H_eq_of_admissible hγ, (B.B.smul c hγ.toWeight2 (hγ.smul c).toWeight2 fun _ => rfl).H hφ,
    EquivariantFiltrationPair.smul_H, isoTransfer_smul]
theorem opposite_of_admissible_form {d φ} (hφ : IsAdmissibleForm p φ) (h : φ d ≠ 0) : Filtration2.IsOpposite (B.F γ d) (B.H γ φ) := by
  rw [B.F_eq_of_admissible hγ, B.H_eq_of_admissible hγ, mapFiltration_isOpposite_iff]
  exact EquivariantFiltrationPair.isOpposite_F_H _ hφ h
theorem F_add_box_eq {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [B.F_eq_of_admissible hγ, ← isoTransfer_add, EquivariantFiltrationPair.F_add_box_indep _ h]
include hγ'
theorem F_add_weight {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [B.F_eq_of_admissible (hγ.add hγ'), B.F_eq_of_admissible hγ, B.F_eq_of_admissible hγ', ← isoTransfer_add,
    (B.B.add hγ.toWeight2 hγ'.toWeight2 (hγ.add hγ').toWeight2 fun _ => rfl).F hd]
theorem H_add_weight {φ} (hφ : IsAdmissibleForm p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [B.H_eq_of_admissible (hγ.add hγ'), B.H_eq_of_admissible hγ, B.H_eq_of_admissible hγ', ← isoTransfer_add,
    (B.B.add hγ.toWeight2 hγ'.toWeight2 (hγ.add hγ').toWeight2 fun _ => rfl).H hφ]
theorem gram_F_F_same {d} (hd : d ≠ 0) : pairing2 (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.F_eq_of_admissible hγ, B.F_eq_of_admissible hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_F_F_same hd, B.B.inner_eq_integral_mul]
  rfl
theorem gram_F_F_indep {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : pairing2 (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.F_eq_of_admissible hγ, B.F_eq_of_admissible hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_F_F_of_linearIndependent h]
theorem gram_F_H_of_ne_zero {d φ} (hφ : IsAdmissibleForm p φ) (h : φ d ≠ 0) :
    pairing2 (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.F_eq_of_admissible hγ, B.H_eq_of_admissible hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_F_H_of_ne_zero hφ hd, ite_eq_right h, B.B.inner_eq_integral_mul]
  rfl
theorem gram_F_H_of_eq_zero {d φ} (hφ : IsAdmissibleForm p φ) (hd : d ≠ 0) (h : φ d = 0) : pairing2 (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.F_eq_of_admissible hγ, B.H_eq_of_admissible hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_F_H_of_ne_zero hφ hd, ite_eq_left h]
theorem gram_H_H_same {φ} (hφ : IsAdmissibleForm p φ) : pairing2 (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.H_eq_of_admissible hγ, B.H_eq_of_admissible hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_H_H_same hφ, B.B.inner_eq_integral_mul]
  rfl
theorem gram_H_H_indep {φ φ'} (hφ : IsAdmissibleForm p φ) (hφ' : IsAdmissibleForm p φ') (h : LinearIndependent (ZMod p) ![φ, φ']) :
    pairing2 (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.H_eq_of_admissible hγ, B.H_eq_of_admissible hγ', gram_mapFiltration, (B.B.realizations_compatible _ _).gram_H_H_of_linearIndependent hφ hφ' h]
theorem F_congr_ae (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [B.F_eq_of_admissible hγ, B.F_eq_of_admissible hγ', (B.B.realize_eqv_of_ae_eq (γ := hγ.toWeight2) (γ' := hγ'.toWeight2) h).F hd]
omit hγ hγ'
theorem exists_common_cancellation_set {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → CoordSpace p) (φ : σ → CoordDual p)
    (hφ : ∀ α, IsAdmissibleForm p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) : ∃ 𝒦 : Set M.F, FlatSubcone 𝒦 ∧
      (∀ γ α, isAdmissibleWeight p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, isAdmissibleWeight p γ → ∀ x ∈ 𝒦, Filtration2.CancelsOnSteps (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : Filtration2.CompatibleOppositePairs (fun q : BoundedProfile (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.opposite_of_admissible_form q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.F_eq_of_admissible γ.2, B.F_eq_of_admissible γ'.2, B.H_eq_of_admissible γ.2, B.H_eq_of_admissible γ'.2, mapFiltration_cancelsOnSteps_iff]
    refine ⟨(B.B.realizations_compatible _ _).cancelsOnSteps_F (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.realizations_compatible _ _).cancelsOnSteps_H (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | hNonzero := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, hNonzero])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, hNonzero.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.exists_flatSubcone_cancelsOnSteps
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
private def pull (B' : TransportedFamily p M') (𝒦 : Set (M.F × M'.F)) (g : finitaryGL p) : Set (B.M₀.F × B'.M₀.F) :=
  {x | (FiniteRankModel.mapFiltration B.φ (B.size2 Unit) (B.a.toFiltration3 1 x.1), FiniteRankModel.mapFiltration B'.φ (B'.size2 Unit) (B'.a.toFiltration3 g x.2)) ∈ 𝒦}
private theorem pull_isPairCone (B' : TransportedFamily p M') {𝒦 : Set (M.F × M'.F)} (hClosed16 : IsPairedFibreCone 𝒦) (g : finitaryGL p) :
    IsPairCone p (B.pull B' 𝒦 g) := (hClosed16.toPairCone.comap2 B.φ (B.size2 Unit) B'.φ (B'.size2 Unit)).act2 1 g
private theorem F_mem_pull_iff (B' : TransportedFamily p M') {𝒦 : Set (M.F × M'.F)} (g : finitaryGL p) {γ} (hγ : isAdmissibleWeight p γ) {d}
    (hd : d ≠ 0) : ((B.B.realize hγ.toWeight2).F d, (B'.B.realize hγ.toWeight2).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, GroupAction2.act_one, EquivariantFiltrationPair.F_equivariant _ g d hd, F_eq_of_admissible _ hγ]
private theorem H_mem_pull_iff (B' : TransportedFamily p M') {𝒦 : Set (M.F × M'.F)} (g : finitaryGL p) {γ} (hγ : isAdmissibleWeight p γ) {φ}
    (hφ : IsAdmissibleForm p φ) : ((B.B.realize hγ.toWeight2).H φ, (B'.B.realize hγ.toWeight2).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (dualAction g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, GroupAction2.act_one, EquivariantFiltrationPair.G_equivariant _ g φ hφ, H_eq_of_admissible _ hγ]
private theorem base_F_mem_pull (B' : TransportedFamily p M') {𝒦 : Set (M.F × M'.F)} (g : finitaryGL p) {d} (hd : d ≠ 0)
    (h : (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦) : (B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.F_mem_pull_iff B' g (isAdmissibleWeight.const 1) hd).2 h
private theorem base_H_mem_pull (B' : TransportedFamily p M') {𝒦 : Set (M.F × M'.F)} (g : finitaryGL p) {φ} (hφ : IsAdmissibleForm p φ)
    (h : (B.H 1 φ, B'.H 1 (dualAction g φ)) ∈ 𝒦) : (B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.H_mem_pull_iff B' g (isAdmissibleWeight.const 1) hφ).2 h
private theorem pair_extend_from_one (B' : TransportedFamily p M') {𝒦 : Set (M.F × M'.F)} (hClosed16 : IsPairedFibreCone 𝒦) (g : finitaryGL p) (i : ℕ)
    (hF : ∀ d, ¬ supportBelow p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → (B.H 1 φ, B'.H 1 (dualAction g φ)) ∈ 𝒦) {γ} (hγ : isAdmissibleWeight p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → (B.H γ φ, B'.H γ (dualAction g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.pull_isPairCone B' hClosed16 g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.base_H_mem_pull B' g hφ (hH φ hφ hi))
    (fun d hd => B.base_F_mem_pull B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.toWeight2
  exact ⟨fun d hd => (B.F_mem_pull_iff B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.H_mem_pull_iff B' g hγ hφ).1 (h₂ φ hφ hi)⟩
theorem cone_extend {𝒦 : Set M.F} (hClosed16 : IsFibreClosedCone 𝒦) (i : ℕ) (hF : ∀ d, ¬ supportBelow p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : isAdmissibleWeight p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → B.H γ φ ∈ 𝒦 :=
  B.pair_extend_from_one B hClosed16.toPaired 1 i hF hH hγ
theorem F_mem_cone_of_tail {𝒦 : Set M.F} (hClosed16 : IsFibreClosedCone 𝒦) (i : ℕ) (d₀ : CoordSpace p) (h₀ : d₀ ≠ 0) (hi : supportBelow p i d₀)
    (hF : ∀ (c : ZMod p) (d : CoordSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : isAdmissibleWeight p γ) : B.F γ d₀ ∈ 𝒦 := by
  refine (B.F_mem_pull_iff B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.pull_isPairCone B hClosed16.toPaired 1).joinedRays B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.base_H_mem_pull B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.base_F_mem_pull B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.toWeight2
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀ : d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
theorem pair_cone_extend (B' : TransportedFamily p M') {𝒦 : Set (M.F × M'.F)} (hClosed16 : IsPairedFibreCone 𝒦) (g : finitaryGL p) (i : ℕ)
    (hF : ∀ d, ¬ supportBelow p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ : isAdmissibleWeight p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, IsAdmissibleForm p φ → vanishesBelow p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.pair_extend_from_one B' hClosed16 g i hF hH hγ
def isCancelledAll (y : M.F) : Prop := ∀ d φ, IsAdmissibleForm p φ → φ d ≠ 0 → Filtration2.CancelsOnSteps (B.F 1 d) (B.H 1 φ) y
private theorem map_partialSum (x : ℕ → B.M₀.F) (n : ℕ) :
    partialBoxSum (fun i => FiniteRankModel.mapFiltration B.φ (B.size2 Unit) (x i)) n = FiniteRankModel.mapFiltration B.φ (B.size2 Unit) (partialBoxSum x n) := by
  induction n with
  | zero => exact (isoTransfer_zero _ _).symm
  | succ n ih => rw [partialBoxSum, partialBoxSum, ih, isoTransfer_add]
private theorem isCancelledAll.gram_F_and_H_one_eq_zero {B : TransportedFamily p M} {y : M.F} (h : B.isCancelledAll y) :
    (∀ d, d ≠ 0 → pairing2 y (B.F 1 d) = 0) ∧ ∀ φ, IsAdmissibleForm p φ → pairing2 y (B.H 1 φ) = 0 := by
  have sum : ∀ d φ, IsAdmissibleForm p φ → φ d ≠ 0 → pairing2 y (B.F 1 d) + pairing2 y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.opposite_of_admissible_form (isAdmissibleWeight.const 1) hφ hd).compatible_iff_inner_add_eq_zero y).1 (h d φ hφ hd)
  have diag : ∀ n, pairing2 y (B.F 1 (e p n)) + pairing2 y (B.H 1 (coordForm2 p n)) = 0 := fun n =>
    sum _ _ (admissible_coordForm n) (by simp)
  have hConst : ∀ n, pairing2 y (B.F 1 (e p n)) = pairing2 y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀ : (coordForm2 p 0 + coordForm2 p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ : IsAdmissibleForm p (coordForm2 p 0 + coordForm2 p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have hReflBounds := B.X.partialBoxSum_norm_sq (Function.Embedding.refl ℕ)
  have le : pairing2 y (B.F 1 (e p 0)) ≤ 0 := by
    refine inner_lower_bound_nonpos_of_growth (x := fun i => B.F 1 (e p i)) (ξ := y) (C := norm2 (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [inner_comm _ y, hConst i]
    simp only [B.F_one_eq (e_ne_zero2 _), B.map_partialSum, norm_mapFiltration]
    exact (hReflBounds n).1.le
  have ge : -pairing2 y (B.F 1 (e p 0)) ≤ 0 := by
    refine inner_lower_bound_nonpos_of_growth (x := fun i => B.H 1 (coordForm2 p i)) (ξ := y) (C := norm2 (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [inner_comm _ y]; linarith [hConst i, diag i]
    simp only [B.H_one_eq (admissible_coordForm _), B.map_partialSum, norm_mapFiltration]
    exact (hReflBounds n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (admissible_coordForm l) (Finsupp.mem_support_iff.1 hl), diag l, hConst l]
  · obtain ⟨l, hl⟩ := hφ.exists_basis_ne_zero
    linarith [sum _ φ hφ hl, hConst l]
theorem isCancelledAll.pairings_eq_zero_and_cancels {B : TransportedFamily p M} {y : M.F} (h : B.isCancelledAll y) {γ} (hγ : isAdmissibleWeight p γ) :
    (∀ d, d ≠ 0 → pairing2 y (B.F γ d) = 0) ∧ (∀ φ, IsAdmissibleForm p φ → pairing2 y (B.H γ φ) = 0) ∧
      ∀ d φ, IsAdmissibleForm p φ → φ d ≠ 0 → Filtration2.CancelsOnSteps (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.cone_extend (isFibreClosedCone_gram_nonneg B.lattice_unitDim_eq y) 0 (fun d hd => (h.gram_F_and_H_one_eq_zero.1 d fun h0 => hd (by simp [supportBelow, h0])).ge)
    (fun φ hφ _ => (h.gram_F_and_H_one_eq_zero.2 φ hφ).ge) hγ
  have zero : ∀ d φ, IsAdmissibleForm p φ → φ d ≠ 0 → pairing2 y (B.F γ d) = 0 ∧ pairing2 y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF : 0 ≤ pairing2 y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH : 0 ≤ pairing2 y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.opposite_of_admissible_form hγ hφ hd).inner_add_inner_nonpos y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.opposite_of_admissible_form hγ hφ hd).compatible_iff_inner_add_eq_zero y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (admissible_coordForm l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.exists_basis_ne_zero
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
theorem cancelled_of_gram_nonneg {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ pairing2 y (B.F 1 d)) (hH : ∀ φ, IsAdmissibleForm p φ → 0 ≤ pairing2 y (B.H 1 φ)) :
    B.isCancelledAll y := fun d φ hφ hd => by
  have hOpposite := B.opposite_of_admissible_form (isAdmissibleWeight.const 1) hφ hd
  exact (hOpposite.compatible_iff_inner_add_eq_zero y).2 (le_antisymm (hOpposite.inner_add_inner_nonpos y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
theorem isFibreClosedCone_cancelled : IsFibreClosedCone {y | B.isCancelledAll y} := by
  have h : ∀ d φ, IsAdmissibleForm p φ → φ d ≠ 0 → IsFibreClosedCone {y | Filtration2.CancelsOnSteps (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    isFibreClosedCone_cancels B.lattice_unitDim_eq (B.opposite_of_admissible_form (isAdmissibleWeight.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v hWitness => hz v hWitness d φ hφ hd⟩
  simp only [isCancelledAll, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
def lineNormSq (l : ℝ≥0) : ℝ :=
  norm2 (fibreInterp p Finset.univ (fun v => l • B.F 1 (pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2
private theorem lineNormSq_eq (l : ℝ≥0) : B.lineNormSq l = (l • B.X).vectorStarNormSq := by
  have line : ∀ v, pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v = projectiveVector v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [EquivariantFiltrationPair.vectorStarNormSq, EquivariantFiltrationPair.vectorStarAtInfinity, ← norm_mapFiltration B.φ (B.size2 Unit), ← fibreInterp_map]
  simp only [lineNormSq, line, B.F_one_eq (projectiveVector_ne_zero _), EquivariantFiltrationPair.smul_F, isoTransfer_smul]
  rfl
theorem lineNormSq_formula {l : ℝ≥0} (hl : 0 < l) : B.lineNormSq l = (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have mass : norm2 (B.X.f 0) ^ 2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← inner_self]
    simpa [BoundedProfile.const, m] using B.B.inner_eq_integral_mul (.const 1) (.const 1)
  rw [lineNormSq_eq, EquivariantFiltrationPair.vectorStarNorm_sq_eq B.mass, ← EquivariantFiltrationPair.norm_star_eq_S_smul B.mass B.X l OnePoint.infty,
    B.B.star_infty_norm_sq_eq_log_integral B.mass l hl, EquivariantFiltrationPair.f, EquivariantFiltrationPair.smul_F, normOf_smul, mul_pow, mass, m]
  ring
theorem measure_eq_of_lineNormSq_le (B' : TransportedFamily p M') (hm : B.m Set.univ = B'.m Set.univ) (h : ∀ l, B.lineNormSq l ≤ B'.lineNormSq l) :
    B.m = B'.m := by
  refine measure_eq_of_defect_le B.measure_compl_support_eq_zero B'.measure_compl_support_eq_zero hm fun l hl => ?_
  have le := h l
  rwa [B.lineNormSq_formula hl, B'.lineNormSq_formula hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end TransportedFamily

end AuxiliaryTheory.PrimeCoordinates
