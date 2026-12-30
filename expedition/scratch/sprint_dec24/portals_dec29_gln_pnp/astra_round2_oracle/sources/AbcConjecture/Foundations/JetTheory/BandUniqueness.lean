module

public import AbcConjecture.Foundations.JetTheory.Bands
public import AbcConjecture.Foundations.JetTheory.Rigidity
public import AbcConjecture.Foundations.JetTheory.DigitsAndCarries
import AbcConjecture.Foundations.JetTheory.StarCones.Cone
import AbcConjecture.Foundations.JetTheory.StarCones.LawUniqueness
import AbcConjecture.Foundations.Preliminaries.ConeSums.CommutingGradings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable (p : ℕ) [Fact p.Prime]

abbrev Kb : Type := AlgebraicClosure (ZMod p)
def IsBoundedBorelProfile (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)
def logMeasure₂ : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
def hR {M : FiniteLengthSystem.{0} (Kb p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  hInf p (N.map (rat p)) (fun v => z (Function.invFun (rat p) v)) (rat p s)
def InInitialSpan (i : ℕ) (d : Vec p) : Prop := d.support ⊆ Finset.range i
def VanishesOnInitialSpan (i : ℕ) (φ : Form p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0
def planeLine₂ (d d' : Vec p) : OnePoint (ZMod p) → Vec p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure Bands (M : FiniteLengthSystem.{0} (Kb p)) where
  M₀ : FiniteLengthSystem.{0} (Kb p)
  mass : M₀.mass = 1
  a : Act (FinitaryGL p) M₀
  X : Member a
  B : BandSystem X
  φ : M₀.toPP.Hom M.toPP
  lg : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), FiniteLengthSystem.lg (M := M) (φ.app ι S) = FiniteLengthSystem.lg S

variable {p} {M M' : FiniteLengthSystem.{0} (Kb p)}
structure FibCone (𝒦 : Set M.F) : Prop where
  cone : IsCone 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → hR p N z s ∈ 𝒦
structure FibCone₂ (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (hR p N z s, hR p N z' s) ∈ 𝒦
set_option linter.unusedVariables false in
theorem fibCone_inner_nonneg (hM : M.mass = 1) (u : M.F) : FibCone {x | 0 ≤ ip u x} where
  cone := (isCone_inner_nonneg u).1
  closed := (isCone_inner_nonneg u).2
  fib N z s hz := by
    refine le_trans ?_ ((hInf_pos p _ _ _ u).trans_eq (coneInner_comm _ _))
    refine Finset.sum_nonneg fun v hv => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    rw [Function.leftInverse_invFun (rat p).injective, coneInner_comm]
    exact hz w hw
set_option linter.unusedVariables false in
theorem fibCone_keeps (hM : M.mass = 1) {n n' : M.F} (h : Fil.Opp n n') : FibCone {x | Fil.Keeps n n' x} where
  cone := ⟨(h.keeps_iff _).2 (par_zero n n'), fun c x hx => (h.keeps_iff _).2 (Par.smul ((h.keeps_iff x).1 hx) c),
    fun x hx y hy => (h.keeps_iff _).2 (Par.box h ((h.keeps_iff x).1 hx) ((h.keeps_iff y).1 hy))⟩
  closed := (cconv_keeps h).closed
  fib N z s hz := hInf_keeps p _ _ _ h fun v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    rw [Function.leftInverse_invFun (rat p).injective]
    exact hz w hw
private theorem FibCone.fst {𝒦 : Set M.F} (h : FibCone 𝒦) : FibCone₂ {x : M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
private theorem FibCone₂.starCone {𝒦 : Set (M.F × M'.F)} (h : FibCone₂ 𝒦) : StarCone p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩

section Profiles
set_option linter.unusedSectionVars false
theorem IsBoundedBorelProfile.const (c : ℝ≥0) : IsBoundedBorelProfile p fun _ => c := BoundedBorelProfile.measurable_bddAbove_const c
theorem IsBoundedBorelProfile.add {γ γ' : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (h' : IsBoundedBorelProfile p γ') : IsBoundedBorelProfile p (γ + γ') :=
  BoundedBorelProfile.measurable_bddAbove_profile_add ⟨γ, h⟩ ⟨γ', h'⟩
theorem IsBoundedBorelProfile.mul {γ γ' : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (h' : IsBoundedBorelProfile p γ') : IsBoundedBorelProfile p (γ * γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
theorem IsBoundedBorelProfile.smul {γ : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (c : ℝ≥0) : IsBoundedBorelProfile p (c • γ) := BoundedBorelProfile.smul_measurable_bddAbove c ⟨γ, h⟩
omit [Fact p.Prime] in
private theorem IsBoundedBorelProfile.of_le {γ γ' : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (h' : Measurable γ') (le : ∀ μ, γ' μ ≤ γ μ) :
    IsBoundedBorelProfile p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
theorem IsBoundedBorelProfile.sub {γ γ' : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (h' : Measurable γ') : IsBoundedBorelProfile p (γ - γ') :=
  h.of_le (h.1.sub h') fun _ => tsub_le_self
theorem IsBoundedBorelProfile.min {γ γ' : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) (h' : Measurable γ') : IsBoundedBorelProfile p (γ ⊓ γ') :=
  h.of_le (h.1.inf h') fun _ => inf_le_left
theorem IsBoundedBorelProfile.indicator {γ : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    IsBoundedBorelProfile p (I.indicator γ) := h.of_le (h.1.indicator hI) (Set.indicator_le_self I γ)
theorem IsBoundedBorelProfile.id : IsBoundedBorelProfile p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
private def IsBoundedBorelProfile.toBoundedBorelProfile {γ : ℝ → ℝ≥0} (h : IsBoundedBorelProfile p γ) : BoundedBorelProfile (p := p) := ⟨γ, h⟩
end Profiles

namespace Bands
variable (B : Bands p M)
open Classical in
def F (γ : ℝ → ℝ≥0) (d : Vec p) : M.F :=
  if h : IsBoundedBorelProfile p γ then FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) ((B.B.prof ⟨γ, h⟩).F d) else 0
open Classical in
def H (γ : ℝ → ℝ≥0) (φ : Form p) : M.F :=
  if h : IsBoundedBorelProfile p γ then FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) ((B.B.prof ⟨γ, h⟩).H φ) else 0
def m : Measure ℝ := B.B.m
instance : IsFiniteMeasure B.m := B.B.fin
theorem m_supp : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp
include B in
theorem mass_eq : M.mass = 1 := by
  rw [← B.mass, FiniteLengthSystem.mass, FiniteLengthSystem.mass, ← B.lg Unit ⊤]
  exact congrArg FiniteLengthSystem.lg (B.φ.app Unit).map_top'.symm
private theorem F_eq {γ} (hγ : IsBoundedBorelProfile p γ) (d) :
    B.F γ d = FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) ((B.B.prof hγ.toBoundedBorelProfile).F d) := dite_eq_left hγ
private theorem H_eq {γ} (hγ : IsBoundedBorelProfile p γ) (φ) :
    B.H γ φ = FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) ((B.B.prof hγ.toBoundedBorelProfile).H φ) := dite_eq_left hγ
theorem F_one {d} (hd : d ≠ 0) : B.F 1 d = FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) (B.X.F d) :=
  (B.F_eq (IsBoundedBorelProfile.const 1) d).trans (congrArg _ (B.B.one.F hd))
theorem H_one {φ} (hφ : FinForm p φ) : B.H 1 φ = FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) (B.X.H φ) :=
  (B.H_eq (IsBoundedBorelProfile.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ')
include hγ
theorem F_unit {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [B.F_eq hγ, B.F_eq hγ, Member.F_smul _ c d hc]
theorem F_smul (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [B.F_eq (hγ.smul c), B.F_eq hγ, (B.B.smul c hγ.toBoundedBorelProfile (hγ.smul c).toBoundedBorelProfile fun _ => rfl).F hd,
    Member.smul_F, mapFiltration_smul₃]
theorem H_smul (c : ℝ≥0) {φ} (hφ : FinForm p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.H_eq (hγ.smul c), B.H_eq hγ, (B.B.smul c hγ.toBoundedBorelProfile (hγ.smul c).toBoundedBorelProfile fun _ => rfl).H hφ,
    Member.smul_H, mapFiltration_smul₃]
theorem opp {d φ} (hφ : FinForm p φ) (h : φ d ≠ 0) : Fil.Opp (B.F γ d) (B.H γ φ) := by
  rw [B.F_eq hγ, B.H_eq hγ, opp_mapFiltration_iff]
  exact Member.opp' _ hφ h
theorem flatF {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [B.F_eq hγ, ← mapFiltration_box₂, Member.flat_add_right _ h]
include hγ'
theorem F_add {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [B.F_eq (hγ.add hγ'), B.F_eq hγ, B.F_eq hγ', ← mapFiltration_box₂,
    (B.B.add hγ.toBoundedBorelProfile hγ'.toBoundedBorelProfile (hγ.add hγ').toBoundedBorelProfile fun _ => rfl).F hd]
theorem H_add {φ} (hφ : FinForm p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [B.H_eq (hγ.add hγ'), B.H_eq hγ, B.H_eq hγ', ← mapFiltration_box₂,
    (B.B.add hγ.toBoundedBorelProfile hγ'.toBoundedBorelProfile (hγ.add hγ').toBoundedBorelProfile fun _ => rfl).H hφ]
theorem inner_lineBand_lineBand {d} (hd : d ≠ 0) : ip (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.F_eq hγ, B.F_eq hγ', inner_mapFiltration₂, (B.B.compat _ _).inner_line_line hd, B.B.ip_eq]
  rfl
theorem inner_F_F_eq_zero_of_linearIndependent {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : ip (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.F_eq hγ, B.F_eq hγ', inner_mapFiltration₂, (B.B.compat _ _).orthF h]
theorem inner_lineBand_hyperplaneBand {d φ} (hφ : FinForm p φ) (h : φ d ≠ 0) :
    ip (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.F_eq hγ, B.H_eq hγ', inner_mapFiltration₂, (B.B.compat _ _).inner_line_hyperplane hφ hd, ite_eq_right h, B.B.ip_eq]
  rfl
theorem inner_F_H_eq_zero₂ {d φ} (hφ : FinForm p φ) (hd : d ≠ 0) (h : φ d = 0) : ip (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.F_eq hγ, B.H_eq hγ', inner_mapFiltration₂, (B.B.compat _ _).inner_line_hyperplane hφ hd, ite_eq_left h]
theorem inner_hyperplaneBand_hyperplaneBand {φ} (hφ : FinForm p φ) : ip (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.H_eq hγ, B.H_eq hγ', inner_mapFiltration₂, (B.B.compat _ _).inner_hyperplane_hyperplane hφ, B.B.ip_eq]
  rfl
theorem inner_H_H_eq_zero_of_linearIndependent {φ φ'} (hφ : FinForm p φ) (hφ' : FinForm p φ') (h : LinearIndependent (ZMod p) ![φ, φ']) :
    ip (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.H_eq hγ, B.H_eq hγ', inner_mapFiltration₂, (B.B.compat _ _).inner_hyperplane_eq_zero_of_linearIndependent hφ hφ' h]
theorem F_congr (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [B.F_eq hγ, B.F_eq hγ', (B.B.eqv_of_ae (γ := hγ.toBoundedBorelProfile) (γ' := hγ'.toBoundedBorelProfile) h).F hd]
omit hγ hγ'
theorem flat_frame {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → Vec p) (φ : σ → Form p)
    (hφ : ∀ α, FinForm p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) : ∃ 𝒦 : Set M.F, FlatCone 𝒦 ∧
      (∀ γ α, IsBoundedBorelProfile p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, IsBoundedBorelProfile p γ → ∀ x ∈ 𝒦, Fil.Keeps (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : Fil.Comm (fun q : BoundedBorelProfile (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.opp q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.F_eq γ.2, B.F_eq γ'.2, B.H_eq γ.2, B.H_eq γ'.2, keeps_mapFiltration_iff]
    refine ⟨(B.B.compat _ _).keepsF (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.compat _ _).keepsH (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | hne := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, hne])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, hne.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.exists_flatCone
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
private def pull (B' : Bands p M') (𝒦 : Set (M.F × M'.F)) (g : FinitaryGL p) : Set (B.M₀.F × B'.M₀.F) :=
  {x | (FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) (B.a.fil 1 x.1), FiniteLengthSystem.mapFiltration₂ B'.φ (B'.lg Unit) (B'.a.fil g x.2)) ∈ 𝒦}
private theorem starCone_pull (B' : Bands p M') {𝒦 : Set (M.F × M'.F)} (h𝒦 : FibCone₂ 𝒦) (g : FinitaryGL p) :
    StarCone p (B.pull B' 𝒦 g) := (h𝒦.starCone.comap B.φ (B.lg Unit) B'.φ (B'.lg Unit)).act 1 g
private theorem F_mem_pull (B' : Bands p M') {𝒦 : Set (M.F × M'.F)} (g : FinitaryGL p) {γ} (hγ : IsBoundedBorelProfile p γ) {d}
    (hd : d ≠ 0) : ((B.B.prof hγ.toBoundedBorelProfile).F d, (B'.B.prof hγ.toBoundedBorelProfile).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, Act.fil_one, Member.F_g _ g d hd, F_eq _ hγ]
private theorem H_mem_pull (B' : Bands p M') {𝒦 : Set (M.F × M'.F)} (g : FinitaryGL p) {γ} (hγ : IsBoundedBorelProfile p γ) {φ}
    (hφ : FinForm p φ) : ((B.B.prof hγ.toBoundedBorelProfile).H φ, (B'.B.prof hγ.toBoundedBorelProfile).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (coact g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, Act.fil_one, Member.H_g _ g φ hφ, H_eq _ hγ]
private theorem F_mem_pull_one (B' : Bands p M') {𝒦 : Set (M.F × M'.F)} (g : FinitaryGL p) {d} (hd : d ≠ 0)
    (h : (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦) : (B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.F_mem_pull B' g (IsBoundedBorelProfile.const 1) hd).2 h
private theorem H_mem_pull_one (B' : Bands p M') {𝒦 : Set (M.F × M'.F)} (g : FinitaryGL p) {φ} (hφ : FinForm p φ)
    (h : (B.H 1 φ, B'.H 1 (coact g φ)) ∈ 𝒦) : (B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.H_mem_pull B' g (IsBoundedBorelProfile.const 1) hφ).2 h
private theorem cone_pull (B' : Bands p M') {𝒦 : Set (M.F × M'.F)} (h𝒦 : FibCone₂ 𝒦) (g : FinitaryGL p) (i : ℕ)
    (hF : ∀ d, ¬ InInitialSpan p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, FinForm p φ → VanishesOnInitialSpan p i φ → (B.H 1 φ, B'.H 1 (coact g φ)) ∈ 𝒦) {γ} (hγ : IsBoundedBorelProfile p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, FinForm p φ → VanishesOnInitialSpan p i φ → (B.H γ φ, B'.H γ (coact g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.starCone_pull B' h𝒦 g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.H_mem_pull_one B' g hφ (hH φ hφ hi))
    (fun d hd => B.F_mem_pull_one B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.toBoundedBorelProfile
  exact ⟨fun d hd => (B.F_mem_pull B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.H_mem_pull B' g hγ hφ).1 (h₂ φ hφ hi)⟩
theorem cone {𝒦 : Set M.F} (h𝒦 : FibCone 𝒦) (i : ℕ) (hF : ∀ d, ¬ InInitialSpan p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, FinForm p φ → VanishesOnInitialSpan p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsBoundedBorelProfile p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, FinForm p φ → VanishesOnInitialSpan p i φ → B.H γ φ ∈ 𝒦 :=
  B.cone_pull B h𝒦.fst 1 i hF hH hγ
theorem cone_line {𝒦 : Set M.F} (h𝒦 : FibCone 𝒦) (i : ℕ) (d₀ : Vec p) (h₀ : d₀ ≠ 0) (hi : InInitialSpan p i d₀)
    (hF : ∀ (c : ZMod p) (d : Vec p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, FinForm p φ → VanishesOnInitialSpan p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : IsBoundedBorelProfile p γ) : B.F γ d₀ ∈ 𝒦 := by
  refine (B.F_mem_pull B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.starCone_pull B h𝒦.fst 1).line B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.H_mem_pull_one B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.F_mem_pull_one B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.toBoundedBorelProfile
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀ : d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
theorem cone₂ (B' : Bands p M') {𝒦 : Set (M.F × M'.F)} (h𝒦 : FibCone₂ 𝒦) (g : FinitaryGL p) (i : ℕ)
    (hF : ∀ d, ¬ InInitialSpan p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, FinForm p φ → VanishesOnInitialSpan p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ : IsBoundedBorelProfile p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, FinForm p φ → VanishesOnInitialSpan p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.cone_pull B' h𝒦 g i hF hH hγ
def KeptAll (y : M.F) : Prop := ∀ d φ, FinForm p φ → φ d ≠ 0 → Fil.Keeps (B.F 1 d) (B.H 1 φ) y
private theorem iteratedBox_mapFiltration (x : ℕ → B.M₀.F) (n : ℕ) :
    iteratedBox (fun i => FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) (x i)) n = FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) (iteratedBox x n) := by
  induction n with
  | zero => exact (mapFiltration_zero₃ _ _).symm
  | succ n ih => rw [iteratedBox, iteratedBox, ih, mapFiltration_box₂]
private theorem KeptAll.one {B : Bands p M} {y : M.F} (h : B.KeptAll y) :
    (∀ d, d ≠ 0 → ip y (B.F 1 d) = 0) ∧ ∀ φ, FinForm p φ → ip y (B.H 1 φ) = 0 := by
  have sum : ∀ d φ, FinForm p φ → φ d ≠ 0 → ip y (B.F 1 d) + ip y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.opp (IsBoundedBorelProfile.const 1) hφ hd).keeps_iff y).1 (h d φ hφ hd)
  have diag : ∀ n, ip y (B.F 1 (e p n)) + ip y (B.H 1 (eStar p n)) = 0 := fun n =>
    sum _ _ (finForm_eStar n) (by simp)
  have same : ∀ n, ip y (B.F 1 (e p n)) = ip y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀ : (eStar p 0 + eStar p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ : FinForm p (eStar p 0 + eStar p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have nrmN := B.X.norm_iteratedBox_f_h_sq (Function.Embedding.refl ℕ)
  have le : ip y (B.F 1 (e p 0)) ≤ 0 := by
    refine nonpos_of_norm_partialSum_sq_le (x := fun i => B.F 1 (e p i)) (ξ := y) (C := nrm (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [coneInner_comm _ y, same i]
    simp only [B.F_one (e_ne_zero _), B.iteratedBox_mapFiltration, norm_mapFiltration₂]
    exact (nrmN n).1.le
  have ge : -ip y (B.F 1 (e p 0)) ≤ 0 := by
    refine nonpos_of_norm_partialSum_sq_le (x := fun i => B.H 1 (eStar p i)) (ξ := y) (C := nrm (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [coneInner_comm _ y]; linarith [same i, diag i]
    simp only [B.H_one (finForm_eStar _), B.iteratedBox_mapFiltration, norm_mapFiltration₂]
    exact (nrmN n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (finForm_eStar l) (Finsupp.mem_support_iff.1 hl), diag l, same l]
  · obtain ⟨l, hl⟩ := hφ.exists_coord
    linarith [sum _ φ hφ hl, same l]
theorem KeptAll.orthogonal_and_keeps_profiles {B : Bands p M} {y : M.F} (h : B.KeptAll y) {γ} (hγ : IsBoundedBorelProfile p γ) :
    (∀ d, d ≠ 0 → ip y (B.F γ d) = 0) ∧ (∀ φ, FinForm p φ → ip y (B.H γ φ) = 0) ∧
      ∀ d φ, FinForm p φ → φ d ≠ 0 → Fil.Keeps (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.cone (fibCone_inner_nonneg B.mass_eq y) 0 (fun d hd => (h.one.1 d fun h0 => hd (by simp [InInitialSpan, h0])).ge)
    (fun φ hφ _ => (h.one.2 φ hφ).ge) hγ
  have zero : ∀ d φ, FinForm p φ → φ d ≠ 0 → ip y (B.F γ d) = 0 ∧ ip y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF : 0 ≤ ip y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH : 0 ≤ ip y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.opp hγ hφ hd).ip_add_ip_nonpos y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.opp hγ hφ hd).keeps_iff y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (finForm_eStar l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.exists_coord
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
theorem keptAll_of_inner_nonneg {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ ip y (B.F 1 d)) (hH : ∀ φ, FinForm p φ → 0 ≤ ip y (B.H 1 φ)) :
    B.KeptAll y := fun d φ hφ hd => by
  have opp := B.opp (IsBoundedBorelProfile.const 1) hφ hd
  exact (opp.keeps_iff y).2 (le_antisymm (opp.ip_add_ip_nonpos y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
theorem fibCone_keptAll : FibCone {y | B.KeptAll y} := by
  have h : ∀ d φ, FinForm p φ → φ d ≠ 0 → FibCone {y | Fil.Keeps (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    fibCone_keeps B.mass_eq (B.opp (IsBoundedBorelProfile.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v hv => hz v hv d φ hφ hd⟩
  simp only [KeptAll, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
def starSq (l : ℝ≥0) : ℝ :=
  nrm (hR p Finset.univ (fun v => l • B.F 1 (planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2
private theorem starSq_eq_theta (l : ℝ≥0) : B.starSq l = (l • B.X).theta := by
  have line : ∀ v, planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v = vecAt v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [Member.theta, Member.lineStar, ← norm_mapFiltration₂ B.φ (B.lg Unit), ← hAll_mapF]
  simp only [starSq, line, B.F_one (vecAt_ne_zero _), Member.smul_F, mapFiltration_smul₃]
  rfl
theorem starSq_eq {l : ℝ≥0} (hl : 0 < l) : B.starSq l = (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have mass : nrm (B.X.f 0) ^ 2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← coneInner_self]
    simpa [BoundedBorelProfile.const, m] using B.B.ip_eq (.const 1) (.const 1)
  rw [starSq_eq_theta, Member.theta_eq B.mass, ← Member.nrm_star B.mass B.X l OnePoint.infty,
    B.B.star_sq B.mass l hl, Member.f, Member.smul_F, nrm_smul, mul_pow, mass, m]
  ring
theorem m_eq_of_le (B' : Bands p M') (hm : B.m Set.univ = B'.m Set.univ) (h : ∀ l, B.starSq l ≤ B'.starSq l) :
    B.m = B'.m := by
  refine measure_eq_of_profileDefectIntegral_le B.m_supp B'.m_supp hm fun l hl => ?_
  have le := h l
  rwa [B.starSq_eq hl, B'.starSq_eq hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end Bands

end AbcFoundations.JetTheory
