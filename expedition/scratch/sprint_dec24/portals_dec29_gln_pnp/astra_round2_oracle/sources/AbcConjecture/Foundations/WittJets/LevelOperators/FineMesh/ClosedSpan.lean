module

public import AbcConjecture.Foundations.WittJets.LevelOperators.FunctionalCalculus

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AbcFoundations.WittJets.FineAux
open HCone AbcFoundations.JetTheory
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def spanSets {X : Type} (S : Set (X → K)) : Set (Set X) := {E | E.indicator 1 ∈ Submodule.span K S}

theorem span_mul_mem {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) {f g : X → K}
    (hf : f ∈ Submodule.span K S) (hg : g ∈ Submodule.span K S) : f * g ∈ Submodule.span K S := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul a ha b hb

theorem isSetRing_spanSets {X : Type} {S : Set (X → K)} (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S) :
    IsSetRing (spanSets S) where
  empty_mem := by
    show _ ∈ Submodule.span K S
    rw [Set.indicator_empty]
    exact Submodule.zero_mem _
  union_mem := by
    intro E F hE hF
    have e : (E ∪ F).indicator (1 : X → K) = E.indicator 1 + F.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hE hF) (span_mul_mem mul hE hF)
  sdiff_mem := by
    intro E F hE hF
    have e : (E \ F).indicator (1 : X → K) = E.indicator 1 - E.indicator 1 * F.indicator 1 := by
      funext x
      by_cases h₁ : x ∈ E <;> by_cases h₂ : x ∈ F <;> simp [h₁, h₂]
    show _ ∈ Submodule.span K S
    rw [e]
    exact Submodule.sub_mem _ hE (span_mul_mem mul hE hF)

variable {C : CellAlg X (M.Sub Unit)} {x y : M.F} {c : ℝ}

theorem shifts_of_mem_span {S : Set (X → K)} (simp : ∀ f ∈ S, IsSimp f) (sh : ∀ f ∈ S, Shifts (cfn C f) x y c)
    {f : X → K} (hf : f ∈ Submodule.span K S) : IsSimp f ∧ Shifts (cfn C f) x y c := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact ⟨simp f hf, sh f hf⟩
  | zero =>
    have h0 : IsSimp (0 : X → K) := IsSimp.const 0
    refine ⟨h0, ?_⟩
    have : cfn C (0 : X → K) = 0 := by simpa using cellCalculus_smul (C := C) (0 : K) h0
    rw [this]
    exact Shifts.zero
  | add f g _ _ hf hg =>
    refine ⟨hf.1.map₂ hg.1 (· + ·), ?_⟩
    rw [cellCalculus_add hf.1 hg.1]
    exact hf.2.add hg.2
  | smul a f _ hf =>
    refine ⟨hf.1.map (a • ·), ?_⟩
    rw [cellCalculus_smul a hf.1]
    exact hf.2.smul a

theorem shifts_of_span {S : Set (X → K)} (one : 1 ∈ S) (mul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (simp : ∀ f ∈ S, IsSimp f) (sh : ∀ f ∈ S, Shifts (cfn C f) x y c)
    {r : X → Y} (hr : Measurable[.generateFrom (spanSets S)] r) {g : Y → K} (hg : IsSimp g) :
    Shifts (cfn C (g ∘ r)) x y c := by
  refine shifts_cellCalculus_of_ring (isSetRing_spanSets mul) ?_ ?_ ?_ ?_ fun k => hr (hg.meas k)
  · show _ ∈ Submodule.span K S
    rw [Set.indicator_univ]
    exact Submodule.subset_span one
  · intro E hE
    have h := (shifts_of_mem_span simp sh hE).1.meas 1
    convert h using 1
    ext a
    by_cases ha : a ∈ E <;> simp [ha]
  · exact fun E hE => (shifts_of_mem_span simp sh hE).2
  · exact hg.cnt.mono (Set.range_comp_subset_range r g)

theorem measurable_of_mem {X : Type} {S : Set (X → K)} {r : X → Y}
    (h : ∀ T, MeasurableSet T → (r ⁻¹' T).indicator 1 ∈ S) : Measurable[.generateFrom (spanSets S)] r :=
  fun T hT => MeasurableSpace.measurableSet_generateFrom (Submodule.subset_span (h T hT))

theorem units_inv_eq_cfn_inv {f : X → Kˣ} (hf : IsSimp f) {u : (End M)ˣ} (hu : u.1 = cfn C fun a => f a) :
    u⁻¹.1 = cfn C fun a => ((f a)⁻¹ : Kˣ) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [hu, ← cellCalculus_mul (hf.map Units.val) (hf.map fun t => ((t⁻¹ : Kˣ) : K)), ← cellFunction_one (C := C)]
  congr 1
  funext a
  simp

theorem measurable_meshFloor (p D : ℕ) : Measurable (flr p D) := (measurable_id.mul_const _).floor

theorem isSimp_meshFloor (p D : ℕ) : IsSimp (flr p D) := IsSimp.of_int (measurable_meshFloor p D)

theorem meshFloor_add_inv_pow {p : ℕ} {D : ℕ} (hp : (p : ℝ) ^ D ≠ 0) (a : ℝ) :
    flr p D (a + 1 / (p : ℝ) ^ D) = flr p D a + 1 := by
  rw [flr, flr, add_mul, one_div_mul_cancel hp, Int.floor_add_one]

def red (p D : ℕ) (a : ℝ) : ℝ := a - flr p D a * (1 / (p : ℝ) ^ D)

theorem measurable_red (p D : ℕ) : Measurable (red p D) :=
  measurable_id.sub (((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (measurable_meshFloor p D)).mul_const _)

theorem red_periodic (p D : ℕ) : Function.Periodic (red p D) (1 / (p : ℝ) ^ D) := by
  intro a
  by_cases hp : (p : ℝ) ^ D = 0
  · simp [hp]
  · rw [red, red, meshFloor_add_inv_pow hp]
    push_cast
    ring

theorem periodic_red {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Function.Periodic f (1 / (p : ℝ) ^ D)) (a : ℝ) :
    f (red p D a) = f a := hf.sub_int_mul_eq _

end AbcFoundations.WittJets.FineAux
