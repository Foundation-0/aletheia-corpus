import PCurvature.DifferentialEquations.Charts
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace PCurvatureTheory
open Matrix
variable {P : Finset ℂ} {G : Type*} [Monoid G]

namespace Chart

inductive Chain : Chart P → Chart P → List (Chart P × Chart P) → Prop
  | nil (i) : Chain i i []
  | cons {i j k : Chart P} {γ} : (i.set ∩ j.set).Nonempty → Chain j k γ → Chain i k ((i, j) :: γ)

variable {i j k : Chart P} {γ γ' : List (Chart P × Chart P)} {M M' : Cochain P G}

theorem Chain.single (h : (i.set ∩ j.set).Nonempty) : Chain i j [(i, j)] := .cons h (.nil j)

theorem Chain.append (h : Chain i j γ) (h' : Chain j k γ') : Chain i k (γ ++ γ') := by
  induction h with
  | nil => exact h'
  | cons o _ ih => exact .cons o (ih h')

theorem Chain.holonomy_conj (h : Chain i j γ) (g : Chart P → G)
    (hM : ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → M' i j * g j = g i * M i j) :
    holonomy M' γ * g j = g i * holonomy M γ := by
  induction h with
  | nil => simp
  | cons o _ ih => rw [holonomy_cons, holonomy_cons, mul_assoc, ih, ← mul_assoc, hM _ _ o, mul_assoc]

theorem Chain.exists_reverse (h : Chain i j γ) (hM : IsCocycle M) :
    ∃ γ', Chain j i γ' ∧ holonomy M γ * holonomy M γ' = 1 ∧ holonomy M γ' * holonomy M γ = 1 := by
  induction h with
  | nil i => exact ⟨[], .nil i, by simp⟩
  | cons o _ ih =>
    obtain ⟨γ', c, l, r⟩ := ih
    obtain ⟨z, a, b⟩ := o
    refine ⟨_, c.append (.single ⟨z, b, a⟩), ?_, ?_⟩ <;> simp only [holonomy_cons, holonomy_append, holonomy_nil, mul_one]
    · rw [mul_assoc, ← mul_assoc (holonomy ..), l, one_mul, hM.inv a b]
    · rw [mul_assoc, ← mul_assoc (M ..), hM.inv b a, one_mul, r]

theorem exists_chain (hi : i.set.Nonempty) (hj : j.set.Nonempty) : ∃ γ, Chain i j γ := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have c := P.finite_toSet.countable.isConnected_compl_of_one_lt_rank (by simp)
  refine c.isPreconnected.induction₂' (fun a b => ∀ i j : Chart P, a ∈ i.set → b ∈ j.set → ∃ γ, Chain i j γ) (fun x hx => ?_)
    (fun x y z _ hy _ h h' i j hi hj => ?_) (notMem ha) (notMem hb) i j ha hb
  · have m := mem_at (P := P) hx
    filter_upwards [nhdsWithin_le_nhds (mem_nhds m)] with y hy
    exact ⟨fun i j hi hj => ⟨_, .cons ⟨x, hi, m⟩ (.single ⟨y, hy, hj⟩)⟩, fun i j hi hj => ⟨_, .cons ⟨y, hi, hy⟩ (.single ⟨x, m, hj⟩)⟩⟩
  · exact ⟨_, (h i _ hi (mem_at hy)).choose_spec.append (h' _ j (mem_at hy) hj).choose_spec⟩

def monodromy (M : Cochain P G) (i : Chart P) : Submonoid G where
  carrier := holonomy M '' {γ | Chain i i γ}
  one_mem' := ⟨[], .nil i, rfl⟩
  mul_mem' := by rintro _ _ ⟨γ, h, rfl⟩ ⟨γ', h', rfl⟩; exact ⟨_, Chain.append h h', holonomy_append ..⟩

theorem exists_gauge (hM : IsCocycle M) (hk : k.set.Nonempty) : ∃ g : Chart P → Gˣ, g k = 1 ∧
    ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → (g i).val * M i j * (g j)⁻¹.val ∈ monodromy M k := by
  have (i : Chart P) : ∃ g : Gˣ, (i = k → g = 1) ∧
      (i.set.Nonempty → ∃ γ γ', Chain k i γ ∧ Chain i k γ' ∧ holonomy M γ = g.val ∧ holonomy M γ' = g⁻¹.val) := by
    by_cases e : i = k
    · subst e; exact ⟨1, fun _ => rfl, fun _ => ⟨_, _, .nil _, .nil _, rfl, rfl⟩⟩
    by_cases n : i.set.Nonempty
    · obtain ⟨γ, c⟩ := exists_chain hk n
      obtain ⟨γ', c', l, r⟩ := c.exists_reverse hM
      exact ⟨⟨_, _, l, r⟩, (absurd · e), fun _ => ⟨_, _, c, c', rfl, rfl⟩⟩
    · exact ⟨1, fun _ => rfl, (absurd · n)⟩
  choose g one h using this
  refine ⟨g, one k rfl, fun i j o => ?_⟩
  obtain ⟨γ, _, c, -, e, -⟩ := h i o.left
  obtain ⟨_, γ', -, c', -, e'⟩ := h j o.right
  exact ⟨_, c.append (.cons o c'), by simp [e, e', mul_assoc]⟩

end Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M M' : Cochain P (Matrix ι ι ℂ)}

def Spans (M : Cochain P (Matrix ι ι ℂ)) : Prop := Submodule.span ℂ (holonomy M '' {γ | Chart.Chain (.at P 0) (.at P 0) γ}) = ⊤

theorem Spans.map (h : Spans M) (σ : ℂ ≃+* ℂ) : Spans fun i j => (M i j).map σ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨x, rfl⟩ := (σ.mapMatrix (m := ι)).surjective x
  induction Submodule.eq_top_iff'.1 h x using Submodule.span_induction with
  | mem x m => obtain ⟨γ, c, rfl⟩ := m; exact Submodule.subset_span ⟨γ, c, holonomy_map σ.mapMatrix γ⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ a => convert Submodule.smul_mem _ (σ c) a; ext; simp

theorem Spans.conj (h : Spans M) (g : Chart P → (Matrix ι ι ℂ)ˣ)
    (hM : ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → M' i j = (g i).val * M i j * (g j)⁻¹.val) : Spans M' := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨x, rfl⟩ : ∃ y, (g (.at P 0)).val * y * (g (.at P 0))⁻¹.val = x :=
    ⟨(g (.at P 0))⁻¹.val * (x * (g (.at P 0)).val), by rw [Units.mul_inv_cancel_left, Units.mul_inv_cancel_right]⟩
  induction Submodule.eq_top_iff'.1 h x using Submodule.span_induction with
  | mem x m =>
    obtain ⟨γ, c, rfl⟩ := m
    exact Submodule.subset_span ⟨γ, c, (Units.eq_mul_inv_iff_mul_eq _).2 <|
      Chart.Chain.holonomy_conj c (g · |>.val) fun i j o => (Units.eq_mul_inv_iff_mul_eq _).1 (hM i j o)⟩
  | zero => simp
  | add x y _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
  | smul c x _ a => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c a

theorem Spans.eq_top (h : Spans M) (W : Chart P → Submodule ℂ (Matrix ι ι ℂ))
    (hW : ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → ∀ g ∈ W i, g * M i j ∈ W j) (h1 : 1 ∈ W (.at P 0)) : W (.at P 0) = ⊤ := by
  have {i j γ} (c : Chart.Chain i j γ) : ∀ g ∈ W i, g * holonomy M γ ∈ W j := by
    induction c with
    | nil => simp
    | cons o _ ih => exact fun g hg => by simpa [mul_assoc] using ih _ (hW _ _ o g hg)
  exact top_unique (h.ge.trans (Submodule.span_le.2 (Set.image_subset_iff.2 fun γ c => by simpa using this c 1 h1)))

theorem spans_iff : Spans M ↔ ∀ u : Matrix ι ι ℂ, (∀ g ∈ Chart.monodromy M (.at P 0), (g * u).trace = 0) → u = 0 := by
  refine ⟨fun h u hu => ?_, fun h => ?_⟩
  · have : traceLinearMap ι ℂ ℂ ∘ₗ .mulRight ℂ u = 0 := LinearMap.ext_on h hu
    exact ext_iff_trace_mul_left.2 fun x => by simpa using congr($this x)
  · by_contra n
    obtain ⟨f, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    let u : Matrix ι ι ℂ := .of fun a b => f (single b a 1)
    have e : f = traceLinearMap ι ℂ ℂ ∘ₗ .mulRight ℂ u := ext_linearMap ℂ fun a b => by ext; simp [u, trace_single_mul]
    have : u = 0 := h u fun g hg => congr($e g).symm.trans (le (Submodule.subset_span hg))
    exact ne (e.trans (by simp [this]))

end PCurvatureTheory
