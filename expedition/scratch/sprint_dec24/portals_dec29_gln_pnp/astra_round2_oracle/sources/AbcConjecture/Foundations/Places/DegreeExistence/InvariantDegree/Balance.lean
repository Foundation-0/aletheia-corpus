module

public import AbcConjecture.Foundations.Places.DegreeExistence.InvariantDegree.GateAndCut

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.InvariantDegree
open Arith

variable {A : Arith}

def Fresh (u : Iso A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.steps),
    cls (HarderNarasimhan.directSumSub U) (word_tensorDirectSum fun j => word_step (hU j)) = u ∧ ∑ j, Real.binEntropy (FiniteLengthSystem.lg (U j)) = h

theorem Fresh.zero : Fresh (0 : Iso A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, cls_of_isEmpty _, by simp⟩

theorem Fresh.step {U : A.M.Sub Unit} (hU : U ∈ A.steps) :
    Fresh (cls U (word_step hU)) (Real.binEntropy (FiniteLengthSystem.lg U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU, cls_congr (tensorDirectSum_unit₂ U) _ _, by simp⟩

theorem Fresh.add {u u' : Iso A} {h h' : ℝ} (hu : Fresh u h) (hu' : Fresh u' h') : Fresh (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.rec hU hU', cls_congr (tensorDirectSum_elim U U') _ _,
    Fintype.sum_sum_type _⟩

theorem Fresh.nsmul {u : Iso A} {h : ℝ} (hu : Fresh u h) (n : ℕ) : Fresh (n • u) (n * h) := by
  induction n with
  | zero => simpa using Fresh.zero
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem HasOperationsOfValue.le_of_eq {a b u t : Iso A} {v h : ℝ} (hop : HasOperationsOfValue a b v) (hu : Fresh u h) (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, hv⟩ := hop
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using Iso.ind with | _ θ T hT
  obtain ⟨f, hf⟩ := cls_eq_iff.1 e
  have hb (k i) (h : p.g k i ≠ 0) : Real.log |(p.g k i : ℝ)| ≤ Real.log p.R := by
    refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h)) ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast p.bound k i
  have h := Cycle.gain_nonpos ⟨p.S, p.word, p.g, p.inj, Real.log p.R, hb, U, hU, T, f, hf⟩
  change p.val - _ ≤ 0 at h
  linarith

theorem nsmul_add_gaugeDirectSum {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c) (n : ℕ) :
    n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_assoc, e, add_left_comm, ih, add_left_comm, add_assoc]

theorem HasOperationsOfValue.le_of_gaugeDirectSum {a b u t c : Iso A} {v h : ℝ} (hop : HasOperationsOfValue a b v) (hu : Fresh u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := HasOperationsOfValue.refl c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((hop.nsmul n).add hw).le_of_eq (t := n • t) (hu.nsmul n) ?_
    have h₁ := nsmul_add_gaugeDirectSum e n
    rw [nsmul_add, nsmul_add] at h₁
    rw [add_right_comm, h₁, add_right_comm]
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n]

abbrev WordGrothendieckGroup (A : Arith) : Type 1 := Algebra.GrothendieckAddGroup (Iso A)
abbrev gr : Iso A →+ WordGrothendieckGroup A := Algebra.GrothendieckAddGroup.of

theorem gr_eq_iff {a b : Iso A} : gr a = gr b ↔ ∃ c, a + c = b + c := by
  have h := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (Iso A))).eq_iff_exists (x := a) (y := b)
  refine h.trans ⟨fun ⟨c, e⟩ => ⟨c, ?_⟩, fun ⟨c, e⟩ => ⟨⟨c, trivial⟩, ?_⟩⟩
  · rwa [add_comm a, add_comm b]
  · rwa [add_comm a, add_comm b] at e

def Made (x : WordGrothendieckGroup A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, HasOperationsOfValue a b v ∧ Fresh u h ∧ x = gr b + gr u - (gr a + gr t) ∧ γ ≤ v - h

theorem Made.zero : Made (0 : WordGrothendieckGroup A) 0 := ⟨0, 0, 0, 0, 0, 0, .zero, .zero, by simp, by simp⟩

theorem Made.add {x y : WordGrothendieckGroup A} {γ δ : ℝ} (hx : Made x γ) (hy : Made y δ) : Made (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, rfl, h₃⟩ := hx
  obtain ⟨a', b', u', t', v', h', h₁', h₂', rfl, h₃'⟩ := hy
  refine ⟨_, _, _, t + t', _, _, h₁.add h₁', h₂.add h₂', ?_, by linarith⟩
  simp only [map_add]
  abel

theorem Made.nsmul {x : WordGrothendieckGroup A} {γ : ℝ} (hx : Made x γ) (n : ℕ) : Made (n • x) (n * γ) := by
  induction n with
  | zero => simpa using Made.zero
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem Made.op {a b : Iso A} {v : ℝ} (h : HasOperationsOfValue a b v) : Made (gr b - gr a) v :=
  ⟨a, b, 0, 0, v, 0, h, .zero, by simp, by simp⟩

theorem Made.fresh {u : Iso A} {h : ℝ} (hu : Fresh u h) : Made (gr u) (-h) :=
  ⟨0, 0, u, 0, 0, h, .zero, hu, by simp, by simp⟩

theorem Made.neg (t : Iso A) : Made (-gr t) 0 := ⟨0, 0, 0, t, 0, 0, .zero, .zero, by simp, by simp⟩

theorem Made.nonpos {γ : ℝ} (h : Made (0 : WordGrothendieckGroup A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, e, h₃⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, gr_eq_iff] at e
  obtain ⟨c, e⟩ := e
  linarith [h₁.le_of_gaugeDirectSum h₂ e]

end AbcFoundations.InvariantDegree
