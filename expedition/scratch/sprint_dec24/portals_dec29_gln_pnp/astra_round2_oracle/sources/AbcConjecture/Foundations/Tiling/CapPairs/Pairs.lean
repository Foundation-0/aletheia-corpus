module

public import AbcConjecture.Foundations.Tiling.Plane
import AbcConjecture.Foundations.Tiling.SupportFunction.CircleIntegrals

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace AbcFoundations.Tiling.CapPairs
variable {A B C : Type}

structure Selects (pos : A → E2) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, dirForm θ (pos a) ≤ dirForm θ (pos (s θ))
  meas : ∀ a, MeasurableSet {θ | s θ = a}

theorem exists_selects (pos : A → E2) {T : Set A} (hT : T.Finite) (hne : T.Nonempty) :
    ∃ s, Selects pos T s := by
  classical
  let _ : MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h : ∃ s : ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, dirForm θ (pos a) ≤ dirForm θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne' : T.Nonempty := hne
  clear hne
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have hset : MeasurableSet {θ | ∀ a' ∈ T, dirForm θ (pos a') ≤ dirForm θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (SupportFunction.continuous_dirForm _) (SupportFunction.continuous_dirForm _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, dirForm θ (pos a') ≤ dirForm θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite hset measurable_const hmeas⟩
    · beta_reduce
      split_ifs
      · exact mem_cons_self a T
      · exact mem_cons_of_mem (hmem θ)
    · beta_reduce
      split_ifs with hc
      · exact (mem_cons.1 ha').elim (fun h => h ▸ le_rfl) (hc a')
      · push Not at hc
        obtain ⟨a'', ha'', hlt⟩ := hc
        exact (mem_cons.1 ha').elim (fun h => h ▸ hlt.le.trans (hmax θ a'' ha'')) (hmax θ a')

theorem Selects.supp_eq {pos : A → E2} {T : Set A} {s : ℝ → A} (h : Selects pos T s) (hT : T.Finite) (θ : ℝ) :
    supp (pos '' T) θ = dirForm θ (pos (s θ)) :=
  le_antisymm (SupportFunction.supp_le ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (SupportFunction.le_supp (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

variable (node : A → B) (pos : A → E2) (capOf : A → Option C) (capNode : C → B)

def outside (i : C) : Set A := {a | node a = capNode i ∧ capOf a ≠ some i}

def Pair : Type := {j : C × A × A // capOf j.2.1 = some j.1 ∧ j.2.2 ∈ outside node capOf capNode j.1}

variable {node capOf capNode}

namespace Pair
variable (j : Pair node capOf capNode)

def cap : C := j.1.1
def kv : A := j.1.2.1
def xv : A := j.1.2.2

theorem capOf_pairVertex : capOf j.kv = some j.cap := j.2.1
theorem outerVertex_mem_outside : j.xv ∈ outside node capOf capNode j.cap := j.2.2

theorem ext' {j j' : Pair node capOf capNode} (hk : j.kv = j'.kv) (hx : j.cap = j'.cap → j.xv = j'.xv) : j = j' := by
  have hc : j.cap = j'.cap := Option.some.inj (j.capOf_pairVertex.symm.trans (hk ▸ j'.capOf_pairVertex))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))

theorem finite [Finite A] [Finite C] : Finite (Pair node capOf capNode) := Subtype.finite

variable (k : B → ℝ → A) (x : C → ℝ → A)

def angles : Set ℝ := {θ | k (node j.kv) θ = j.kv ∧ x j.cap θ = j.xv}

def dens : ℝ → ℝ := (j.angles k x).indicator fun θ => dirForm θ (pos j.kv) - dirForm θ (pos j.xv)

def weight : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.dens pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure Maximizers (node : A → B) (pos : A → E2) (capOf : A → Option C) (capNode : C → B) (k : B → ℝ → A)
    (x : C → ℝ → A) : Prop where
  cap_node : ∀ a i, capOf a = some i → node a = capNode i
  top : ∀ b, Selects pos {a | node a = b} (k b)
  out : ∀ i, Selects pos (outside node capOf capNode i) (x i)

namespace Maximizers
variable (h : Maximizers node pos capOf capNode k x)
include h

theorem node_pairVertex (j : Pair node capOf capNode) : node j.kv = capNode j.cap := h.cap_node _ _ j.capOf_pairVertex

theorem dens_nonneg (j : Pair node capOf capNode) (θ : ℝ) : 0 ≤ j.dens pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.kv)).max θ j.xv (j.outerVertex_mem_outside.1.trans (h.node_pairVertex j).symm)
  rwa [hθ.1] at this

theorem integrable_dens (j : Pair node capOf capNode) :
    IntervalIntegrable (j.dens pos k x) volume 0 (2 * Real.pi) := by
  have hm : MeasurableSet (j.angles k x) := ((h.top _).meas _).inter ((h.out _).meas _)
  have hi : IntervalIntegrable (fun θ => dirForm θ (pos j.kv) - dirForm θ (pos j.xv)) volume 0 (2 * Real.pi) :=
    ((SupportFunction.continuous_dirForm _).fun_sub (SupportFunction.continuous_dirForm _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩

theorem weight_nonneg (j : Pair node capOf capNode) : 0 ≤ j.weight pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.dens_nonneg j θ) zero_le_two

def pairAt {b : B} {θ : ℝ} {i : C} (hi : capOf (k b θ) = some i) : Pair node capOf capNode :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem dens_pairAt {b : B} {θ : ℝ} {i : C} (hi : capOf (k b θ) = some i) :
    (h.pairAt hi).dens pos k x θ = dirForm θ (pos (k b θ)) - dirForm θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.pairAt hi).angles k x) ⟨congrArg (k · θ) hb, rfl⟩ _

theorem dens_eq_zero {b : B} {θ : ℝ} {j : Pair node capOf capNode} (hb : node j.kv = b)
    (hj : ∀ hi : capOf (k b θ) = some j.cap, j ≠ h.pairAt hi) : j.dens pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk : k b θ = j.kv := hb ▸ hθ.1
  exact hj (hk ▸ j.capOf_pairVertex) (Pair.ext' hk.symm fun _ => hθ.2.symm)

variable [Finite A] [Fintype (Pair node capOf capNode)]

private theorem sum_dens_cap [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node capOf capNode with j.cap = i, j.dens pos k x θ =
      supp (pos '' {a | node a = capNode i}) θ - supp (pos '' outside node capOf capNode i) θ := by
  rw [(h.top _).supp_eq (Set.toFinite _), (h.out _).supp_eq (Set.toFinite _)]
  by_cases hi : capOf (k (capNode i) θ) = some i
  · have hcap : (h.pairAt hi).cap = i := rfl
    rw [sum_eq_single_of_mem (h.pairAt hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.dens_pairAt]
    intro j hj hne
    obtain rfl := (mem_filter.1 hj).2
    exact h.dens_eq_zero (h.node_pairVertex j) fun _ => hne
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.dens_eq_zero (h.node_pairVertex j) fun hi' => absurd hi' hi

theorem sum_weight [DecidableEq C] (i : C) :
    ∑ j : Pair node capOf capNode with j.cap = i, j.weight pos k x =
    HalfPerimeter (pos '' {a | node a = capNode i}) - HalfPerimeter (pos '' outside node capOf capNode i) := by
  have hc : ∀ T : Set A, IntervalIntegrable (supp (pos '' T)) volume 0 (2 * Real.pi) := fun T =>
    (continuous_supp ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.weight, HalfPerimeter]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.integrable_dens j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.sum_dens_cap]

abbrev shrunk (pos : A → E2) (t : Pair node capOf capNode → ℝ) (b : B) : Set E2 :=
  pos '' {a | node a = b ∧ capOf a = none} ∪
    (fun j => AffineMap.lineMap (pos j.kv) (pos j.xv) (t j)) '' {j : Pair node capOf capNode | node j.kv = b}

private theorem supp_sub_le [DecidableEq B] (t : Pair node capOf capNode → ℝ) (b : B) (θ : ℝ) :
    supp (pos '' {a | node a = b}) θ - ∑ j with node (Pair.kv j) = b, t j * Pair.dens pos j k x θ ≤
      supp (shrunk pos t b) θ := by
  have hbd : IsBounded (shrunk pos t b) := (Set.toFinite _).isBounded
  have hb : node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).supp_eq (Set.toFinite _)]
  rcases hi : capOf (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact SupportFunction.le_supp hbd (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.dens_eq_zero (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.pairAt hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.dens_pairAt]
    · refine le_trans (le_of_eq ?_) (SupportFunction.le_supp hbd (Or.inr ⟨h.pairAt hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, SupportFunction.dirForm_add, SupportFunction.dirForm_smul, SupportFunction.dirForm_sub]
      change _ = _ * (dirForm θ (pos (x i θ)) - dirForm θ (pos (k b θ))) + dirForm θ (pos (k b θ))
      ring
    · intro j hj hne
      rw [h.dens_eq_zero (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl : i = j.cap := Option.some.inj (hi.symm.trans hi')
      exact hne

theorem lin [DecidableEq B] (t : Pair node capOf capNode → ℝ) (b : B) :
    HalfPerimeter (pos '' {a | node a = b}) - ∑ j with node (Pair.kv j) = b, t j * Pair.weight pos j k x ≤
      HalfPerimeter (shrunk pos t b) := by
  have hv : IntervalIntegrable (supp (pos '' {a | node a = b})) volume 0 (2 * Real.pi) :=
    (continuous_supp (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs : IntervalIntegrable (supp (shrunk pos t b)) volume 0 (2 * Real.pi) :=
    (continuous_supp (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd : ∀ j ∈ univ.filter fun j => node (Pair.kv j) = b,
      IntervalIntegrable (fun θ => t j * Pair.dens pos j k x θ) volume 0 (2 * Real.pi) :=
    fun j _ => (h.integrable_dens j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hv.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.supp_sub_le t b θ
  rw [intervalIntegral.integral_sub hv hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.weight, HalfPerimeter, ← mul_div_assoc, ← sum_div]
  linarith

end Maximizers

end AbcFoundations.Tiling.CapPairs
