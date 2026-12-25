import Conjectures.SearlesCertificate
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.Combination

/-!
# Searles' conjecture: flippable pairs and facets of the eight-atom chamber

This module identifies the integer certificate of `SearlesCertificate` (by @farilyaz)
with the geometric objects in the statement. For the weights
`(35, 73, 96, 143, 192, 402, 420, 804)`, the order on subsets of eight atoms has exactly
35 flippable pairs, every flip is representable, and the closed chamber of the order in the
probability simplex has exactly 35 facets. Both exceed the Fibonacci number 34.

The counterexample and its integer certificate are by @farilyaz.
-/

namespace Searles

open Filter Topology

abbrev Vector8 := Fin 8 → ℝ

/-- The sum of the entries of `x` over a set of atoms. -/
noncomputable def total (x : Vector8) (a : Finset (Fin 8)) : ℝ := ∑ i ∈ a, x i

def weightNat : Fin 8 → ℕ := ![35, 73, 96, 143, 192, 402, 420, 804]

noncomputable def weight : Vector8 := fun i => (weightNat i : ℝ)

/-- The closed chamber in the probability simplex of the order defined by `weight`. -/
def chamber : Set Vector8 :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ a b, total weight a < total weight b → total x a ≤ total x b}

/-- A facet is an exposed face of the chamber of dimension six. -/
def IsFacet (f : Set Vector8) : Prop :=
  (∃ (l : Vector8 →ₗ[ℝ] ℝ) (c : ℝ), (∀ x ∈ chamber, l x ≤ c) ∧
      f = {x ∈ chamber | l x = c}) ∧
  Module.finrank ℝ (Submodule.span ℝ {v | ∃ x ∈ f, ∃ y ∈ f, v = x - y}) = 6

/-! ## Masks and sets of atoms -/

def atoms (m : ℕ) : Finset (Fin 8) := Finset.univ.filter fun i => m.testBit i.val

def ordMask (t : Fin 256) : ℕ := originalOrder.getD t.val 0

def atomsAt (t : Fin 256) : Finset (Fin 8) := atoms (ordMask t)

def sumNat (a : Finset (Fin 8)) : ℕ := ∑ i ∈ a, weightNat i

lemma total_weight (a : Finset (Fin 8)) : total weight a = (sumNat a : ℝ) := by
  simp [total, weight, sumNat]

lemma total_weight_lt (a b : Finset (Fin 8)) :
    total weight a < total weight b ↔ sumNat a < sumNat b := by
  rw [total_weight, total_weight, Nat.cast_lt]

lemma sumNat_step : ∀ t : Fin 255, sumNat (atomsAt t.castSucc) < sumNat (atomsAt t.succ) := by
  decide +kernel

lemma sumNat_strictMono : StrictMono fun t => sumNat (atomsAt t) :=
  Fin.strictMono_iff_lt_succ.2 sumNat_step

lemma atomsAt_bijective : Function.Bijective atomsAt := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun s t h => sumNat_strictMono.injective (by simp only [h]), by simp⟩

lemma ordMask_lt : ∀ t : Fin 256, ordMask t < 256 := by decide +kernel

/-! ## The essential normals -/

def pairAt (k : Fin 35) : Pair := (witnesses.getD k.val ((0, 0), [])).1

def lowSet (k : Fin 35) : Finset (Fin 8) := atoms (pairAt k).1

def highSet (k : Fin 35) : Finset (Fin 8) := atoms (pairAt k).2

/-- The normal of the `k`-th wall. -/
def ess (k : Fin 35) (i : Fin 8) : ℤ :=
  (if i ∈ highSet k then 1 else 0) - (if i ∈ lowSet k then 1 else 0)

/-- A positive integer point on the `k`-th wall. -/
def wallNat (k : Fin 35) (i : Fin 8) : ℕ :=
  (wallWeights (pairAt k) (witnesses.getD k.val ((0, 0), [])).2).getD i.val 0

def cert : List (List (Fin 35)) := [
  [0, 1, 3, 3, 6, 15], [0, 0, 3, 3, 6, 17], [0, 3, 6, 15], [1, 3], [0, 3, 6, 15], [0, 3],
  [0, 3, 6, 17], [10, 16], [4, 18], [6, 19], [0, 3], [6, 16], [4, 19], [1, 3], [4, 18], [10, 15],
  [4, 18], [1, 3], [4, 19], [6, 16], [0, 3], [6, 19], [4, 18], [10, 16], [0, 3, 6, 17], [0], [3],
  [0, 6], [3, 15], [1], [3], [0, 6], [3, 15], [2], [0, 3, 6], [15], [3], [1], [4], [1, 3], [15],
  [3], [0], [6], [0, 3], [17], [10, 16], [7], [16], [10], [17], [5], [19], [6], [16], [11], [15],
  [8], [19], [4], [18], [10], [15], [9], [15], [10], [18], [4], [19], [8], [15], [11], [16], [6],
  [19], [5], [17], [10], [16], [7], [10, 16], [17], [12], [25], [6], [0], [3], [15], [13], [25],
  [4], [1], [3], [15], [14], [26], [2], [20], [25], [13], [27], [3], [1], [20], [25], [12], [29],
  [3], [0], [22], [10, 16], [30], [21], [33], [22], [28], [24], [29], [21], [34], [20], [31],
  [24], [27], [23], [33], [20], [32], [20], [33], [23], [27], [24], [31], [20], [34], [21], [29],
  [24], [28], [22], [33], [21], [30], [10, 16], [22], [0], [3], [29], [12], [25], [20], [1], [3],
  [27], [13], [25], [20], [2], [26], [14], [15], [3], [1], [4], [25], [13], [15], [3], [0], [6],
  [25], [12], [17], [10, 16], [7], [16], [10], [17], [5], [19], [6], [16], [11], [15], [8], [19],
  [4], [18], [10], [15], [9], [15], [10], [18], [4], [19], [8], [15], [11], [16], [6], [19], [5],
  [17], [10], [16], [7], [10, 16], [17], [0, 3], [6], [0], [3], [15], [1, 3], [4], [1], [3],
  [15], [0, 3, 6], [2], [3, 15], [0, 6], [3], [1], [3, 15], [0, 6], [3], [0], [0, 3, 6, 17],
  [10, 16], [4, 18], [6, 19], [0, 3], [6, 16], [4, 19], [1, 3], [4, 18], [10, 15], [4, 18],
  [1, 3], [4, 19], [6, 16], [0, 3], [6, 19], [4, 18], [10, 16], [0, 3, 6, 17], [0, 3],
  [0, 3, 6, 15], [1, 3], [0, 3, 6, 15], [0, 0, 3, 3, 6, 17], [0, 1, 3, 3, 6, 15]]

/-- The difference of the indicators of consecutive sets in the order. -/
def step (t : Fin 255) (i : Fin 8) : ℤ :=
  (if i ∈ atomsAt t.succ then 1 else 0) - (if i ∈ atomsAt t.castSucc then 1 else 0)

def certAt (t : Fin 255) : List (Fin 35) := cert.getD t.val []

lemma certAt_spec : ∀ t : Fin 255, certAt t ≠ [] ∧
    ∀ i, step t i = ((certAt t).map fun k => ess k i).sum := by
  decide +kernel

lemma low_lt_high : ∀ k, sumNat (lowSet k) < sumNat (highSet k) := by decide +kernel

lemma ess_nonconstant : ∀ k, ∃ i j, ess k i ≠ ess k j := by decide +kernel

lemma wallNat_pos : ∀ k i, 0 < wallNat k i := by decide +kernel

lemma wallNat_self : ∀ k, ∑ i, ess k i * (wallNat k i : ℤ) = 0 := by decide +kernel

lemma wallNat_other : ∀ k m, m ≠ k → 0 < ∑ i, ess m i * (wallNat k i : ℤ) := by
  decide +kernel

/-! ## The chamber as a polytope with 35 inequalities -/

/-- The pairing of an integer or real normal with a point. -/
def dot (g x : Vector8) : ℝ := ∑ i, g i * x i

def essR (k : Fin 35) : Vector8 := fun i => (ess k i : ℝ)

def dotL (g : Vector8) : Vector8 →ₗ[ℝ] ℝ where
  toFun x := dot g x
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [dot, Finset.mul_sum, mul_left_comm]

@[simp] lemma dotL_apply (g x : Vector8) : dotL g x = dot g x := rfl

lemma dot_add (g x y : Vector8) : dot g (x + y) = dot g x + dot g y := (dotL g).map_add x y

lemma dot_sub (g x y : Vector8) : dot g (x - y) = dot g x - dot g y := (dotL g).map_sub x y

lemma dot_smul (g x : Vector8) (c : ℝ) : dot g (c • x) = c * dot g x := (dotL g).map_smul c x

lemma dot_single (g : Vector8) (i : Fin 8) : dot g (Pi.single i 1) = g i := by
  simp [dot, Pi.single_apply]

lemma sum_ite_mem (x : Vector8) (a : Finset (Fin 8)) :
    ∑ i, ((if i ∈ a then (1 : ℤ) else 0 : ℤ) : ℝ) * x i = total x a := by
  simp [total, ite_mul, Finset.sum_ite_mem]

lemma dot_essR (k : Fin 35) (x : Vector8) :
    dot (essR k) x = total x (highSet k) - total x (lowSet k) := by
  rw [← sum_ite_mem, ← sum_ite_mem, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [essR, ess, Int.cast_sub, sub_mul]

lemma step_diff (t : Fin 255) (x : Vector8) :
    total x (atomsAt t.succ) - total x (atomsAt t.castSucc) =
      ((certAt t).map fun k => dot (essR k) x).sum := by
  have h : total x (atomsAt t.succ) - total x (atomsAt t.castSucc) =
      ∑ i, (step t i : ℝ) * x i := by
    rw [← sum_ite_mem, ← sum_ite_mem, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [step, Int.cast_sub, sub_mul]
  have key : ∀ L : List (Fin 35),
      ∑ i, (((L.map fun k => ess k i).sum : ℤ) : ℝ) * x i =
        (L.map fun k => dot (essR k) x).sum := by
    intro L
    induction L with
    | nil => simp
    | cons k L ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib,
        ih]
      rfl
  rw [h, ← key]
  simp only [(certAt_spec t).2]

lemma chain_mono (x : Vector8) (h : ∀ k, 0 ≤ dot (essR k) x) :
    Monotone fun t => total x (atomsAt t) := by
  refine Fin.monotone_iff_le_succ.2 fun t => ?_
  have := step_diff t x
  have h0 : 0 ≤ ((certAt t).map fun k => dot (essR k) x).sum :=
    List.sum_nonneg fun y hy => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
      exact h k
  linarith

lemma chain_strictMono (x : Vector8) (h : ∀ k, 0 < dot (essR k) x) :
    StrictMono fun t => total x (atomsAt t) := by
  refine Fin.strictMono_iff_lt_succ.2 fun t => ?_
  have := step_diff t x
  have h0 : 0 < ((certAt t).map fun k => dot (essR k) x).sum :=
    List.sum_pos _ (fun y hy => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
      exact h k) (by simpa using (certAt_spec t).1)
  linarith

lemma exists_position (a : Finset (Fin 8)) : ∃ t, atomsAt t = a := atomsAt_bijective.2 a

lemma position_lt {s t : Fin 256} (h : sumNat (atomsAt s) < sumNat (atomsAt t)) : s < t :=
  sumNat_strictMono.lt_iff_lt.1 h

lemma coord_nonneg (x : Vector8) (h : ∀ k, 0 ≤ dot (essR k) x) (i : Fin 8) : 0 ≤ x i := by
  obtain ⟨s, hs⟩ := exists_position ∅
  obtain ⟨t, ht⟩ := exists_position {i}
  have hst : s < t := by
    refine position_lt ?_
    rw [hs, ht]
    have : ∀ i : Fin 8, 0 < weightNat i := by decide
    simpa [sumNat] using this i
  simpa [hs, ht, total] using chain_mono x h hst.le

lemma coord_pos (x : Vector8) (h : ∀ k, 0 < dot (essR k) x) (i : Fin 8) : 0 < x i := by
  obtain ⟨s, hs⟩ := exists_position ∅
  obtain ⟨t, ht⟩ := exists_position {i}
  have hst : s < t := by
    refine position_lt ?_
    rw [hs, ht]
    have : ∀ i : Fin 8, 0 < weightNat i := by decide
    simpa [sumNat] using this i
  simpa [hs, ht, total] using chain_strictMono x h hst

/-- The chamber is cut out of the simplex by the 35 wall inequalities. -/
theorem mem_chamber_iff (x : Vector8) :
    x ∈ chamber ↔ (∑ i, x i) = 1 ∧ ∀ k, 0 ≤ dot (essR k) x := by
  constructor
  · rintro ⟨-, h1, h⟩
    refine ⟨h1, fun k => ?_⟩
    have := h _ _ ((total_weight_lt _ _).2 (low_lt_high k))
    rw [dot_essR]
    linarith
  · rintro ⟨h1, h⟩
    refine ⟨coord_nonneg x h, h1, fun a b hab => ?_⟩
    obtain ⟨s, rfl⟩ := exists_position a
    obtain ⟨t, rfl⟩ := exists_position b
    exact chain_mono x h (position_lt ((total_weight_lt _ _).1 hab)).le

/-! ## The chamber is the closure of the region of the order -/

/-- The positive points of the simplex which order the subsets as `weight` does. -/
def region : Set Vector8 :=
  {x | (∀ i, 0 < x i) ∧ (∑ i, x i) = 1 ∧
    ∀ a b, total weight a < total weight b → total x a < total x b}

theorem closure_region : closure region = chamber := by
  have hsub : region ⊆ chamber := fun x hx =>
    ⟨fun i => (hx.1 i).le, hx.2.1, fun a b h => (hx.2.2 a b h).le⟩
  have hclosed : IsClosed chamber := by
    have : chamber = {x | ∑ i, x i = 1} ∩ ⋂ k, {x | 0 ≤ dot (essR k) x} := by
      ext x
      simp [mem_chamber_iff]
    rw [this]
    refine (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun k => isClosed_le continuous_const ?_)
    unfold dot
    fun_prop
  refine Set.Subset.antisymm (closure_minimal hsub hclosed) fun z hz => ?_
  set W : ℝ := ∑ i, weight i with hW
  have wpos : ∀ i : Fin 8, 0 < weight i := fun i => by
    have : ∀ i : Fin 8, 0 < weightNat i := by decide
    exact Nat.cast_pos.2 (this i)
  have hW0 : 0 < W := Finset.sum_pos (fun i _ => wpos i) Finset.univ_nonempty
  set p : Vector8 := W⁻¹ • weight with hp
  have ptot : ∀ a, total p a = W⁻¹ * total weight a := fun a => by
    simp [total, hp, Finset.mul_sum]
  have line : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (1 - t) • z + t • p ∈ region := by
    rintro t ⟨ht0, ht1⟩
    have tot : ∀ a, total ((1 - t) • z + t • p) a = (1 - t) * total z a + t * total p a :=
      fun a => by simp [total, Finset.sum_add_distrib, Finset.mul_sum]
    refine ⟨fun i => ?_, ?_, fun a b h => ?_⟩
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hz.1 i))
        (mul_pos ht0 (mul_pos (inv_pos.2 hW0) (wpos i)))
    · have : ∑ i, p i = 1 := by
        simp only [hp, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hW]
        exact inv_mul_cancel₀ hW0.ne'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hz.2.1, this]
      ring
    · rw [tot, tot, ptot, ptot]
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (hz.2.2 a b h) (by linarith))
        (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h (inv_pos.2 hW0)) ht0)
  have hc : Continuous fun t : ℝ => (1 - t) • z + t • p := by fun_prop
  have hlim : Tendsto (fun t : ℝ => (1 - t) • z + t • p) (𝓝[>] 0) (𝓝 z) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  exact mem_closure_of_tendsto hlim
    (Filter.mem_of_superset (Ioc_mem_nhdsGT one_pos) line)

/-! ## Linear algebra of a wall -/

def one8 : Vector8 := fun _ => 1

lemma dot_one (x : Vector8) : dot one8 x = ∑ i, x i := by simp [dot, one8]

def pairMap (k : Fin 35) : Vector8 →ₗ[ℝ] ℝ × ℝ := (dotL one8).prod (dotL (essR k))

lemma mem_ker_pairMap (k : Fin 35) (v : Vector8) :
    v ∈ (pairMap k).ker ↔ dot one8 v = 0 ∧ dot (essR k) v = 0 := by
  simp [pairMap, LinearMap.mem_ker]

lemma essR_nonconstant (k : Fin 35) : ∃ i j, essR k j - essR k i ≠ 0 := by
  obtain ⟨i, j, h⟩ := ess_nonconstant k
  refine ⟨i, j, sub_ne_zero.2 ?_⟩
  simpa [essR] using fun e : ess k j = ess k i => h e.symm

lemma finrank_ker_pairMap (k : Fin 35) : Module.finrank ℝ (pairMap k).ker = 6 := by
  have hs : Function.Surjective (pairMap k) := by
    rintro ⟨u, v⟩
    obtain ⟨i, j, h⟩ := essR_nonconstant k
    set b := (v - u * essR k i) / (essR k j - essR k i) with hb
    refine ⟨(u - b) • Pi.single i 1 + b • Pi.single j 1, ?_⟩
    have hb' : b * (essR k j - essR k i) = v - u * essR k i := by
      rw [hb, div_mul_cancel₀ _ h]
    refine Prod.ext ?_ ?_
    · simp [pairMap, dot_add, dot_smul, dot_single, one8]
    · simp only [pairMap, LinearMap.prod_apply, Function.prod, dotL_apply, dot_add, dot_smul,
        dot_single]
      linear_combination hb'
  have h := LinearMap.finrank_range_add_finrank_ker (pairMap k)
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
  simp at h
  omega

lemma finrank_ker_one : Module.finrank ℝ (dotL one8).ker = 7 := by
  have hs : Function.Surjective (dotL one8) := fun u =>
    ⟨u • Pi.single 0 1, by simp [dot_single, one8]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (dotL one8)
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
  simp at h
  omega

/-- The point of the simplex in the relative interior of the `k`-th wall. -/
noncomputable def wallPoint (k : Fin 35) : Vector8 :=
  (∑ i, (wallNat k i : ℝ))⁻¹ • fun i => (wallNat k i : ℝ)

lemma wallSum_pos (k : Fin 35) : 0 < ∑ i, (wallNat k i : ℝ) :=
  Finset.sum_pos (fun i _ => Nat.cast_pos.2 (wallNat_pos k i)) Finset.univ_nonempty

lemma wallPoint_pos (k : Fin 35) (i : Fin 8) : 0 < wallPoint k i :=
  mul_pos (inv_pos.2 (wallSum_pos k)) (Nat.cast_pos.2 (wallNat_pos k i))

lemma wallPoint_sum (k : Fin 35) : ∑ i, wallPoint k i = 1 := by
  simp only [wallPoint, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ (wallSum_pos k).ne'

lemma dot_wallPoint (k m : Fin 35) : dot (essR m) (wallPoint k) =
    (∑ i, (wallNat k i : ℝ))⁻¹ * ((∑ i, ess m i * (wallNat k i : ℤ) : ℤ) : ℝ) := by
  rw [wallPoint, dot_smul]
  simp [dot, essR]

lemma wallPoint_self (k : Fin 35) : dot (essR k) (wallPoint k) = 0 := by
  rw [dot_wallPoint, wallNat_self, Int.cast_zero, mul_zero]

lemma wallPoint_other (k m : Fin 35) (h : m ≠ k) : 0 < dot (essR m) (wallPoint k) := by
  rw [dot_wallPoint]
  exact mul_pos (inv_pos.2 (wallSum_pos k)) (by exact_mod_cast wallNat_other k m h)

/-- A functional vanishing on the directions of a wall and at one of its points also vanishes
at the chosen interior point of that wall. -/
lemma dot_wallPoint_eq_zero (k : Fin 35) (g z : Vector8)
    (hg : ∀ v ∈ (pairMap k).ker, dot g v = 0) (hz1 : ∑ i, z i = 1)
    (hzk : dot (essR k) z = 0) (hz : dot g z = 0) : dot g (wallPoint k) = 0 := by
  obtain ⟨i, j, h⟩ := essR_nonconstant k
  set β := (g j - g i) / (essR k j - essR k i) with hβ
  set α := g i - β * essR k i with hα
  have hβ' : β * (essR k j - essR k i) = g j - g i := by rw [hβ, div_mul_cancel₀ _ h]
  have key : ∀ h' : Fin 8, g h' = α + β * essR k h' := by
    intro h'
    set b := (essR k h' - essR k i) / (essR k j - essR k i) with hb
    have hb' : b * (essR k j - essR k i) = essR k h' - essR k i := by
      rw [hb, div_mul_cancel₀ _ h]
    have hv : Pi.single h' 1 - (1 - b) • Pi.single i 1 - b • Pi.single j 1 ∈
        (pairMap k).ker := by
      rw [mem_ker_pairMap]
      refine ⟨by simp [dot_sub, dot_smul, dot_single, one8], ?_⟩
      simp only [dot_sub, dot_smul, dot_single]
      linear_combination -hb'
    have := hg _ hv
    simp only [dot_sub, dot_smul, dot_single] at this
    have hbg : b * (g j - g i) = β * (essR k h' - essR k i) := by
      rw [← hβ', ← hb']
      ring
    rw [hα]
    linear_combination this + hbg
  have expand : ∀ x : Vector8, dot g x = α * (∑ i, x i) + β * dot (essR k) x := by
    intro x
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [key h']
    ring
  have hα0 : α = 0 := by
    have := expand z
    rw [hz, hz1, hzk] at this
    linear_combination -this
  rw [expand, hα0, wallPoint_self, zero_mul, mul_zero, add_zero]

/-! ## The facets -/

/-- The `k`-th wall of the chamber. -/
def wall (k : Fin 35) : Set Vector8 := {x | x ∈ chamber ∧ dot (essR k) x = 0}

abbrev directions (f : Set Vector8) : Submodule ℝ Vector8 :=
  Submodule.span ℝ {v | ∃ x ∈ f, ∃ y ∈ f, v = x - y}

lemma sub_mem_directions {f : Set Vector8} {x y : Vector8} (hx : x ∈ f) (hy : y ∈ f) :
    x - y ∈ directions f := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

lemma wallPoint_mem (k : Fin 35) : wallPoint k ∈ wall k := by
  refine ⟨(mem_chamber_iff _).2 ⟨wallPoint_sum k, fun m => ?_⟩, wallPoint_self k⟩
  rcases eq_or_ne m k with rfl | h
  · exact (wallPoint_self m).ge
  · exact (wallPoint_other k m h).le

lemma eventually_pos_line (g p v : Vector8) (h : 0 < dot g p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < dot g (p + t • v) := by
  have hc : Continuous fun t : ℝ => dot g (p + t • v) := by
    simp only [dot_add, dot_smul]
    fun_prop
  exact hc.continuousAt.eventually_const_lt (by simpa using h)

lemma directions_wall (k : Fin 35) : directions (wall k) = (pairMap k).ker := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro v ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_ker_pairMap, dot_sub, dot_sub, dot_one, dot_one, hx.2, hy.2,
      ((mem_chamber_iff x).1 hx.1).1, ((mem_chamber_iff y).1 hy.1).1]
    simp
  · intro v hv
    rw [mem_ker_pairMap] at hv
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ m, m ≠ k → 0 < dot (essR m) (wallPoint k + t • v) := by
      rw [eventually_all]
      intro m
      rcases eq_or_ne m k with h | h
      · exact Eventually.of_forall fun _ hm => absurd h hm
      · exact (eventually_pos_line _ _ v (wallPoint_other k m h)).mono fun _ ht _ => ht
    have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∀ m, m ≠ k → 0 < dot (essR m) (wallPoint k + t • v)) ∧ 0 < t :=
      (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨t, ht, ht0⟩ := hev'.exists
    have h0 : dot (essR k) (wallPoint k + t • v) = 0 := by
      rw [dot_add, dot_smul, wallPoint_self, hv.2, mul_zero, add_zero]
    have hm : wallPoint k + t • v ∈ wall k := by
      refine ⟨(mem_chamber_iff _).2 ⟨?_, fun m => ?_⟩, h0⟩
      · rw [← dot_one, dot_add, dot_smul, hv.1, mul_zero, add_zero, dot_one, wallPoint_sum]
      · rcases eq_or_ne m k with rfl | h
        · exact h0.ge
        · exact (ht m h).le
    have := (directions (wall k)).smul_mem t⁻¹ (sub_mem_directions hm (wallPoint_mem k))
    rwa [add_sub_cancel_left, inv_smul_smul₀ ht0.ne'] at this

theorem isFacet_wall (k : Fin 35) : IsFacet (wall k) := by
  refine ⟨⟨-dotL (essR k), 0, fun x hx => ?_, ?_⟩, ?_⟩
  · simpa using ((mem_chamber_iff x).1 hx).2 k
  · ext x
    simp [wall]
  · change Module.finrank ℝ (directions (wall k)) = 6
    rw [directions_wall, finrank_ker_pairMap]

theorem wall_injective : Function.Injective wall := by
  intro k m h
  by_contra hne
  have h1 := wallPoint_mem k
  rw [h] at h1
  exact (wallPoint_other k m (Ne.symm hne)).ne' h1.2

lemma convex_chamber : Convex ℝ chamber := by
  intro x hx y hy a b ha hb hab
  rw [mem_chamber_iff] at hx hy ⊢
  refine ⟨?_, fun k => ?_⟩
  · rw [← dot_one, dot_add, dot_smul, dot_smul, dot_one, dot_one, hx.1, hy.1]
    linear_combination hab
  · rw [dot_add, dot_smul, dot_smul]
    exact add_nonneg (mul_nonneg ha (hx.2 k)) (mul_nonneg hb (hy.2 k))

/-- A nonempty convex set has a point at which a finite family of functionals, all
nonnegative on the set, vanish only if they vanish on the whole set. -/
lemma exists_generic_point {ι : Type*} [Fintype ι] (f : Set Vector8) (hf : Convex ℝ f)
    (hne : f.Nonempty) (g : ι → Vector8) (hg : ∀ n, ∀ x ∈ f, 0 ≤ dot (g n) x) :
    ∃ z ∈ f, ∀ n, dot (g n) z = 0 → ∀ x ∈ f, dot (g n) x = 0 := by
  obtain ⟨x0, hx0⟩ := hne
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨x0, hx0, fun n => (IsEmpty.false n).elim⟩
  have hpick : ∀ n, ∃ y ∈ f, (∃ x ∈ f, 0 < dot (g n) x) → 0 < dot (g n) y := by
    intro n
    by_cases h : ∃ x ∈ f, 0 < dot (g n) x
    · obtain ⟨y, hy, hpos⟩ := h
      exact ⟨y, hy, fun _ => hpos⟩
    · exact ⟨x0, hx0, fun h' => absurd h' h⟩
  choose y hy hpos using hpick
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨∑ n, (Fintype.card ι : ℝ)⁻¹ • y n, ?_, fun n hn x hx => ?_⟩
  · refine hf.sum_mem (fun _ _ => (inv_pos.2 hc).le) ?_ (fun n _ => hy n)
    simp [hc.ne']
  · refine le_antisymm (le_of_not_gt fun h => ?_) (hg n x hx)
    have hsum : dot (g n) (∑ m, (Fintype.card ι : ℝ)⁻¹ • y m) =
        ∑ m, (Fintype.card ι : ℝ)⁻¹ * dot (g n) (y m) := by
      rw [← dotL_apply, map_sum]
      simp
    have : 0 < ∑ m, (Fintype.card ι : ℝ)⁻¹ * dot (g n) (y m) :=
      Finset.sum_pos' (fun m _ => mul_nonneg (inv_pos.2 hc).le (hg n _ (hy m)))
        ⟨n, Finset.mem_univ _, mul_pos (inv_pos.2 hc) (hpos n ⟨x, hx, h⟩)⟩
    rw [hsum] at hn
    exact this.ne' hn

theorem eq_wall_of_isFacet (f : Set Vector8) (hf : IsFacet f) : ∃ k, f = wall k := by
  obtain ⟨⟨l, c, hl, hfl⟩, hdim⟩ := hf
  change Module.finrank ℝ (directions f) = 6 at hdim
  have hmem : ∀ x, x ∈ f ↔ x ∈ chamber ∧ l x = c := fun x => by rw [hfl]; rfl
  have hsub : ∀ x ∈ f, x ∈ chamber := fun x hx => ((hmem x).1 hx).1
  have hne : f.Nonempty := by
    rcases f.eq_empty_or_nonempty with h | h
    · have : directions f = ⊥ := by
        rw [directions, Submodule.span_eq_bot]
        rintro v ⟨x, hx, -⟩
        rw [h] at hx
        exact hx.elim
      rw [this, finrank_bot] at hdim
      omega
    · exact h
  have hconv : Convex ℝ f := by
    rw [hfl]
    intro x hx y hy a b ha hb hab
    refine ⟨convex_chamber hx.1 hy.1 ha hb hab, ?_⟩
    rw [map_add, map_smul, map_smul, hx.2, hy.2, ← add_smul, hab, one_smul]
  obtain ⟨z, hzf, hz⟩ := exists_generic_point f hconv hne
    (Sum.elim essR fun i => Pi.single i 1) (by
      rintro (m | i) x hx
      · exact ((mem_chamber_iff x).1 (hsub x hx)).2 m
      · have := (hsub x hx).1 i
        simpa [dot, Pi.single_apply] using this)
  have hzC := (mem_chamber_iff z).1 (hsub z hzf)
  have hsingle : ∀ (i : Fin 8) (x : Vector8), dot (Pi.single i 1) x = x i := fun i x => by
    simp [dot, Pi.single_apply]
  by_cases hact : ∃ k, dot (essR k) z = 0
  · obtain ⟨k, hk⟩ := hact
    have hkf : ∀ x ∈ f, dot (essR k) x = 0 := hz (Sum.inl k) hk
    have hdir : directions f = (pairMap k).ker := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_)
        (by rw [hdim, finrank_ker_pairMap])
      rintro v ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_ker_pairMap, dot_sub, dot_sub, dot_one, dot_one, hkf x hx,
        hkf y hy, ((mem_chamber_iff x).1 (hsub x hx)).1,
        ((mem_chamber_iff y).1 (hsub y hy)).1]
      simp
    have hzero : ∀ n : Fin 35 ⊕ Fin 8,
        dot (Sum.elim essR (fun i => Pi.single i 1) n) z = 0 →
          dot (Sum.elim essR (fun i => Pi.single i 1) n) (wallPoint k) = 0 := by
      intro n hn
      refine dot_wallPoint_eq_zero k _ z (fun v hv => ?_) hzC.1 hk hn
      rw [← hdir] at hv
      have hle : directions f ≤ (dotL (Sum.elim essR (fun i => Pi.single i 1) n)).ker := by
        refine Submodule.span_le.2 ?_
        rintro v ⟨x, hx, y, hy, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, dotL_apply, dotL_apply,
          hz n hn x hx, hz n hn y hy, sub_zero]
      exact hle hv
    have hother : ∀ m, m ≠ k → 0 < dot (essR m) z := fun m hm =>
      lt_of_le_of_ne (hzC.2 m) fun h =>
        (wallPoint_other k m hm).ne' (hzero (Sum.inl m) h.symm)
    have hzpos : ∀ i, 0 < z i := fun i =>
      lt_of_le_of_ne ((hsub z hzf).1 i) fun h => by
        have := hzero (Sum.inr i) (by rw [Sum.elim_inr, hsingle]; exact h.symm)
        rw [Sum.elim_inr, hsingle] at this
        exact (wallPoint_pos k i).ne' this
    refine ⟨k, Set.Subset.antisymm (fun x hx => ⟨hsub x hx, hkf x hx⟩) fun y hy => ?_⟩
    have hyC := (mem_chamber_iff y).1 hy.1
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ m, m ≠ k → 0 < dot (essR m) (z + t • (z - y)) := by
      rw [eventually_all]
      intro m
      rcases eq_or_ne m k with h | h
      · exact Eventually.of_forall fun _ hm => absurd h hm
      · exact (eventually_pos_line _ _ _ (hother m h)).mono fun _ ht _ => ht
    have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∀ m, m ≠ k → 0 < dot (essR m) (z + t • (z - y))) ∧ 0 < t :=
      (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨t, ht, ht0⟩ := hev'.exists
    have hw : z + t • (z - y) ∈ chamber := by
      refine (mem_chamber_iff _).2 ⟨?_, fun m => ?_⟩
      · rw [← dot_one, dot_add, dot_smul, dot_sub, dot_one, dot_one, hzC.1, hyC.1]
        ring
      · rcases eq_or_ne m k with rfl | h
        · rw [dot_add, dot_smul, dot_sub, hk, hy.2]
          simp
        · exact (ht m h).le
    have hzl := ((hmem z).1 hzf).2
    have h1 := hl _ hw
    rw [map_add, map_smul, map_sub, hzl, smul_eq_mul] at h1
    have h2 := hl y hy.1
    refine (hmem y).2 ⟨hy.1, le_antisymm h2 ?_⟩
    have : t * (c - l y) ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right this ht0
    linarith
  · exfalso
    have hpos : ∀ m, 0 < dot (essR m) z := fun m =>
      lt_of_le_of_ne (hzC.2 m) fun h => hact ⟨m, h.symm⟩
    have hle : (dotL one8).ker ≤ directions f := by
      intro v hv
      rw [LinearMap.mem_ker, dotL_apply] at hv
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ m, 0 < dot (essR m) (z + t • v)) ∧
          ∀ m, 0 < dot (essR m) (z + t • -v) := by
        refine Filter.Eventually.and ?_ ?_ <;>
          exact eventually_all.2 fun m => eventually_pos_line _ _ _ (hpos m)
      have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((∀ m, 0 < dot (essR m) (z + t • v)) ∧
          ∀ m, 0 < dot (essR m) (z + t • -v)) ∧ 0 < t :=
        (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      obtain ⟨t, ⟨hp, hm⟩, ht0⟩ := hev'.exists
      have hin : ∀ u : Vector8, dot one8 u = 0 → (∀ m, 0 < dot (essR m) (z + t • u)) →
          z + t • u ∈ chamber := fun u hu h =>
        (mem_chamber_iff _).2 ⟨by
          rw [← dot_one, dot_add, dot_smul, hu, mul_zero, add_zero, dot_one, hzC.1],
          fun m => (h m).le⟩
      have hp' := hin v hv hp
      have hm' := hin (-v) (by rw [← dotL_apply, map_neg, dotL_apply, hv, neg_zero]) hm
      have h1 := hl _ hp'
      have h2 := hl _ hm'
      have hzl := ((hmem z).1 hzf).2
      rw [map_add, map_smul, hzl, smul_eq_mul] at h1 h2
      rw [map_neg, mul_neg] at h2
      have h0 : t * l v = 0 := by linarith
      have hf' : z + t • v ∈ f := (hmem _).2 ⟨hp', by
        rw [map_add, map_smul, hzl, smul_eq_mul, h0, add_zero]⟩
      have := (directions f).smul_mem t⁻¹ (sub_mem_directions hf' hzf)
      rwa [add_sub_cancel_left, inv_smul_smul₀ ht0.ne'] at this
    have := Submodule.finrank_mono hle
    rw [finrank_ker_one, hdim] at this
    omega

/-- The facets of the chamber are exactly the 35 walls. -/
theorem setOf_isFacet : {f | IsFacet f} = Set.range wall := by
  ext f
  constructor
  · intro hf
    obtain ⟨k, hk⟩ := eq_wall_of_isFacet f hf
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact isFacet_wall k

/-- The chamber has exactly 35 facets. -/
theorem chamber_facet_count : {f | IsFacet f}.ncard = 35 := by
  rw [setOf_isFacet, Set.ncard_range_of_injective wall_injective]
  simp

theorem many_facets : ∃ f : Fin 35 → Set Vector8, Function.Injective f ∧ ∀ i, IsFacet (f i) :=
  ⟨wall, wall_injective, isFacet_wall⟩


/-! ## Flippable pairs of sets -/

/-- `b` immediately follows `a` in the order of subset sums of `w`. -/
def Covers (w : Vector8) (a b : Finset (Fin 8)) : Prop :=
  total w a < total w b ∧ ∀ c, ¬ (total w a < total w c ∧ total w c < total w b)

/-- A disjoint pair all of whose translates are adjacent in the order. -/
def FlippablePair (w : Vector8) (A B : Finset (Fin 8)) : Prop :=
  Disjoint A B ∧ ∀ D, Disjoint D (A ∪ B) → Covers w (A ∪ D) (B ∪ D)

/-- The weights give distinct subset sums and are positive. -/
def Representable (w : Vector8) : Prop :=
  (∀ i, 0 < w i) ∧ Function.Injective (total w)

/-- The exchange of the two sides in every translate of `(A, B)`. -/
def flipSet (A B X : Finset (Fin 8)) : Finset (Fin 8) :=
  if X ∩ (A ∪ B) = A then (X \ A) ∪ B
  else if X ∩ (A ∪ B) = B then (X \ B) ∪ A else X

def maskOf (a : Finset (Fin 8)) : ℕ := ∑ i ∈ a, 2 ^ i.val

lemma atoms_maskOf : ∀ a, atoms (maskOf a) = a := by decide +kernel

lemma maskOf_lt : ∀ a, maskOf a < 256 := by decide +kernel

lemma maskOf_atoms : ∀ m : Fin 256, maskOf (atoms m.val) = m.val := by decide +kernel

lemma atoms_or (a b : ℕ) : atoms (a ||| b) = atoms a ∪ atoms b := by
  ext i
  simp [atoms]

lemma atoms_and (a b : ℕ) : atoms (a &&& b) = atoms a ∩ atoms b := by
  ext i
  simp [atoms, Finset.filter_and]

lemma atoms_zero : atoms 0 = ∅ := by
  ext i
  simp [atoms]

lemma eq_of_atoms_eq {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : atoms a = atoms b) :
    a = b := by
  have e1 := maskOf_atoms ⟨a, ha⟩
  have e2 := maskOf_atoms ⟨b, hb⟩
  simp only at e1 e2
  rw [← e1, ← e2, h]

lemma originalOrder_length : originalOrder.length = 256 := by decide +kernel

lemma ordMask_eq (t : Fin 256) :
    ordMask t = originalOrder[t.val]'(by rw [originalOrder_length]; exact t.isLt) := by
  simp [ordMask, List.getD_eq_getElem?_getD, originalOrder_length]

lemma mem_adjacent (m n : ℕ) : (m, n) ∈ adjacent originalOrder ↔
    ∃ t : Fin 255, ordMask t.castSucc = m ∧ ordMask t.succ = n := by
  have hl : (adjacent originalOrder).length = 255 := by
    simp [adjacent, originalOrder_length]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨⟨i, hl ▸ hi⟩, ?_⟩
    simpa [adjacent, ordMask_eq, Nat.add_comm] using h
  · rintro ⟨t, h1, h2⟩
    refine ⟨t.val, hl.symm ▸ t.isLt, ?_⟩
    simp only [ordMask_eq, Fin.val_castSucc, Fin.val_succ] at h1 h2
    simp [adjacent, h1, h2]

lemma covers_iff (s t : Fin 256) :
    Covers weight (atomsAt s) (atomsAt t) ↔ s.val + 1 = t.val := by
  have lt : ∀ a b : Fin 256, total weight (atomsAt a) < total weight (atomsAt b) ↔ a < b :=
    fun a b => by rw [total_weight_lt]; exact sumNat_strictMono.lt_iff_lt
  unfold Covers
  rw [lt]
  constructor
  · rintro ⟨hst, h⟩
    have hst' : s.val < t.val := hst
    by_contra hne
    have hs : s.val + 1 < 256 := by omega
    refine h (atomsAt ⟨s.val + 1, hs⟩) ⟨(lt _ _).2 ?_, (lt _ _).2 ?_⟩
    · exact Fin.lt_def.2 (Nat.lt_succ_self _)
    · exact Fin.lt_def.2 (show s.val + 1 < t.val by omega)
  · intro h
    refine ⟨Fin.lt_def.2 (by omega), fun c => ?_⟩
    obtain ⟨u, rfl⟩ := exists_position c
    rw [lt, lt, Fin.lt_def, Fin.lt_def]
    omega

lemma covers_atoms_iff {m n : ℕ} (hm : m < 256) (hn : n < 256) :
    Covers weight (atoms m) (atoms n) ↔ (m, n) ∈ adjacent originalOrder := by
  obtain ⟨s, hs⟩ := exists_position (atoms m)
  obtain ⟨t, ht⟩ := exists_position (atoms n)
  have es : ordMask s = m := eq_of_atoms_eq (ordMask_lt s) hm hs
  have et : ordMask t = n := eq_of_atoms_eq (ordMask_lt t) hn ht
  rw [← hs, ← ht, covers_iff, mem_adjacent]
  constructor
  · intro h
    have h255 : s.val < 255 := by omega
    refine ⟨⟨s.val, h255⟩, es, ?_⟩
    rw [← et]
    exact congrArg ordMask (Fin.ext h)
  · rintro ⟨u, h1, h2⟩
    have e1 : u.castSucc = s := atomsAt_bijective.1 (by rw [atomsAt, h1, hs])
    have e2 : u.succ = t := atomsAt_bijective.1 (by rw [atomsAt, h2, ht])
    rw [← e1, ← e2]
    rfl

/-- The common translates used by `translates`. -/
def commons (used : ℕ) : List ℕ :=
  (List.range 8).foldl (fun choices i =>
    if used.testBit i then choices
    else choices ++ choices.map (fun c => c ||| (1 <<< i))) [0]

lemma translates_eq (p : Pair) :
    translates p = (commons (p.1 ||| p.2)).map fun c => (p.1 ||| c, p.2 ||| c) := rfl

lemma commons_eq : ∀ u : Fin 256,
    commons u.val = (List.range 256).filter fun c => u.val &&& c == 0 := by
  decide +kernel

lemma mem_commons (u : Fin 256) (c : ℕ) :
    c ∈ commons u.val ↔ c < 256 ∧ u.val &&& c = 0 := by
  rw [commons_eq, List.mem_filter, List.mem_range, beq_iff_eq]

lemma and_eq_zero_iff_disjoint {a b : ℕ} (ha : a < 256) :
    a &&& b = 0 ↔ Disjoint (atoms a) (atoms b) := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← atoms_and, ← atoms_zero]
  refine ⟨fun h => by rw [h], fun h => eq_of_atoms_eq ?_ (by omega) h⟩
  exact lt_of_le_of_lt Nat.and_le_left ha

lemma or_lt_256 {a b : ℕ} (ha : a < 256) (hb : b < 256) : a ||| b < 256 :=
  Nat.or_lt_two_pow (n := 8) ha hb

lemma flippable_iff {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    Flippable originalOrder (a, b) ↔ FlippablePair weight (atoms a) (atoms b) := by
  have hu := or_lt_256 ha hb
  have hmem : ∀ c, c ∈ commons (a ||| b) ↔ c < 256 ∧ (a ||| b) &&& c = 0 :=
    mem_commons ⟨a ||| b, hu⟩
  constructor
  · rintro ⟨-, h0, h⟩
    refine ⟨(and_eq_zero_iff_disjoint ha).1 h0, fun D hD => ?_⟩
    have hc := maskOf_lt D
    have hcm : maskOf D ∈ commons (a ||| b) := by
      refine (hmem _).2 ⟨hc, (and_eq_zero_iff_disjoint hu).2 ?_⟩
      rw [atoms_or, atoms_maskOf]
      exact hD.symm
    have := h (a ||| maskOf D, b ||| maskOf D) (by
      rw [translates_eq]
      exact List.mem_map.2 ⟨_, hcm, rfl⟩)
    rw [← covers_atoms_iff (or_lt_256 ha hc) (or_lt_256 hb hc), atoms_or, atoms_or,
      atoms_maskOf] at this
    exact this
  · rintro ⟨hd, h⟩
    have h0 := (and_eq_zero_iff_disjoint ha).2 hd
    refine ⟨?_, h0, fun t ht => ?_⟩
    · have := h ∅ (by simp)
      simpa [covers_atoms_iff ha hb] using this
    · rw [translates_eq] at ht
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 ht
      have hc := ((hmem c).1 hcm).1
      rw [← covers_atoms_iff (or_lt_256 ha hc) (or_lt_256 hb hc), atoms_or, atoms_or]
      refine h _ (Disjoint.symm ?_)
      rw [← atoms_or]
      exact (and_eq_zero_iff_disjoint hu).1 ((hmem c).1 hcm).2

lemma pairAt_lt : ∀ k, (pairAt k).1 < 256 ∧ (pairAt k).2 < 256 := by decide +kernel

lemma mem_flippable_iff_pairAt (p : Pair) :
    Flippable originalOrder p ↔ ∃ k, pairAt k = p := by
  have h1 : ∀ q ∈ flippablePairs originalOrder, ∃ k, pairAt k = q := by decide +kernel
  have h2 : ∀ k, pairAt k ∈ flippablePairs originalOrder := by decide +kernel
  rw [← mem_flippablePairs]
  exact ⟨h1 p, fun ⟨k, hk⟩ => hk ▸ h2 k⟩

lemma flippablePair_iff (A B : Finset (Fin 8)) :
    FlippablePair weight A B ↔ ∃ k, lowSet k = A ∧ highSet k = B := by
  have h := flippable_iff (maskOf_lt A) (maskOf_lt B)
  rw [atoms_maskOf, atoms_maskOf, mem_flippable_iff_pairAt] at h
  rw [← h]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [lowSet, hk, atoms_maskOf], by rw [highSet, hk, atoms_maskOf]⟩
  · rintro ⟨k, rfl, rfl⟩
    have e1 := maskOf_atoms ⟨_, (pairAt_lt k).1⟩
    have e2 := maskOf_atoms ⟨_, (pairAt_lt k).2⟩
    exact ⟨k, Prod.ext e1.symm e2.symm⟩

lemma sets_injective : Function.Injective fun k => (lowSet k, highSet k) := by
  unfold Function.Injective
  decide +kernel

/-- The order of the weights has exactly 35 flippable pairs. -/
theorem flippable_count :
    {p : Finset (Fin 8) × Finset (Fin 8) | FlippablePair weight p.1 p.2}.ncard = 35 := by
  have : {p : Finset (Fin 8) × Finset (Fin 8) | FlippablePair weight p.1 p.2} =
      Set.range fun k => (lowSet k, highSet k) := by
    ext ⟨A, B⟩
    simp [flippablePair_iff]
  rw [this, Set.ncard_range_of_injective sets_injective]
  simp

lemma representable_weight : Representable weight := by
  refine ⟨fun i => ?_, fun a b h => ?_⟩
  · have : ∀ i : Fin 8, 0 < weightNat i := by decide
    exact Nat.cast_pos.2 (this i)
  · obtain ⟨s, rfl⟩ := exists_position a
    obtain ⟨t, rfl⟩ := exists_position b
    rw [total_weight, total_weight, Nat.cast_inj] at h
    rw [sumNat_strictMono.injective h]

/-! ## The flipped orders are representable -/

lemma atoms_xor (a b : ℕ) : atoms (a ^^^ b) = symmDiff (atoms a) (atoms b) := by
  ext i
  simp only [atoms, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> simp

lemma atoms_flipMask (k : Fin 35) {m : ℕ} (hm : m < 256) :
    atoms (flipMask (pairAt k) m) = flipSet (lowSet k) (highSet k) (atoms m) := by
  have hu : (pairAt k).1 ||| (pairAt k).2 < 256 := or_lt_256 (pairAt_lt k).1 (pairAt_lt k).2
  have hand : m &&& ((pairAt k).1 ||| (pairAt k).2) < 256 :=
    lt_of_le_of_lt Nat.and_le_left hm
  have test : ∀ c < 256, (m &&& ((pairAt k).1 ||| (pairAt k).2) = c ↔
      atoms m ∩ (lowSet k ∪ highSet k) = atoms c) := fun c hc => by
    rw [lowSet, highSet, ← atoms_or, ← atoms_and]
    exact ⟨fun h => by rw [h], eq_of_atoms_eq hand hc⟩
  have side : ∀ S T : Finset (Fin 8), atoms m ∩ T = S → symmDiff (atoms m) S = atoms m \ S := by
    intro S T h
    have : S ⊆ atoms m := h ▸ Finset.inter_subset_left
    rw [symmDiff_of_ge this]
  unfold flipMask flipSet
  have e1 : atoms (pairAt k).1 = lowSet k := rfl
  have e2 : atoms (pairAt k).2 = highSet k := rfl
  simp only [beq_iff_eq, test _ (pairAt_lt k).1, test _ (pairAt_lt k).2, e1, e2]
  split_ifs with h1 h2
  · rw [atoms_or, atoms_xor, e1, e2, side _ _ h1]
  · rw [atoms_or, atoms_xor, e1, e2, side _ _ h2]
  · rfl

lemma disjoint_low_high : ∀ k, Disjoint (lowSet k) (highSet k) := by decide +kernel

lemma flipSet_flipSet {A B : Finset (Fin 8)} (h : Disjoint A B) :
    Function.Involutive (flipSet A B) := by
  have swap : ∀ A B X : Finset (Fin 8), Disjoint A B → X ∩ (A ∪ B) = A →
      ((X \ A) ∪ B) ∩ (A ∪ B) = B ∧ (((X \ A) ∪ B) \ B) ∪ A = X := by
    intro A B X hd hX
    have key : ∀ i, (i ∈ X ∧ (i ∈ A ∨ i ∈ B)) ↔ i ∈ A := fun i => by
      rw [← Finset.mem_union, ← Finset.mem_inter, hX]
    have dis : ∀ i, i ∈ A → i ∉ B := fun _ hi => Finset.disjoint_left.1 hd hi
    constructor <;> ext i <;> have := key i <;> have := dis i <;>
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] <;> tauto
  intro X
  by_cases h1 : X ∩ (A ∪ B) = A
  · obtain ⟨e1, e2⟩ := swap A B X h h1
    have e : flipSet A B X = (X \ A) ∪ B := ite_eq_left h1
    rw [e, flipSet]
    split_ifs with h3
    · have hAB : A = B := h3.symm.trans e1
      subst hAB
      have : A = ∅ := by simpa using h
      subst this
      simp
    · exact e2
  · by_cases h2 : X ∩ (A ∪ B) = B
    · obtain ⟨e1, e2⟩ := swap B A X h.symm (by rwa [Finset.union_comm])
      have e : flipSet A B X = (X \ B) ∪ A := by rw [flipSet, ite_eq_right h1, ite_eq_left h2]
      rw [Finset.union_comm B A] at e1
      rw [e, flipSet, ite_eq_left e1]
      exact e2
    · have e : flipSet A B X = X := by rw [flipSet, ite_eq_right h1, ite_eq_right h2]
      rw [e, e]

def witAt (k : Fin 35) : List ℕ := (witnesses.getD k.val ((0, 0), [])).2

def witNat (k : Fin 35) (i : Fin 8) : ℕ := (witAt k).getD i.val 0

lemma witNat_pos : ∀ k i, 0 < witNat k i := by decide +kernel

lemma subsetSum_eight (w : List ℕ) (hw : w.length = 8) (m : ℕ) :
    subsetSum w m = ∑ i ∈ atoms m, w.getD i.val 0 := by
  match w, hw with
  | [a, b, c, d, e, f, g, h], _ =>
    simp [subsetSum, atoms, Finset.sum_filter, Fin.sum_univ_eight, Nat.testBit_succ,
      Nat.testBit_zero, Nat.div_div_eq_div_mul, add_assoc]

lemma witness_row (k : Fin 35) : (pairAt k, witAt k) ∈ witnesses := by
  have hk : k.val < witnesses.length := by
    rw [all_pairs_have_witnesses.2.2]
    exact k.isLt
  have : (pairAt k, witAt k) = witnesses[k.val] := by
    simp [pairAt, witAt, hk]
  exact this ▸ List.getElem_mem hk

lemma witNat_step (k : Fin 35) (t : Fin 255) :
    ∑ i ∈ flipSet (lowSet k) (highSet k) (atomsAt t.castSucc), witNat k i <
      ∑ i ∈ flipSet (lowSet k) (highSet k) (atomsAt t.succ), witNat k i := by
  have h := List.all_eq_true.1 every_flip_represented _ (witness_row k)
  simp only [representedBy, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hlen, -⟩, -⟩, -⟩, hadj⟩ := h
  have hstep : ∀ s : Fin 256, ∑ i ∈ flipSet (lowSet k) (highSet k) (atomsAt s), witNat k i =
      subsetSum (witAt k) (flipMask (pairAt k) (ordMask s)) := fun s => by
    rw [subsetSum_eight _ hlen, atoms_flipMask k (ordMask_lt s)]
    rfl
  rw [hstep, hstep]
  set L := (flippedOrder originalOrder (pairAt k)).map (subsetSum (witAt k)) with hL
  have hLl : L.length = 256 := by simp [hL, flippedOrder, originalOrder_length]
  have hget : ∀ s : Fin 256, L[s.val]'(hLl.symm ▸ s.isLt) =
      subsetSum (witAt k) (flipMask (pairAt k) (ordMask s)) := fun s => by
    simp [hL, flippedOrder, ordMask_eq]
  have hmem : (L[t.val]'(by omega), L[t.val + 1]'(by omega)) ∈ adjacent L := by
    have hl : (adjacent L).length = 255 := by simp [adjacent, hLl]
    refine List.mem_iff_getElem.2 ⟨t.val, hl.symm ▸ t.isLt, ?_⟩
    simp [adjacent]
  have := List.all_eq_true.1 hadj _ hmem
  rw [← hget, ← hget]
  exact of_decide_eq_true this

/-- Each of the flips gives a representable order: some positive weights with distinct sums
compare `X` and `Y` as the original weights compare their exchanged sets. -/
theorem flip_representable {A B : Finset (Fin 8)} (h : FlippablePair weight A B) :
    ∃ u, Representable u ∧ ∀ X Y,
      total u X < total u Y ↔ total weight (flipSet A B X) < total weight (flipSet A B Y) := by
  obtain ⟨k, rfl, rfl⟩ := (flippablePair_iff A B).1 h
  set σ := flipSet (lowSet k) (highSet k) with hσ
  set u : Vector8 := fun i => (witNat k i : ℝ) with hu
  have inv : Function.Involutive σ := flipSet_flipSet (disjoint_low_high k)
  have tot : ∀ a, total u a = ((∑ i ∈ a, witNat k i : ℕ) : ℝ) := fun a => by
    simp [total, hu]
  have mono : StrictMono fun t => total u (σ (atomsAt t)) := by
    refine Fin.strictMono_iff_lt_succ.2 fun t => ?_
    rw [tot, tot, Nat.cast_lt]
    exact witNat_step k t
  have pos : ∀ X, ∃ t, X = σ (atomsAt t) := fun X => by
    obtain ⟨t, ht⟩ := exists_position (σ X)
    exact ⟨t, by rw [ht, inv X]⟩
  have key : ∀ X Y, total u X < total u Y ↔ total weight (σ X) < total weight (σ Y) := by
    intro X Y
    obtain ⟨s, rfl⟩ := pos X
    obtain ⟨t, rfl⟩ := pos Y
    rw [inv, inv, total_weight_lt]
    exact mono.lt_iff_lt.trans sumNat_strictMono.lt_iff_lt.symm
  refine ⟨u, ⟨fun i => Nat.cast_pos.2 (witNat_pos k i), fun X Y hXY => ?_⟩, key⟩
  obtain ⟨s, rfl⟩ := pos X
  obtain ⟨t, rfl⟩ := pos Y
  rw [mono.injective hXY]

/-- The eight-atom weights have more than `fib 9 = 34` flippable pairs and facets. -/
theorem searles_prediction_false :
    Representable weight ∧
      Nat.fib (8 + 1) <
        {p : Finset (Fin 8) × Finset (Fin 8) | FlippablePair weight p.1 p.2}.ncard ∧
      Nat.fib (8 + 1) < {f | IsFacet f}.ncard := by
  rw [flippable_count, chamber_facet_count]
  exact ⟨representable_weight, by decide, by decide⟩

/-- The chamber has dimension seven, so its six-dimensional exposed faces are facets. -/
theorem finrank_chamber : Module.finrank ℝ (directions chamber) = 7 := by
  apply le_antisymm
  · have : directions chamber ≤ (dotL one8).ker := by
      refine Submodule.span_le.2 ?_
      rintro v ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, dotL_apply, dot_sub, dot_one, dot_one,
        hx.2.1, hy.2.1, sub_self]
    exact (Submodule.finrank_mono this).trans_eq finrank_ker_one
  · have h6 : directions (wall 0) < directions chamber := by
      refine lt_of_le_of_ne (Submodule.span_mono ?_) fun h => ?_
      · rintro v ⟨x, hx, y, hy, rfl⟩
        exact ⟨x, hx.1, y, hy.1, rfl⟩
      · have h1 := sub_mem_directions (wallPoint_mem 1).1 (wallPoint_mem 0).1
        rw [← h, directions_wall, mem_ker_pairMap, dot_sub, dot_sub, wallPoint_self 0,
          sub_zero] at h1
        exact (wallPoint_other 1 0 (by decide)).ne' h1.2
    have := Submodule.finrank_lt_finrank_of_lt h6
    rw [directions_wall, finrank_ker_pairMap] at this
    omega

end Searles
