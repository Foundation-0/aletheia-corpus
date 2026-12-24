import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Pi

/-!
# Erdős problem 616: an improved upper bound for local transversals

Let `r ≥ 3` and let `F` be an `r`-uniform family, finite or infinite, on an arbitrary vertex type.
Suppose every nonempty subfamily of `F` spanning at most `3r - 3` vertices has a common vertex.
We prove that `τ(F) > t ≥ 1` implies `r + 2 > (5 + 10⁻⁸) t`, and hence
`τ(F) ≤ ⌈(r + 2) / (5 + 10⁻⁸)⌉`. The coefficient `1/5` is due to Erdős, Hajnal and Tuza.

The main results are `lt_of_lt_transversalNumber` and `transversalNumber_le`.

After passing to a finite subfamily, sizes are divided by `t` (`m`). `Setup` records the data after
the minimum-pair normalization. Finite distributions on edges (`Dist`) replace random choices.
`Setup.compare` compares two rows, `Setup.start` constructs the starting triangle,
`Setup.complete` completes a split, `Sys.split` is the split lemma, and `Setup.false` is the
four-edge contradiction.
-/

namespace Erdos616LocalTransversals

open Finset

section Measure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real indicator of a finite set. -/
def ind (A : Finset V) (x : V) : ℝ := if x ∈ A then 1 else 0

/-- Sum over the vertices divided by `t`, as a linear map. -/
noncomputable def integ (t : ℕ) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ x, f x) / t
  map_add' f g := by simp [Finset.sum_add_distrib, add_div]
  map_smul' c f := by simp [← Finset.mul_sum, mul_div_assoc]

/-- Cardinality divided by `t`. -/
noncomputable def m (t : ℕ) (A : Finset V) : ℝ := integ t (ind A)

theorem m_eq (t : ℕ) (A : Finset V) : m t A = (A.card : ℝ) / t := by
  simp [m, integ, ind]

omit [DecidableEq V] in
theorem integ_mono {t : ℕ} {f g : V → ℝ} (h : ∀ x, f x ≤ g x) : integ t f ≤ integ t g := by
  simp only [integ, LinearMap.coe_mk, AddHom.coe_mk]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg t)

omit [DecidableEq V] in
theorem integ_eq {t : ℕ} {f g : V → ℝ} (h : ∀ x, f x = g x) : integ t f = integ t g := by
  rw [funext h]

end Measure

/-- Reduce a linear inequality between measures to a pointwise one. -/
local macro "to_point" : tactic =>
  `(tactic| (simp only [m, ← map_add, ← map_sub, ← map_neg, ← smul_eq_mul, ← map_smul]
             first
              | refine integ_mono ?_
              | refine integ_eq ?_))

/-- Expand membership and split on the listed sets, discarding impossible cases. -/
local syntax "msplit" ident (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| msplit $_x:ident) =>
    `(tactic| first | done | (intros; norm_num; done) | (intros; linarith) | (exfalso; tauto))
  | `(tactic| msplit $x:ident $a:ident $as:ident*) =>
    `(tactic| (by_cases hx : $x ∈ $a <;>
        (try simp only [hx, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false,
          false_and, or_true, true_or, or_false, false_or, and_self, or_self, ite_true, ite_false,
          true_implies, false_implies, implies_true, imp_false, iff_true, iff_false, true_iff,
          false_iff, IsEmpty.forall_iff]) <;>
        msplit $x $as*))

/-- Expand all indicators in the goal. -/
local macro "mexpand" : tactic =>
  `(tactic| (try simp only [ind, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    Pi.mul_apply, smul_eq_mul, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
    Finset.notMem_empty, Finset.mem_compl, not_and, not_or, not_not]))

/-- Run a tactic without recording editor information, to save memory in large case splits. -/
local elab "quiet" "(" t:tacticSeq ")" : tactic =>
  Lean.Elab.withEnableInfoTree false (Lean.Elab.Tactic.evalTactic t)

/-- Specialize a pointwise fact and move it into the goal. -/
local macro "push_at" h:term:max x:ident : tactic =>
  `(tactic| (have h1 := $h; replace h1 := @h1 $x; revert h1))

/-- Prove a linear inequality between measures by splitting on the membership in the listed
sets, using pointwise hypotheses. -/
local syntax "meas" "[" term,* "]" (ppSpace colGt ident)* : tactic
local macro_rules
  | `(tactic| meas [] $as:ident*) => `(tactic| (to_point; intro x; quiet (mexpand; msplit x $as*)))
  | `(tactic| meas [$hs,*] $as:ident*) => do
    let hs := hs.getElems
    `(tactic| (to_point; intro x; $[push_at ($hs) x];*; quiet (mexpand; msplit x $as*)))

section Distributions

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem m_mono {t : ℕ} {A B : Finset V} (h : A ⊆ B) : m t A ≤ m t B := by
  meas [h] A B

theorem m_union_le (t : ℕ) (A B : Finset V) : m t (A ∪ B) ≤ m t A + m t B := by
  meas [] A B

theorem m_empty (t : ℕ) : m t (∅ : Finset V) = 0 := by simp [m_eq]

theorem m_nonneg (t : ℕ) (A : Finset V) : 0 ≤ m t A := by
  rw [m_eq]; positivity

theorem card_eq_m (A : Finset V) : (A.card : ℝ) = m 1 A := by simp [m_eq]

/-- Multiples of `1/t`. -/
def Grid (t : ℕ) (c : ℝ) : Prop := ∃ k : ℕ, c = (k : ℝ) / t

theorem grid_one {t : ℕ} (ht : 0 < t) : Grid t 1 := by
  refine ⟨t, ?_⟩
  have : (t : ℝ) ≠ 0 := by positivity
  field_simp

theorem grid_m (t : ℕ) (A : Finset V) : Grid t (m t A) := ⟨A.card, m_eq t A⟩

theorem Grid.min {t : ℕ} {c d : ℝ} (hc : Grid t c) (hd : Grid t d) : Grid t (min c d) := by
  rcases min_choice c d with h | h <;> rw [h] <;> assumption

/-- Choose an intermediate set of prescribed measure. -/
theorem sel {t : ℕ} (ht : 0 < t) {A B : Finset V} {c : ℝ} (hAB : A ⊆ B) (hc : Grid t c)
    (h1 : m t A ≤ c) (h2 : c ≤ m t B) : ∃ N, A ⊆ N ∧ N ⊆ B ∧ m t N = c := by
  obtain ⟨k, rfl⟩ := hc
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [m_eq, div_le_div_iff_of_pos_right ht'] at h1 h2
  obtain ⟨N, h3, h4, h5⟩ := Finset.exists_subsuperset_card_eq hAB
    (by exact_mod_cast h1) (by exact_mod_cast h2 : k ≤ B.card)
  exact ⟨N, h3, h4, by rw [m_eq, h5]⟩

theorem sel' {t : ℕ} (ht : 0 < t) {B : Finset V} {c : ℝ} (hc : Grid t c)
    (h2 : c ≤ m t B) : ∃ N, N ⊆ B ∧ m t N = c := by
  obtain ⟨N, _, h⟩ := sel ht (Finset.empty_subset B) hc
    (by rw [m_empty]; obtain ⟨k, rfl⟩ := hc; positivity) h2
  exact ⟨N, h⟩

/-! ### Finite distributions on edges -/

/-- A probability distribution on finite sets, supported in `G`. -/
structure Dist (G : Set (Finset V)) where
  /-- The weights. -/
  w : Finset V → ℝ
  nonneg : ∀ e, 0 ≤ w e
  sum_one : ∑ e, w e = 1
  supp : ∀ e, w e ≠ 0 → e ∈ G

variable {G : Set (Finset V)}

/-- Expected value. -/
noncomputable def Ex (D : Dist G) : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun φ := ∑ e, D.w e * φ e
  map_add' f g := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Point inclusion probabilities. -/
noncomputable def pr (D : Dist G) (x : V) : ℝ := Ex D fun e => ind e x

omit [DecidableEq V] in
theorem Ex_mono (D : Dist G) {φ ψ : Finset V → ℝ} (h : ∀ e ∈ G, φ e ≤ ψ e) :
    Ex D φ ≤ Ex D ψ := by
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases h0 : D.w e = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h e (D.supp e h0)) (D.nonneg e)

omit [DecidableEq V] in
theorem Ex_const (D : Dist G) (c : ℝ) : (Ex D fun _ => c) = c := by
  simp [Ex, ← Finset.sum_mul, D.sum_one]

omit [DecidableEq V] in
theorem Ex_add (D : Dist G) (φ ψ : Finset V → ℝ) :
    (Ex D fun e => φ e + ψ e) = Ex D φ + Ex D ψ := map_add (Ex D) φ ψ

omit [DecidableEq V] in
theorem Ex_sub (D : Dist G) (φ ψ : Finset V → ℝ) :
    (Ex D fun e => φ e - ψ e) = Ex D φ - Ex D ψ := map_sub (Ex D) φ ψ

omit [DecidableEq V] in
theorem Ex_mul (D : Dist G) (c : ℝ) (φ : Finset V → ℝ) :
    (Ex D fun e => c * φ e) = c * Ex D φ := map_smul (Ex D) c φ

omit [DecidableEq V] in
theorem Ex_le (D : Dist G) {φ : Finset V → ℝ} {c : ℝ} (h : ∀ e ∈ G, φ e ≤ c) : Ex D φ ≤ c :=
  (Ex_mono D h).trans_eq (Ex_const D c)

omit [DecidableEq V] in
theorem le_Ex (D : Dist G) {φ : Finset V → ℝ} {c : ℝ} (h : ∀ e ∈ G, c ≤ φ e) : c ≤ Ex D φ :=
  (Ex_const D c).symm.trans_le (Ex_mono D h)

omit [DecidableEq V] in
theorem exists_le (D : Dist G) {φ : Finset V → ℝ} {c : ℝ} (h : Ex D φ ≤ c) :
    ∃ e ∈ G, φ e ≤ c := by
  by_contra hc
  push Not at hc
  have h1 : ∑ e, D.w e * c < ∑ e, D.w e * φ e := by
    refine Finset.sum_lt_sum (fun e _ => ?_) ?_
    · by_cases h0 : D.w e = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (hc e (D.supp e h0)).le (D.nonneg e)
    · obtain ⟨e, -, he⟩ : ∃ e ∈ Finset.univ, D.w e ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by rw [D.sum_one]; exact one_ne_zero)
      exact ⟨e, Finset.mem_univ _, mul_lt_mul_of_pos_left (hc e (D.supp e he))
        (lt_of_le_of_ne (D.nonneg e) (Ne.symm he))⟩
  rw [← Finset.sum_mul, D.sum_one, one_mul] at h1
  exact absurd h (not_le.2 h1)

omit [Fintype V] in
theorem ind_nonneg (A : Finset V) (x : V) : 0 ≤ ind A x := by unfold ind; split_ifs <;> norm_num

omit [Fintype V] in
theorem ind_le_one (A : Finset V) (x : V) : ind A x ≤ 1 := by unfold ind; split_ifs <;> norm_num

theorem pr_nonneg (D : Dist G) (x : V) : 0 ≤ pr D x := le_Ex D fun e _ => ind_nonneg e x

theorem pr_le_one (D : Dist G) (x : V) : pr D x ≤ 1 := Ex_le D fun e _ => ind_le_one e x

theorem pr_eq_zero (D : Dist G) (x : V) (h : ∀ e ∈ G, x ∉ e) : pr D x = 0 :=
  le_antisymm (Ex_le D fun e he => by simp [ind, h e he]) (pr_nonneg D x)

/-- Expected measure of the part in a fixed set. -/
theorem Ex_m (t : ℕ) (D : Dist G) (A : Finset V) :
    (Ex D fun e => m t (e ∩ A)) = integ t fun x => pr D x * ind A x := by
  have h : ∀ e x, ind (e ∩ A) x = ind e x * ind A x := by
    intro e x; simp only [ind, Finset.mem_inter, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  simp only [m, integ, Ex, pr, LinearMap.coe_mk, AddHom.coe_mk, h, Finset.sum_mul,
    Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Expected overlap of independent draws in a fixed set. -/
theorem Ex_Ex_m {G' : Set (Finset V)} (t : ℕ) (D : Dist G) (D' : Dist G') (A : Finset V) :
    (Ex D fun e => Ex D' fun e' => m t (e ∩ e' ∩ A)) =
      integ t fun x => pr D x * pr D' x * ind A x := by
  have h1 : ∀ e, (Ex D' fun e' => m t (e ∩ e' ∩ A)) =
      integ t fun x => pr D' x * ind (e ∩ A) x := by
    intro e
    rw [← Ex_m]
    congr 1; funext e'; congr 1
    ext x; simp only [Finset.mem_inter]; tauto
  simp only [h1]
  have h : ∀ e x, ind (e ∩ A) x = ind e x * ind A x := by
    intro e x; simp only [ind, Finset.mem_inter, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  simp only [integ, Ex, pr, LinearMap.coe_mk, AddHom.coe_mk, h, Finset.sum_mul,
    Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun e' _ => by ring

/-- Enlarge the prescribed support. -/
def Dist.weaken {G G' : Set (Finset V)} (D : Dist G) (h : ∀ e ∈ G, e ∈ G') : Dist G' where
  w := D.w
  nonneg := D.nonneg
  sum_one := D.sum_one
  supp := fun e he => h e (D.supp e he)

omit [DecidableEq V] in
/-- Condition on an event of probability at least `0.98`. -/
theorem exists_cond (D : Dist G) (P : Finset V → Prop) [DecidablePred P]
    (h : (Ex D fun e => if P e then (0 : ℝ) else 1) ≤ 1 / 50) :
    ∃ D' : Dist {e | e ∈ G ∧ P e}, ∀ φ : Finset V → ℝ, (∀ e, 0 ≤ φ e) →
      Ex D' φ ≤ Ex D φ / 0.98 := by
  set M := ∑ e, if P e then D.w e else 0 with hM
  have hM' : 0.98 ≤ M := by
    have h1 : M + (Ex D fun e => if P e then (0 : ℝ) else 1) = ∑ e, D.w e := by
      rw [hM]
      simp only [Ex, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [D.sum_one] at h1
    linarith
  have hM0 : 0 < M := by linarith
  refine ⟨⟨fun e => (if P e then D.w e else 0) / M, fun e => ?_, ?_, fun e he => ?_⟩, ?_⟩
  · refine div_nonneg ?_ hM0.le
    split_ifs
    · exact D.nonneg e
    · exact le_rfl
  · rw [← Finset.sum_div, ← hM, div_self hM0.ne']
  · by_cases hP : P e
    · refine ⟨D.supp e fun h0 => he ?_, hP⟩
      simp [h0]
    · simp [hP] at he
  · intro φ hφ
    have h0 : 0 ≤ Ex D φ := by
      refine Finset.sum_nonneg fun e _ => mul_nonneg (D.nonneg e) (hφ e)
    have h2 : (∑ e, (if P e then D.w e else 0) / M * φ e) ≤ Ex D φ / M := by
      simp only [Ex, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_div]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hM0.le
      refine mul_le_mul_of_nonneg_right ?_ (hφ e)
      split_ifs
      · exact le_rfl
      · exact D.nonneg e
    exact h2.trans (div_le_div_of_nonneg_left h0 (by norm_num) hM')

/-- The uniform distribution on a nonempty finite list. -/
theorem exists_uniform {n : ℕ} (hn : 0 < n) (f : Fin n → Finset V) (hf : ∀ i, f i ∈ G) :
    ∃ D : Dist G, ∀ φ : Finset V → ℝ, Ex D φ = (∑ i, φ (f i)) / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have key : ∀ φ : Finset V → ℝ,
      (∑ e, ((∑ i, if f i = e then (1 : ℝ) else 0) / n) * φ e) = (∑ i, φ (f i)) / n := by
    intro φ
    simp only [Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (f i)]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  refine ⟨⟨fun e => (∑ i, if f i = e then (1 : ℝ) else 0) / n, fun e => ?_, ?_, fun e he => ?_⟩,
    key⟩
  · positivity
  · have := key fun _ => 1
    simp only [mul_one] at this
    rw [this]; simp [hn']
  · by_contra hc
    refine he ?_
    have : ∀ i, f i ≠ e := fun i hi => hc (hi ▸ hf i)
    simp [this]

end Distributions
section Normalization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The normalized local data: `F` is the edge set, all sizes are divided by `t`, `ρ` is the
normalized edge size, `z = (r+2)/t - 5`, and `1 + s` is the least size of a pair intersection. -/
structure Setup (t : ℕ) (F : Set (Finset V)) (z s ρ : ℝ) : Prop where
  tpos : 0 < t
  unif : ∀ A ∈ F, m t A = ρ
  rho_le : ρ ≤ 5 + z
  rho_ge : 5 + z - 2 * s ≤ ρ
  inv_t : 1 / (t : ℝ) ≤ s
  hsz : 3 * s ≤ z
  hz : z ≤ 1 / 10 ^ 8
  pair : ∀ A ∈ F, ∀ B ∈ F, 1 + s ≤ m t (A ∩ B)
  minp : ∃ A ∈ F, ∃ B ∈ F, m t (A ∩ B) = 1 + s
  four : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, (∀ x, x ∈ A → x ∈ B → x ∈ C → x ∉ D) →
    m t (A ∩ B) + m t (C ∩ (A ∪ B)) + m t (D ∩ (A ∪ B ∪ C)) ≤ 5 + z
  avoid : ∀ T : Finset V, m t T ≤ 1 → ∃ e ∈ F, ∀ x, x ∈ e → x ∉ T

/-- Adding edges which each miss a `t`-subset of a minimum pair intersection. -/
theorem grow {t r μ : ℕ} {F : Set (Finset V)}
    (unif : ∀ e ∈ F, e.card = r)
    (avoid : ∀ T : Finset V, T.card ≤ t → ∃ e ∈ F, ∀ x, x ∈ e → x ∉ T)
    {A B : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hmin : ∀ C ∈ F, ∀ D ∈ F, μ ≤ (C ∩ D).card) (hAB : (A ∩ B).card = μ) (hμ : t < μ) (k : ℕ) :
    ∀ S ⊆ A ∩ B, S.card ≤ k * t → ∃ G : Finset (Finset V), (∀ e ∈ G, e ∈ F) ∧
      (∀ x ∈ S, ∃ e ∈ G, x ∉ e) ∧
      ((A ∪ B) ∪ G.biUnion id).card + k * (μ + t) ≤ (A ∪ B).card + k * r := by
  induction k with
  | zero =>
    intro S _ hS
    have : S = ∅ := Finset.card_eq_zero.1 (by omega)
    exact ⟨∅, by simp, by simp [this], by simp⟩
  | succ k ih =>
    intro S hS hSc
    obtain ⟨S', hS'1, hS'2⟩ := Finset.exists_subset_card_eq (min_le_left S.card t)
    obtain ⟨T, hT1, hT2, hT3⟩ := Finset.exists_subsuperset_card_eq (hS'1.trans hS)
      (hS'2.trans_le (min_le_right _ _)) (hμ.le.trans_eq hAB.symm)
    obtain ⟨C, hC, hCT⟩ := avoid T hT3.le
    have hrest : (S \ S').card ≤ k * t := by
      rw [Finset.card_sdiff_of_subset hS'1, hS'2]
      rw [Nat.succ_mul] at hSc
      rcases min_cases S.card t with h | h <;> omega
    obtain ⟨G, hG1, hG2, hG3⟩ := ih (S \ S') (Finset.sdiff_subset.trans hS) hrest
    refine ⟨insert C G, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact hC
      · exact hG1 e he
    · intro x hx
      by_cases hx' : x ∈ S'
      · exact ⟨C, Finset.mem_insert_self _ _, fun h => hCT x h (hT1 hx')⟩
      · obtain ⟨e, he, h⟩ := hG2 x (Finset.mem_sdiff.2 ⟨hx, hx'⟩)
        exact ⟨e, Finset.mem_insert_of_mem he, h⟩
    · have h1 := hmin C hC A hA
      have h2 := hmin C hC B hB
      have h3 := unif C hC
      rw [Finset.biUnion_insert]
      set W := G.biUnion id
      have key : m 1 (A ∪ B ∪ (id C ∪ W)) + m 1 (C ∩ A) + m 1 (C ∩ B) + m 1 T ≤
          m 1 (A ∪ B ∪ W) + m 1 C + m 1 (A ∩ B) := by
        change m 1 (A ∪ B ∪ (C ∪ W)) + m 1 (C ∩ A) + m 1 (C ∩ B) + m 1 T ≤ _
        meas [hT2, hCT] A B C W T
      simp only [← card_eq_m] at key
      have key' : (A ∪ B ∪ (id C ∪ W)).card + (C ∩ A).card + (C ∩ B).card + T.card ≤
          (A ∪ B ∪ W).card + C.card + (A ∩ B).card := by exact_mod_cast key
      rw [Nat.succ_mul, Nat.succ_mul]
      omega

/-- The minimum-pair argument, giving the normalized data. -/
theorem normalize {t r : ℕ} {F : Set (Finset V)} (ht : 0 < t) (hr : 3 ≤ r)
    (unif : ∀ e ∈ F, e.card = r)
    (loc : ∀ G : Finset (Finset V), G.Nonempty → (∀ e ∈ G, e ∈ F) →
      (G.biUnion id).card ≤ 3 * r - 3 → ∃ v, ∀ e ∈ G, v ∈ e)
    (avoid : ∀ T : Finset V, T.card ≤ t → ∃ e ∈ F, ∀ x, x ∈ e → x ∉ T)
    (hz : (r : ℝ) + 2 ≤ (5 + 1 / 10 ^ 8) * t) :
    ∃ z s ρ, Setup t F z s ρ := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h11 : 2 * r ≤ 11 * t + 1 := by
    have : (2 * r : ℝ) ≤ 11 * t + 1 := by nlinarith
    exact_mod_cast this
  have loc' : ∀ G : Finset (Finset V), G.Nonempty → (∀ e ∈ G, e ∈ F) →
      (∀ v, ∃ e ∈ G, v ∉ e) → 3 * r - 2 ≤ (G.biUnion id).card := by
    intro G h1 h2 h3
    by_contra hc
    obtain ⟨v, hv⟩ := loc G h1 h2 (by omega)
    obtain ⟨e, he, h⟩ := h3 v
    exact h (hv e he)
  have pairne : ∀ A ∈ F, ∀ B ∈ F, ∃ x, x ∈ A ∧ x ∈ B := by
    intro A hA B hB
    by_contra hc
    push Not at hc
    have := loc' {A, B} (by simp) (by simp [hA, hB]) (by
      intro v
      by_cases h : v ∈ A
      · exact ⟨B, by simp, hc v h⟩
      · exact ⟨A, by simp, h⟩)
    have h2 : (({A, B} : Finset (Finset V)).biUnion id).card ≤ A.card + B.card := by
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id]
      exact Finset.card_union_le _ _
    rw [unif A hA, unif B hB] at h2
    omega
  have three : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∃ x, x ∈ C ∧ x ∈ A ∩ B := by
    intro A hA B hB C hC
    by_contra hc
    push Not at hc
    have h1 := loc' {A, B, C} (by simp) (by simp [hA, hB, hC]) (by
      intro v
      by_cases h : v ∈ C
      · have := hc v h
        rw [Finset.mem_inter, not_and_or] at this
        rcases this with h | h
        · exact ⟨A, by simp, h⟩
        · exact ⟨B, by simp, h⟩
      · exact ⟨C, by simp, h⟩)
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id] at h1
    have key : m 1 (A ∪ (B ∪ C)) + m 1 (A ∩ B) + m 1 (A ∩ C) + m 1 (B ∩ C) ≤
        m 1 A + m 1 B + m 1 C := by
      meas [hc] A B C
    simp only [← card_eq_m] at key
    have key' : (A ∪ (B ∪ C)).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card ≤
        A.card + B.card + C.card := by exact_mod_cast key
    rw [unif A hA, unif B hB, unif C hC] at key'
    have p1 : 0 < (A ∩ B).card := by
      obtain ⟨x, h1, h2⟩ := pairne A hA B hB
      exact Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨h1, h2⟩⟩
    have p2 : 0 < (A ∩ C).card := by
      obtain ⟨x, h1, h2⟩ := pairne A hA C hC
      exact Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨h1, h2⟩⟩
    have p3 : 0 < (B ∩ C).card := by
      obtain ⟨x, h1, h2⟩ := pairne B hB C hC
      exact Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨h1, h2⟩⟩
    omega
  have big : ∀ A ∈ F, ∀ B ∈ F, t < (A ∩ B).card := by
    intro A hA B hB
    by_contra hc
    obtain ⟨C, hC, h⟩ := avoid (A ∩ B) (by omega)
    obtain ⟨x, h1, h2⟩ := three A hA B hB C hC
    exact h x h1 h2
  obtain ⟨E0, hE0, -⟩ := avoid ∅ (by simp)
  classical
  have hex : ∃ n, ∃ A ∈ F, ∃ B ∈ F, (A ∩ B).card = n := ⟨_, E0, hE0, E0, hE0, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := Nat.find_spec hex
  have hmin : ∀ C ∈ F, ∀ D ∈ F, Nat.find hex ≤ (C ∩ D).card := fun C hC D hD =>
    Nat.find_min' hex ⟨C, hC, D, hD, rfl⟩
  set μ := Nat.find hex with hμdef
  have hμ : t < μ := hAB ▸ big A hA B hB
  obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, 1 ≤ k ∧ k * t + 1 ≤ μ ∧ μ ≤ (k + 1) * t := by
    refine ⟨(μ - 1) / t, ?_, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le ht).2 (by omega)
    · have := Nat.div_mul_le_self (μ - 1) t; omega
    · have := Nat.lt_div_mul_add (a := μ - 1) ht
      rw [Nat.succ_mul]; omega
  obtain ⟨G, hG1, hG2, hG3⟩ := grow unif avoid hA hB hmin hAB hμ (k + 1) (A ∩ B) subset_rfl
    (hAB.trans_le hk3)
  have hspan := loc' (insert A (insert B G)) (by simp) (by
      intro e he
      simp only [Finset.mem_insert] at he
      rcases he with rfl | rfl | he
      · exact hA
      · exact hB
      · exact hG1 e he) (by
      intro v
      by_cases h : v ∈ A ∩ B
      · obtain ⟨e, he, h⟩ := hG2 v h
        exact ⟨e, by simp [he], h⟩
      · rw [Finset.mem_inter, not_and_or] at h
        rcases h with h | h
        · exact ⟨A, by simp, h⟩
        · exact ⟨B, by simp, h⟩)
  simp only [Finset.biUnion_insert, id, ← Finset.union_assoc] at hspan
  have hu := Finset.card_union_add_card_inter A B
  rw [unif A hA, unif B hB, hAB] at hu
  have hm1 : (k + 1) * (μ + t) + μ ≤ k * r + 2 := by
    have e1 : (k + 1) * r = k * r + r := Nat.succ_mul _ _
    omega
  have hk : k = 1 := by
    by_contra hne
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have a1 : ((j + 2 + 1) * (μ + t) + μ : ℝ) ≤ (j + 2) * r + 2 := by exact_mod_cast hm1
    have a2 : ((j + 2) * t + 1 : ℝ) ≤ μ := by exact_mod_cast hk2
    have a3 : (2 * r : ℝ) ≤ 11 * t + 1 := by exact_mod_cast h11
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have b1 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ j + 2)
    have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ j + 4)
    have b3 : (0 : ℝ) ≤ j * t := by positivity
    have b4 : (0 : ℝ) ≤ j * (j * t) := by positivity
    nlinarith
  subst hk
  have hm2 : 3 * μ + 2 * t ≤ r + 2 := by omega
  have hm2' : (3 * μ + 2 * t : ℝ) ≤ r + 2 := by exact_mod_cast hm2
  have hμ' : (t : ℝ) + 1 ≤ μ := by exact_mod_cast hμ
  have four' : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, (∀ x, x ∈ A → x ∈ B → x ∈ C → x ∉ D) →
      3 * r - 2 ≤ (A ∪ B ∪ C ∪ D).card := by
    intro A hA B hB C hC D hD h
    have := loc' {A, B, C, D} (by simp) (by simp [hA, hB, hC, hD]) (by
      intro v
      by_cases h1 : v ∈ A
      · by_cases h2 : v ∈ B
        · by_cases h3 : v ∈ C
          · exact ⟨D, by simp, h v h1 h2 h3⟩
          · exact ⟨C, by simp, h3⟩
        · exact ⟨B, by simp, h2⟩
      · exact ⟨A, by simp, h1⟩)
    simpa only [Finset.biUnion_insert, Finset.singleton_biUnion, id, ← Finset.union_assoc]
      using this
  refine ⟨(r + 2) / t - 5, μ / t - 1, r / t, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA; rw [m_eq, unif A hA]
  · rw [add_div]; have : (0 : ℝ) < 2 / t := by positivity
    linarith
  · have : (1 : ℝ) / t ≤ μ / t - 1 := by
      rw [le_sub_iff_add_le, div_add_one ht'.ne', div_le_div_iff_of_pos_right ht']
      linarith
    have h2 : (2 : ℝ) / t = 2 * (1 / t) := by ring
    rw [add_div, h2]; linarith
  · rw [le_sub_iff_add_le, div_add_one ht'.ne', div_le_div_iff_of_pos_right ht']
    linarith
  · have : (3 * μ + 2 * t : ℝ) / t ≤ (r + 2) / t := div_le_div_of_nonneg_right hm2' ht'.le
    have h3 : (3 * μ + 2 * t : ℝ) / t = 3 * (μ / t) + 2 := by field_simp
    linarith
  · have := div_le_of_le_mul₀ ht'.le (by positivity) hz
    linarith
  · intro A hA B hB
    have : (μ : ℝ) ≤ (A ∩ B).card := by exact_mod_cast hmin A hA B hB
    have := div_le_div_of_nonneg_right this ht'.le
    rw [m_eq]; linarith
  · refine ⟨A, hA, B, hB, ?_⟩
    rw [m_eq, hAB]; ring
  · intro A hA B hB C hC D hD h
    have h1 := four' A hA B hB C hC D hD h
    have h2 : (3 * r : ℝ) ≤ (A ∪ B ∪ C ∪ D).card + 2 := by
      have : 3 * r ≤ (A ∪ B ∪ C ∪ D).card + 2 := by omega
      exact_mod_cast this
    have h3 := div_le_div_of_nonneg_right h2 ht'.le
    rw [add_div, ← m_eq] at h3
    have key : m t (A ∩ B) + m t (C ∩ (A ∪ B)) + m t (D ∩ (A ∪ B ∪ C)) =
        m t A + m t B + m t C + m t D - m t (A ∪ B ∪ C ∪ D) := by
      meas [h] A B C D
    rw [key, m_eq t A, m_eq t B, m_eq t C, m_eq t D, unif A hA, unif B hB, unif C hC, unif D hD,
      add_div]
    have h4 : (3 * r : ℝ) / t = 3 * (r / t) := by ring
    linarith
  · intro T hT
    refine avoid T ?_
    rw [m_eq, div_le_one ht'] at hT
    exact_mod_cast hT

end Normalization

section Lists

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t : ℕ} {F : Set (Finset V)} {z s ρ : ℝ}

theorem Setup.s_pos (S : Setup t F z s ρ) : 0 < s := by
  have ht : (0 : ℝ) < t := by exact_mod_cast S.tpos
  exact lt_of_lt_of_le (by positivity) S.inv_t

/-- One edge inside the union of two others. -/
theorem Setup.one (S : Setup t F z s ρ) {A B C : Finset V} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (h : m t (A ∩ B ∩ C) ≤ 1) : m t (A ∩ (B ∪ C)) ≤ 2 + z - 2 * s := by
  have hs := S.s_pos
  have hsub : A ∩ B ∩ C ⊆ B ∩ C := by
    intro x hx; simp only [Finset.mem_inter] at hx ⊢; tauto
  obtain ⟨T, h1, h2, h3⟩ := sel S.tpos hsub (grid_one S.tpos) h
    (by linarith [S.pair B hB C hC])
  obtain ⟨D, hD, hDT⟩ := S.avoid T h3.le
  have h4 := S.four B hB C hC A hA D hD (by
    intro x hb hc ha hd
    exact hDT x hd (h1 (by simp [ha, hb, hc])))
  have k1 : m t (D ∩ B) + m t (D ∩ C) + m t T ≤ m t (D ∩ (B ∪ C ∪ A)) + m t (B ∩ C) := by
    meas [h2, hDT] A B C D T
  linarith [S.pair D hD B hB, S.pair D hD C hC]

omit [Fintype V] in
theorem exists_packs {k : ℕ} (n : ℕ) : ∀ S : Finset V, n * k ≤ S.card →
    ∃ c : Fin n → Finset V, (∀ i, c i ⊆ S ∧ (c i).card = k) ∧
      ∀ i j, i ≠ j → ∀ x ∈ c i, x ∉ c j := by
  induction n with
  | zero => exact fun S _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro S hS
    rw [Nat.succ_mul] at hS
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := S) (n := k) (by omega)
    obtain ⟨c, h1, h2⟩ := ih (S \ T) (by rw [Finset.card_sdiff_of_subset hT]; omega)
    refine ⟨Fin.cons T c, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨hT, hTc⟩
      · exact ⟨(h1 i).1.trans Finset.sdiff_subset, (h1 i).2⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => absurd rfl h
      · intro _ x hx hx'
        exact (Finset.mem_sdiff.1 ((h1 j).1 hx')).2 hx
      · intro _ x hx hx'
        exact (Finset.mem_sdiff.1 ((h1 i).1 hx)).2 hx'
      · intro h x hx
        exact h2 i j (fun hh => h (by rw [hh])) x hx

/-- Edges available in the list for the pair `A, B` in the triple `A, B, C`. -/
def listSet (t : ℕ) (F : Set (Finset V)) (A B C : Finset V) : Set (Finset V) :=
  {e | e ∈ F ∧ m t (e ∩ (A ∩ B)) ≤ m t (A ∩ B) - 1 ∧ ∀ x, x ∈ A → x ∈ B → x ∈ C → x ∉ e}

/-- The part of the union attached to the pair `A, B`. -/
def part (A B C : Finset V) : Finset V := ((A ∩ B) \ C) ∪ (C \ (A ∪ B))

theorem Setup.list_union (S : Setup t F z s ρ) {A B C D : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hC : C ∈ F) (hD : D ∈ listSet t F A B C) :
    m t (D ∩ (A ∪ B ∪ C)) ≤ 5 + z + m t (A ∩ B ∩ C)
      - m t (A ∩ B) - m t (A ∩ C) - m t (B ∩ C) := by
  have h := S.four A hA B hB C hC D hD.1 hD.2.2
  have k : m t (C ∩ (A ∪ B)) = m t (A ∩ C) + m t (B ∩ C) - m t (A ∩ B ∩ C) := by
    meas [] A B C
  linarith

theorem Setup.list_part (S : Setup t F z s ρ) {A B C D : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hC : C ∈ F) (hD : D ∈ listSet t F A B C) :
    m t (D ∩ part A B C) ≤ 1 + z + m t (A ∩ B ∩ C) + m t (A ∩ B)
      - m t (A ∩ C) - m t (B ∩ C) - 2 * s := by
  have h := S.list_union hA hB hC hD
  have k : m t (D ∩ part A B C) + m t (D ∩ A) + m t (D ∩ B) ≤
      m t (D ∩ (A ∪ B ∪ C)) + 2 * m t (D ∩ (A ∩ B)) := by
    unfold part
    meas [] A B C D
  linarith [S.pair D hD.1 A hA, S.pair D hD.1 B hB, hD.2.1]

theorem Setup.exists_list (S : Setup t F z s ρ) {A B C : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hq : m t (A ∩ B ∩ C) ≤ 1 / 10 ^ 4) (ha : m t (A ∩ B) - 1 ≤ 1 / 10 ^ 4) :
    ∃ D : Dist (listSet t F A B C),
      (integ t fun x => pr D x * pr D x * ind (A ∪ B ∪ C)ᶜ x) ≤
        z - 4 * s + 4.01 * (m t (A ∩ B) - 1) := by
  have ht : 0 < t := S.tpos
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hs := S.s_pos
  have hsz := S.hsz
  have hz := S.hz
  have hAB := S.pair A hA B hB
  set a := m t (A ∩ B) - 1 with had
  set q := m t (A ∩ B ∩ C) with hqd
  have hq0 : 0 ≤ q := m_nonneg _ _
  have hct : t < (A ∩ B).card := by
    rw [m_eq] at hAB
    have : (1 : ℝ) < (A ∩ B).card / t := by linarith
    rw [one_lt_div ht'] at this
    exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, (A ∩ B).card = t + k := ⟨_, (Nat.add_sub_of_le hct.le).symm⟩
  have hk0 : 0 < k := by omega
  have hka : a = k / t := by
    rw [had, m_eq, hk]; push_cast; field_simp; ring
  set M := ((A ∩ B) \ C).card with hM
  have hMm : (M : ℝ) / t = 1 + a - q := by
    rw [hM, ← m_eq, had, hqd]
    have : m t ((A ∩ B) \ C) = m t (A ∩ B) - m t (A ∩ B ∩ C) := by meas [] A B C
    linarith
  set n := M / k with hn
  have hna : 1 - q ≤ n * a := by
    have h1 : M < n * k + k := Nat.lt_div_mul_add hk0
    have h2 : (M : ℝ) / t ≤ (n * k + k) / t := by
      refine div_le_div_of_nonneg_right ?_ ht'.le
      exact_mod_cast h1.le
    rw [hMm] at h2
    have h3 : ((n : ℝ) * k + k) / t = n * a + a := by rw [hka]; ring
    linarith
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hna; norm_num at hna; linarith
    · exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨c, hc1, hc2⟩ := exists_packs (k := k) n ((A ∩ B) \ C) (Nat.div_mul_le_self M k)
  have hc3 : ∀ i, m t (c i) = a := fun i => by rw [m_eq, (hc1 i).2, hka]
  have hex : ∀ i, ∃ e ∈ F, ∀ x, x ∈ e → x ∉ (A ∩ B) \ c i := by
    intro i
    refine S.avoid _ ?_
    have h1 := (hc1 i).1
    have : m t ((A ∩ B) \ c i) ≤ m t (A ∩ B) - m t (c i) := by
      generalize c i = P at h1 ⊢
      meas [h1] A B C P
    rw [hc3] at this
    linarith
  choose f hf1 hf2 using hex
  have hf3 : ∀ i, m t (f i ∩ (A ∩ B)) ≤ a := by
    intro i
    rw [← hc3 i]
    refine m_mono fun x hx => ?_
    have := hf2 i x (Finset.mem_inter.1 hx).1
    by_contra h
    exact this (Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hx).2, h⟩)
  have hf4 : ∀ i, f i ∈ listSet t F A B C := by
    refine fun i => ⟨hf1 i, hf3 i, fun x h1 h2 h3 h4 => ?_⟩
    have := hf2 i x h4
    refine this (Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨h1, h2⟩, fun h => ?_⟩)
    exact (Finset.mem_sdiff.1 ((hc1 i).1 h)).2 h3
  obtain ⟨D, hD⟩ := exists_uniform hn0 f hf4
  refine ⟨D, ?_⟩
  rw [← Ex_Ex_m]
  have hαnn : 0 ≤ z - 4 * s + a := by linarith
  have hdiff : ∀ i j, i ≠ j → m t (f i ∩ f j ∩ (A ∪ B ∪ C)ᶜ) ≤ z - 4 * s + a := by
    intro i j hij
    have h1 := S.four A hA B hB (f i) (hf1 i) (f j) (hf1 j) (by
      intro x ha hb hi hj
      have hi' := hf2 i x hi
      have hj' := hf2 j x hj
      simp only [Finset.mem_sdiff, Finset.mem_inter, ha, hb, true_and, not_not] at hi' hj'
      exact hc2 i j hij x hi' hj')
    have k1 : m t (f i ∩ f j ∩ (A ∪ B ∪ C)ᶜ) + m t (f i ∩ A) + m t (f i ∩ B) + m t (f j ∩ A) +
        m t (f j ∩ B) ≤ m t (f i ∩ (A ∪ B)) + m t (f j ∩ (A ∪ B ∪ f i)) + m t (f i ∩ (A ∩ B))
          + m t (f j ∩ (A ∩ B)) := by
      generalize f i = P
      generalize f j = Q
      meas [] A B P Q C
    linarith [S.pair _ (hf1 i) A hA, S.pair _ (hf1 i) B hB, S.pair _ (hf1 j) A hA,
      S.pair _ (hf1 j) B hB, hf3 i, hf3 j]
  have hsame : ∀ i j, m t (f i ∩ f j ∩ (A ∪ B ∪ C)ᶜ) ≤ 3.001 := by
    intro i j
    have k1 : m t (f i ∩ f j ∩ (A ∪ B ∪ C)ᶜ) + m t (f i ∩ A) + m t (f i ∩ B) ≤ m t (f i)
        + m t (f i ∩ (A ∩ B)) := by
      generalize f i = P
      generalize f j = Q
      meas [] A B P Q C
    rw [S.unif _ (hf1 i)] at k1
    linarith [S.pair _ (hf1 i) A hA, S.pair _ (hf1 i) B hB, hf3 i, S.rho_le]
  have hrow : ∀ i, (∑ j, m t (f i ∩ f j ∩ (A ∪ B ∪ C)ᶜ)) ≤ n * (z - 4 * s + a) + 3.001 := by
    intro i
    calc (∑ j, m t (f i ∩ f j ∩ (A ∪ B ∪ C)ᶜ))
        ≤ ∑ j, ((z - 4 * s + a) + if i = j then 3.001 else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases h : i = j
          · rw [ite_eq_left h]; linarith [hsame i j]
          · rw [ite_eq_right h, add_zero]; exact hdiff i j h
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq]
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mem_univ, ite_true]
  have hβ : (n * (z - 4 * s + a) + 3.001) / n ≤ z - 4 * s + 4.01 * a := by
    rw [div_le_iff₀ hn']
    nlinarith
  simp only [hD]
  rw [div_le_iff₀ hn']
  calc (∑ i, (∑ j, m t (f i ∩ f j ∩ (A ∪ B ∪ C)ᶜ)) / n)
      ≤ ∑ _i : Fin n, (z - 4 * s + 4.01 * a) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (div_le_div_of_nonneg_right (hrow i) hn'.le).trans hβ
    _ = _ := by simp; ring

end Lists

section Representatives

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t : ℕ} {F : Set (Finset V)} {z s ρ : ℝ}

omit [DecidableEq V] in
theorem integ_add {f g : V → ℝ} :
    (integ t fun x => f x + g x) = integ t f + integ t g := map_add (integ t) f g

omit [DecidableEq V] in
theorem integ_mul (c : ℝ) {f : V → ℝ} :
    (integ t fun x => c * f x) = c * integ t f := map_smul (integ t) c f

omit [DecidableEq V] in
theorem integ_nonneg {f : V → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ integ t f := by
  have := integ_mono (t := t) (f := 0) (g := f) h
  simpa using this

/-- Every edge meets `R` in measure at least `1 - h`. -/
def Hits (t : ℕ) (F : Set (Finset V)) (R : Finset V) (h : ℝ) : Prop :=
  ∀ H ∈ F, 1 - h ≤ m t (R ∩ H)

/-- Expected missing measure of the row `R`. -/
theorem Ex_sdiff {G : Set (Finset V)} (D : Dist G) (R : Finset V) :
    (Ex D fun e => m t (R \ e)) = m t R - integ t fun x => pr D x * ind R x := by
  rw [← Ex_m, ← Ex_const D (m t R), ← Ex_sub]
  congr 1; funext e
  meas [] R e

/-- A row with representatives meets every edge. -/
theorem Setup.hits (S : Setup t F z s ρ) {G : Set (Finset V)} (hG : ∀ e ∈ G, e ∈ F) (D : Dist G)
    {R : Finset V} {b c : ℝ} (hR : m t R = 2) (hb : (Ex D fun e => m t (R \ e)) ≤ b)
    (hc : (integ t fun x => pr D x * pr D x * ind Rᶜ x) ≤ c) :
    Hits t F R (z + 2 * b + c) := by
  intro H hH
  have hs := S.s_pos
  have key : ∀ e ∈ G, ∀ e' ∈ G,
      1 - z - m t (R ∩ H) ≤ m t (R \ e) + m t (R \ e') + m t (e ∩ e' ∩ Rᶜ) := by
    intro e he e' he'
    rcases le_or_gt (m t (e ∩ e' ∩ H)) 1 with h | h
    · have h1 := S.one (hG e he) (hG e' he') hH h
      have h2 := S.pair e (hG e he) H hH
      have k1 : m t R + m t (e ∩ H) ≤ m t (e ∩ (e' ∪ H)) + m t (R ∩ H) + m t (R \ e) +
          m t (R \ e') := by meas [] R H e e'
      linarith [m_nonneg t (e ∩ e' ∩ Rᶜ)]
    · have k1 : m t (e ∩ e' ∩ H) ≤ m t (R ∩ H) + m t (e ∩ e' ∩ Rᶜ) := by meas [] R H e e'
      linarith [m_nonneg t (R \ e), m_nonneg t (R \ e'), S.s_pos, S.hsz]
  have h2 : 1 - z - m t (R ∩ H) ≤ Ex D fun e => Ex D fun e' =>
      m t (R \ e) + m t (R \ e') + m t (e ∩ e' ∩ Rᶜ) :=
    le_Ex D fun e he => le_Ex D fun e' he' => key e he e' he'
  simp only [Ex_add, Ex_const] at h2
  rw [Ex_Ex_m] at h2
  linarith

/-- With high probability a representative has at most a unit in a set disjoint from the row. -/
theorem prob_bound {G : Set (Finset V)} (D : Dist G) {R W : Finset V} {c : ℝ}
    (hc : (integ t fun x => pr D x * pr D x * ind Rᶜ x) ≤ c) (hc' : c ≤ 1 / 15000)
    (hW : m t W ≤ 6) (hd : ∀ x, x ∈ W → x ∉ R) :
    (Ex D fun e => if m t (e ∩ W) ≤ 1 then (0 : ℝ) else 1) ≤ 1 / 50 := by
  have h1 : (Ex D fun e => if m t (e ∩ W) ≤ 1 then (0 : ℝ) else 1) ≤ Ex D fun e => m t (e ∩ W) := by
    refine Ex_mono D fun e _ => ?_
    split_ifs with h
    · exact m_nonneg _ _
    · exact (not_le.1 h).le
  refine h1.trans ?_
  rw [Ex_m]
  have h2 : (integ t fun x => pr D x * ind W x) ≤
      integ t fun x => 150 * (pr D x * pr D x * ind Rᶜ x) + 1 / 600 * ind W x := by
    refine integ_mono fun x => ?_
    have := hd x
    by_cases hx : x ∈ W
    · have hR := this hx
      simp only [ind, hx, hR, Finset.mem_compl, not_false_eq_true, ite_true, mul_one]
      nlinarith [sq_nonneg (pr D x - 1 / 300)]
    · simp only [ind, hx, ite_false, mul_zero, add_zero]
      have := pr_nonneg D x
      split_ifs <;> nlinarith
  rw [integ_add, integ_mul, integ_mul] at h2
  have h3 : integ t (fun x => ind W x) = m t W := rfl
  rw [h3] at h2
  linarith

/-- Comparison of two rows by complementary exclusions. -/
theorem Setup.compare (S : Setup t F z s ρ) {G : Set (Finset V)} (hG : ∀ e ∈ G, e ∈ F)
    (D : Dist G) {R T : Finset V} {b c hR hT : ℝ} (hR2 : m t R = 2) (hT2 : m t T = 2)
    (hb : (Ex D fun e => m t (R \ e)) ≤ b)
    (hc : (integ t fun x => pr D x * pr D x * ind Rᶜ x) ≤ c) (hc' : c ≤ 1 / 15000)
    (hRh : Hits t F R hR) (hTh : Hits t F T hT) (hTn : 0 ≤ hT) (hRn : 0 ≤ hR) (hc0 : 0 ≤ c) :
    1 - m t (R ∩ T) ≤ 3 * hT + 4 * hR + 2 * z + 2 * (b / 0.98) + c / 0.98 / 0.98 := by
  have hz0 : 0 ≤ z := by linarith [S.s_pos, S.hsz]
  have hb0 : 0 ≤ b := (le_Ex D fun e _ => m_nonneg _ _).trans hb
  rcases le_or_gt 1 (m t (R ∩ T)) with h | h
  · have h1 : 0 ≤ b / 0.98 := by positivity
    have h2 : 0 ≤ c / 0.98 / 0.98 := by positivity
    linarith
  obtain ⟨P, hP1, hP2, hP3⟩ := sel S.tpos (Finset.inter_subset_left : R ∩ T ⊆ R)
    (grid_one S.tpos) h.le (by linarith)
  obtain ⟨A, hA, hAP⟩ := S.avoid P hP3.le
  have hQ : m t (R \ P) ≤ 1 := by
    have : m t (R \ P) = m t R - m t P := by meas [hP2] R P
    linarith
  obtain ⟨A', hA', hAQ⟩ := S.avoid (R \ P) hQ
  have hAA : m t (A ∩ A') ≤ 6 := by
    have := m_mono (t := t) (Finset.inter_subset_left : A ∩ A' ⊆ A)
    rw [S.unif A hA] at this
    linarith [S.rho_le, S.hz]
  have hdis : ∀ x, x ∈ A ∩ A' → x ∉ R := by
    intro x hx hxR
    rw [Finset.mem_inter] at hx
    exact hAQ x hx.2 (Finset.mem_sdiff.2 ⟨hxR, hAP x hx.1⟩)
  obtain ⟨D', hD'⟩ := exists_cond D (fun e => m t (e ∩ (A ∩ A')) ≤ 1)
    (prob_bound D hc hc' hAA hdis)
  set W := T \ (R ∪ A) with hW
  have hRA := hRh A hA
  have hRA' := hRh A' hA'
  have hTA := hTh A hA
  have hWm : m t W ≤ 2 - m t (R ∩ T) - (1 - hT) := by
    have : m t W + m t (T ∩ A) + m t (R ∩ T) ≤ m t T := by
      have hP1' : ∀ x, x ∈ R → x ∈ T → x ∉ A := fun x h1 h2 h3 =>
        hAP x h3 (hP1 (Finset.mem_inter.2 ⟨h1, h2⟩))
      rw [hW]
      meas [hP1'] R T A
    linarith
  have hin : ∀ e ∈ {e | e ∈ G ∧ m t (e ∩ (A ∩ A')) ≤ 1},
      1 - hT - m t (R ∩ T) - z - 2 * hR - m t (R \ e) ≤ m t (e ∩ W) := by
    intro e he
    have heF := hG e he.1
    have h1 := S.one heF hA hA' (by
      have : e ∩ A ∩ A' = e ∩ (A ∩ A') := Finset.inter_assoc _ _ _
      rw [this]; exact he.2)
    have h2 := hTh e heF
    have k1 : m t (T ∩ e) + m t (R ∩ A) + m t (R ∩ A') ≤
        m t (e ∩ (A ∪ A')) + m t (R ∩ T) + m t (e ∩ W) + m t (R \ e) := by
      rw [hW]
      meas [hdis] R T A A' e
    linarith [S.s_pos]
  have h1 := Ex_mono D' hin
  rw [Ex_sub, Ex_const, Ex_m] at h1
  have h2 := hD' (fun e => m t (R \ e)) fun e => m_nonneg _ _
  have h3 : ∀ x, pr D' x ≤ pr D x / 0.98 := fun x => hD' _ fun e => ind_nonneg e x
  have h4 : 2 * (integ t fun x => pr D' x * ind W x) ≤
      (1 / 0.98 / 0.98) * (integ t fun x => pr D x * pr D x * ind Rᶜ x) + m t W := by
    rw [← integ_mul, ← integ_mul]
    change _ ≤ _ + integ t (fun x => ind W x)
    rw [← integ_add]
    refine integ_mono fun x => ?_
    by_cases hx : x ∈ W
    · have hxR : x ∉ R := fun h => (Finset.mem_sdiff.1 hx).2 (Finset.mem_union_left _ h)
      simp only [ind, hx, hxR, Finset.mem_compl, not_false_eq_true, ite_true, mul_one]
      have a1 := pr_nonneg D' x
      have a2 := mul_self_le_mul_self a1 (h3 x)
      have a3 : pr D x / 0.98 * (pr D x / 0.98) = 1 / 0.98 / 0.98 * (pr D x * pr D x) := by ring
      nlinarith [sq_nonneg (pr D' x - 1)]
    · simp only [ind, hx, ite_false, mul_zero, add_zero]
      have := pr_nonneg D x
      split_ifs <;> positivity
  have h5 : (1 / 0.98 / 0.98) * (integ t fun x => pr D x * pr D x * ind Rᶜ x) ≤
      c / 0.98 / 0.98 := by
    have := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 / 0.98 / 0.98)
    exact this.trans_eq (by ring)
  have h6 : (Ex D fun e => m t (R \ e)) / 0.98 ≤ b / 0.98 := by
    exact div_le_div_of_nonneg_right hb (by norm_num)
  linarith

end Representatives

section Start

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t : ℕ} {F : Set (Finset V)} {z s ρ : ℝ}

/-- A row of measure two with a distribution of representing edges. -/
def Rep (t : ℕ) (F : Set (Finset V)) (R : Finset V) (b c : ℝ) : Prop :=
  m t R = 2 ∧ ∃ D : Dist F, (Ex D fun e => m t (R \ e)) ≤ b ∧
    (integ t fun x => pr D x * pr D x * ind Rᶜ x) ≤ c

omit [Fintype V] in
theorem exists_top (G : Finset V) (f : V → ℝ) (k : ℕ) (hk : k ≤ G.card) :
    ∃ X ⊆ G, X.card = k ∧ ∀ x ∈ X, ∀ y ∈ G, y ∉ X → f y ≤ f x := by
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨X, h1, h2, h3⟩ := ih (by omega)
    have hne : (G \ X).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset h1]; omega
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (G \ X) f hne
    rw [Finset.mem_sdiff] at ha
    refine ⟨insert a X, ?_, ?_, ?_⟩
    · exact Finset.insert_subset ha.1 h1
    · rw [Finset.card_insert_of_notMem ha.2, h2]
    · intro x hx y hy hyX
      rw [Finset.mem_insert, not_or] at hyX
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hmax y (Finset.mem_sdiff.2 ⟨hy, hyX.2⟩)
      · exact h3 x hx y hy hyX.2

/-- A unit on the largest values of a function with values in `[0,1]`. -/
theorem top_unit (ht : 0 < t) {G : Finset V} {f : V → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hG : 1 ≤ m t G) : ∃ X ⊆ G, m t X = 1 ∧
      (integ t fun x => f x * f x * ind G x) - max 0 ((integ t fun x => f x * ind G x) - 1) ≤
        integ t fun x => f x * ind X x := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hc : t ≤ G.card := by
    rw [m_eq, le_div_iff₀ ht', one_mul] at hG
    exact_mod_cast hG
  obtain ⟨X, hX, hXc, hX'⟩ := exists_top G f t hc
  have hX1 : m t X = 1 := by rw [m_eq, hXc, div_self ht'.ne']
  refine ⟨X, hX, hX1, ?_⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image X f (Finset.card_pos.1 (hXc ▸ ht))
  have key : (integ t fun x => f x * f x * ind G x) ≤
      integ t fun x => (f x * ind X x + f a * (f x * ind G x)) + (-f a) * ind X x := by
    refine integ_mono fun x => ?_
    by_cases hx : x ∈ X
    · have hxG := hX hx
      simp only [ind, hx, hxG, ite_true, mul_one]
      nlinarith [mul_nonneg (sub_nonneg.2 (h1 x)) (sub_nonneg.2 (hmin x hx))]
    · by_cases hxG : x ∈ G
      · simp only [ind, hx, hxG, ite_true, ite_false, mul_one, mul_zero, zero_add, add_zero]
        exact mul_le_mul_of_nonneg_right (hX' a ha x hxG hx) (h0 x)
      · simp [ind, hx, hxG]
  rw [integ_add, integ_add, integ_mul, integ_mul] at key
  have e1 : integ t (fun x => ind X x) = 1 := hX1
  rw [e1] at key
  have h5 : f a * ((integ t fun x => f x * ind G x) - 1) ≤
      max 0 ((integ t fun x => f x * ind G x) - 1) := by
    rcases le_total 0 ((integ t fun x => f x * ind G x) - 1) with h | h
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [h1 a]
    · refine le_trans ?_ (le_max_left _ _)
      exact mul_nonpos_of_nonneg_of_nonpos (h0 a) h
  linarith

/-- Overlap of draws from two lists inside the third part. -/
theorem Setup.overlap (S : Setup t F z s ρ) {G G' : Set (Finset V)} (hG : ∀ e ∈ G, e ∈ F)
    (hG' : ∀ e ∈ G', e ∈ F) (D : Dist G) (E : Dist G') {P Q R U : Finset V}
    (hU : ∀ x, x ∈ P ∨ x ∈ Q ∨ x ∈ R ∨ x ∉ U ∨ pr D x = 0) :
    1 - ((integ t fun x => pr D x * ind P x) + (integ t fun x => pr E x * ind Q x) +
      ((integ t fun x => pr D x * pr D x * ind Uᶜ x) +
        (integ t fun x => pr E x * pr E x * ind Uᶜ x)) / 2) ≤
      integ t fun x => pr D x * pr E x * ind R x := by
  have h1 : 1 ≤ integ t fun x => pr D x * pr E x * ind Finset.univ x := by
    rw [← Ex_Ex_m]
    refine le_Ex D fun e he => le_Ex E fun e' he' => ?_
    rw [Finset.inter_univ]
    linarith [S.pair e (hG e he) e' (hG' e' he'), S.s_pos]
  have h2 : (integ t fun x => pr D x * pr E x * ind Finset.univ x) ≤
      integ t fun x => (pr D x * ind P x + pr E x * ind Q x) +
        ((1 / 2) * (pr D x * pr D x * ind Uᶜ x) + (1 / 2) * (pr E x * pr E x * ind Uᶜ x)) +
          pr D x * pr E x * ind R x := by
    refine integ_mono fun x => ?_
    have a0 := pr_nonneg D x
    have a1 := pr_le_one D x
    have b0 := pr_nonneg E x
    have b1 := pr_le_one E x
    have hp : 0 ≤ pr D x * pr E x := mul_nonneg a0 b0
    have hp1 : pr D x * pr E x ≤ pr D x := mul_le_of_le_one_right a0 b1
    have hp2 : pr D x * pr E x ≤ pr E x := mul_le_of_le_one_left b0 a1
    have c1 : 0 ≤ pr D x * ind P x := mul_nonneg a0 (ind_nonneg _ _)
    have c2 : 0 ≤ pr E x * ind Q x := mul_nonneg b0 (ind_nonneg _ _)
    have c3 : 0 ≤ pr D x * pr D x * ind Uᶜ x := mul_nonneg (mul_self_nonneg _) (ind_nonneg _ _)
    have c4 : 0 ≤ pr E x * pr E x * ind Uᶜ x := mul_nonneg (mul_self_nonneg _) (ind_nonneg _ _)
    have c5 : 0 ≤ pr D x * pr E x * ind R x := mul_nonneg hp (ind_nonneg _ _)
    have e : ind Finset.univ x = 1 := by simp [ind]
    rw [e, mul_one]
    rcases hU x with h | h | h | h | h
    · have e : ind P x = 1 := by simp [ind, h]
      rw [e] at *; linarith
    · have e : ind Q x = 1 := by simp [ind, h]
      rw [e] at *; linarith
    · have e : ind R x = 1 := by simp [ind, h]
      rw [e] at *; linarith
    · have e : ind Uᶜ x = 1 := by simp [ind, h]
      rw [e] at *; nlinarith [sq_nonneg (pr D x - pr E x)]
    · rw [h, zero_mul]
      rw [h] at c1 c3 c5
      linarith
  simp only [integ_add, integ_mul] at h2
  linarith

/-- The unit chosen in one part of a triple. -/
theorem unit_in_part (ht : 0 < t) {p q : V → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp1 : ∀ x, p x ≤ 1) (hq1 : ∀ x, q x ≤ 1) {G : Finset V} (hG : 1 ≤ m t G) {β γ : ℝ}
    (h1 : 1 - β ≤ integ t fun x => p x * q x * ind G x)
    (h2 : (integ t fun x => p x * ind G x) + (integ t fun x => q x * ind G x) ≤ 2 + γ)
    (hγ : 0 ≤ γ) :
    ∃ X ⊆ G, m t X = 1 ∧
      2 - (integ t fun x => p x * ind X x) - (integ t fun x => q x * ind X x) ≤ 2 * β + γ := by
  obtain ⟨X, hX, hX1, h⟩ := top_unit ht (f := fun x => (p x + q x) / 2)
    (fun x => by linarith [hp0 x, hq0 x]) (fun x => by linarith [hp1 x, hq1 x]) hG
  refine ⟨X, hX, hX1, ?_⟩
  have e : ∀ Y : Finset V, (integ t fun x => (p x + q x) / 2 * ind Y x) =
      1 / 2 * (integ t fun x => p x * ind Y x) + 1 / 2 * (integ t fun x => q x * ind Y x) := by
    intro Y
    rw [← integ_mul, ← integ_mul, ← integ_add]
    exact integ_eq fun x => by ring
  have h3 : (integ t fun x => p x * q x * ind G x) ≤
      integ t fun x => (p x + q x) / 2 * ((p x + q x) / 2) * ind G x := by
    refine integ_mono fun x => mul_le_mul_of_nonneg_right ?_ (ind_nonneg _ _)
    nlinarith [sq_nonneg (p x - q x)]
  rw [e, e] at h
  have h4 : max 0 (1 / 2 * (integ t fun x => p x * ind G x) +
      1 / 2 * (integ t fun x => q x * ind G x) - 1) ≤ γ / 2 := by
    refine max_le (by linarith) (by linarith)
  linarith

theorem integ_sub_split {p : V → ℝ} {G₁ G₂ G₃ U : Finset V} (hp0 : ∀ x, 0 ≤ p x)
    (h1 : ∀ x, x ∈ G₁ → x ∈ U ∧ x ∉ G₂ ∧ x ∉ G₃) (h2 : ∀ x, x ∈ G₂ → x ∈ U ∧ x ∉ G₃)
    (h3 : ∀ x, x ∈ G₃ → x ∈ U) :
    (integ t fun x => p x * ind G₁ x) + (integ t fun x => p x * ind G₂ x) +
      (integ t fun x => p x * ind G₃ x) ≤ integ t fun x => p x * ind U x := by
  rw [← integ_add, ← integ_add]
  refine integ_mono fun x => ?_
  have a1 := h1 x
  have a2 := h2 x
  have a3 := h3 x
  have := hp0 x
  by_cases x1 : x ∈ G₁ <;> by_cases x2 : x ∈ G₂ <;> by_cases x3 : x ∈ G₃ <;>
    by_cases x4 : x ∈ U <;> simp_all [ind]

/-- Rows obtained from one list and the two units in the other parts. -/
theorem rep_of_units (D : Dist F) {X Y U : Finset V} (hX : m t X = 1) (hY : m t Y = 1)
    (hd : ∀ x, x ∈ X → x ∉ Y) (hXU : X ⊆ U) (hYU : Y ⊆ U) {w v b c : ℝ}
    (h1 : 2 - (integ t fun x => pr D x * ind X x) - (integ t fun x => pr D x * ind Y x) ≤ b)
    (h2 : (integ t fun x => pr D x * ind U x) ≤ 2 + w)
    (h3 : (integ t fun x => pr D x * pr D x * ind Uᶜ x) ≤ v) (hc : v + w + b ≤ c) :
    Rep t F (X ∪ Y) b c := by
  have h2' : m t (X ∪ Y) = 2 := by
    have : m t (X ∪ Y) = m t X + m t Y := by meas [hd] X Y
    linarith
  have e : (integ t fun x => pr D x * ind (X ∪ Y) x) =
      (integ t fun x => pr D x * ind X x) + (integ t fun x => pr D x * ind Y x) := by
    rw [← integ_add]
    refine integ_eq fun x => ?_
    have := hd x
    by_cases x1 : x ∈ X <;> by_cases x2 : x ∈ Y <;> simp_all [ind]
  refine ⟨h2', D, ?_, ?_⟩
  · rw [Ex_sdiff, e, h2']; linarith
  · have h5 : (integ t fun x => pr D x * pr D x * ind (X ∪ Y)ᶜ x) ≤
        integ t fun x => (pr D x * pr D x * ind Uᶜ x + pr D x * ind U x) +
          (-1) * (pr D x * ind (X ∪ Y) x) := by
      refine integ_mono fun x => ?_
      have a1 := @hXU x
      have a2 := @hYU x
      have a0 := pr_nonneg D x
      have b1 := mul_le_of_le_one_right a0 (pr_le_one D x)
      by_cases x1 : x ∈ X <;> by_cases x2 : x ∈ Y <;> by_cases x3 : x ∈ U <;> simp_all [ind]
    rw [integ_add, integ_add, integ_mul, e] at h5
    linarith

end Start

section Triangle

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t : ℕ} {F : Set (Finset V)} {z s ρ : ℝ}

theorem integ_mul_le_left {p q : V → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq1 : ∀ x, q x ≤ 1) (G : Finset V) :
    (integ t fun x => p x * q x * ind G x) ≤ integ t fun x => p x * ind G x :=
  integ_mono fun x => mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hp0 x) (hq1 x))
    (ind_nonneg _ _)

theorem integ_mul_le_right {p q : V → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hp1 : ∀ x, p x ≤ 1) (G : Finset V) :
    (integ t fun x => p x * q x * ind G x) ≤ integ t fun x => q x * ind G x :=
  integ_mono fun x => mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hq0 x) (hp1 x))
    (ind_nonneg _ _)

theorem integ_ind_le {p : V → ℝ} (hp1 : ∀ x, p x ≤ 1) (G : Finset V) :
    (integ t fun x => p x * ind G x) ≤ m t G :=
  integ_mono fun x => mul_le_of_le_one_left (ind_nonneg _ _) (hp1 x)

/-- One list in a triple, with its numerical bounds stated for named sets. -/
theorem Setup.list_data (S : Setup t F z s ρ) {A B C G U : Finset V} (hA : A ∈ F) (hB : B ∈ F)
    (hC : C ∈ F) (hq : m t (A ∩ B ∩ C) ≤ 1 / 10 ^ 4) (ha : m t (A ∩ B) - 1 ≤ 1 / 10 ^ 4)
    (hG : G = part A B C) (hU : U = A ∪ B ∪ C) :
    ∃ D : Dist (listSet t F A B C),
      (integ t fun x => pr D x * pr D x * ind Uᶜ x) ≤ z - 4 * s + 4.01 * (m t (A ∩ B) - 1) ∧
      (integ t fun x => pr D x * ind G x) ≤ 1 + z + m t (A ∩ B ∩ C) + m t (A ∩ B)
        - m t (A ∩ C) - m t (B ∩ C) - 2 * s ∧
      (integ t fun x => pr D x * ind U x) ≤ 5 + z + m t (A ∩ B ∩ C)
        - m t (A ∩ B) - m t (A ∩ C) - m t (B ∩ C) ∧
      ∀ x, x ∈ A → x ∈ B → x ∈ C → pr D x = 0 := by
  obtain ⟨D, hD⟩ := S.exists_list (C := C) hA hB hq ha
  subst hG hU
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · rw [← Ex_m]
    exact Ex_le D fun e he => S.list_part hA hB hC he
  · rw [← Ex_m]
    exact Ex_le D fun e he => S.list_union hA hB hC he
  · exact fun x h1 h2 h3 => pr_eq_zero D x fun e he => he.2.2 x h1 h2 h3

/-- The three units chosen from three pairwise overlapping functions. -/
theorem triangle_units (ht : 0 < t) {p₁ p₂ p₃ : V → ℝ} {G₁ G₂ G₃ U : Finset V}
    (p1 : ∀ x, 0 ≤ p₁ x) (p2 : ∀ x, 0 ≤ p₂ x) (p3 : ∀ x, 0 ≤ p₃ x)
    (q1 : ∀ x, p₁ x ≤ 1) (q2 : ∀ x, p₂ x ≤ 1) (q3 : ∀ x, p₃ x ≤ 1)
    (g1 : ∀ x, x ∈ G₁ → x ∈ U ∧ x ∉ G₂ ∧ x ∉ G₃) (g2 : ∀ x, x ∈ G₂ → x ∈ U ∧ x ∉ G₃)
    (g3 : ∀ x, x ∈ G₃ → x ∈ U) {d₁ d₂ d₃ v₁ v₂ v₃ w : ℝ}
    (hd1 : (integ t fun x => p₁ x * ind G₁ x) = d₁) (hd2 : (integ t fun x => p₂ x * ind G₂ x) = d₂)
    (hd3 : (integ t fun x => p₃ x * ind G₃ x) = d₃)
    (hv1 : 0 ≤ v₁) (hv2 : 0 ≤ v₂) (hv3 : 0 ≤ v₃) (hw : 0 ≤ w)
    (o12 : 1 - (d₁ + d₂ + (v₁ + v₂) / 2) ≤ integ t fun x => p₁ x * p₂ x * ind G₃ x)
    (o13 : 1 - (d₁ + d₃ + (v₁ + v₃) / 2) ≤ integ t fun x => p₁ x * p₃ x * ind G₂ x)
    (o23 : 1 - (d₂ + d₃ + (v₂ + v₃) / 2) ≤ integ t fun x => p₂ x * p₃ x * ind G₁ x)
    (u1 : (integ t fun x => p₁ x * ind U x) ≤ 2 + w)
    (u2 : (integ t fun x => p₂ x * ind U x) ≤ 2 + w)
    (u3 : (integ t fun x => p₃ x * ind U x) ≤ 2 + w)
    (r1 : 1 ≤ m t G₁) (r2 : 1 ≤ m t G₂) (r3 : 1 ≤ m t G₃) :
    ∃ X₁ ⊆ G₁, ∃ X₂ ⊆ G₂, ∃ X₃ ⊆ G₃, m t X₁ = 1 ∧ m t X₂ = 1 ∧ m t X₃ = 1 ∧
      2 - (integ t fun x => p₂ x * ind X₁ x) - (integ t fun x => p₃ x * ind X₁ x) ≤
        2 * (d₂ + d₃ + (v₂ + v₃) / 2) + (2 * w - d₂ - d₃ + (d₁ + d₂ + (v₁ + v₂) / 2)
          + (d₁ + d₃ + (v₁ + v₃) / 2)) ∧
      2 - (integ t fun x => p₁ x * ind X₂ x) - (integ t fun x => p₃ x * ind X₂ x) ≤
        2 * (d₁ + d₃ + (v₁ + v₃) / 2) + (2 * w - d₁ - d₃ + (d₁ + d₂ + (v₁ + v₂) / 2)
          + (d₂ + d₃ + (v₂ + v₃) / 2)) ∧
      2 - (integ t fun x => p₁ x * ind X₃ x) - (integ t fun x => p₂ x * ind X₃ x) ≤
        2 * (d₁ + d₂ + (v₁ + v₂) / 2) + (2 * w - d₁ - d₂ + (d₁ + d₃ + (v₁ + v₃) / 2)
          + (d₂ + d₃ + (v₂ + v₃) / 2)) := by
  have s1 := integ_sub_split (t := t) p1 g1 g2 g3
  have s2 := integ_sub_split (t := t) p2 g1 g2 g3
  have s3 := integ_sub_split (t := t) p3 g1 g2 g3
  have nn : ∀ {p : V → ℝ}, (∀ x, 0 ≤ p x) → ∀ G, 0 ≤ integ t fun x => p x * ind G x :=
    fun hp G => integ_nonneg fun x => mul_nonneg (hp x) (ind_nonneg _ _)
  have l12 := integ_mul_le_left (t := t) p1 q2 G₃
  have l12' := integ_mul_le_right (t := t) p2 q1 G₃
  have l13 := integ_mul_le_left (t := t) p1 q3 G₂
  have l13' := integ_mul_le_right (t := t) p3 q1 G₂
  have l23 := integ_mul_le_left (t := t) p2 q3 G₁
  have l23' := integ_mul_le_right (t := t) p3 q2 G₁
  have n1 := nn p1 G₁
  have n2 := nn p2 G₂
  have n3 := nn p3 G₃
  rw [hd1] at n1 s1
  rw [hd2] at n2 s2
  rw [hd3] at n3 s3
  obtain ⟨X₁, a1, b1, c1⟩ := unit_in_part ht p2 p3 q2 q3 r1 o23
    (γ := 2 * w - d₂ - d₃ + (d₁ + d₂ + (v₁ + v₂) / 2)
          + (d₁ + d₃ + (v₁ + v₃) / 2)) (by linarith) (by linarith)
  obtain ⟨X₂, a2, b2, c2⟩ := unit_in_part ht p1 p3 q1 q3 r2 o13
    (γ := 2 * w - d₁ - d₃ + (d₁ + d₂ + (v₁ + v₂) / 2)
          + (d₂ + d₃ + (v₂ + v₃) / 2)) (by linarith) (by linarith)
  obtain ⟨X₃, a3, b3, c3⟩ := unit_in_part ht p1 p2 q1 q2 r3 o12
    (γ := 2 * w - d₁ - d₂ + (d₁ + d₃ + (v₁ + v₃) / 2)
          + (d₂ + d₃ + (v₂ + v₃) / 2)) (by linarith) (by linarith)
  exact ⟨X₁, a1, X₂, a2, X₃, a3, b1, b2, b3, c1, c2, c3⟩

omit [Fintype V] in
theorem parts_cover (A₁ A₂ A₃ : Finset V) (x : V) :
    x ∈ part A₂ A₃ A₁ ∨ x ∈ part A₁ A₃ A₂ ∨ x ∈ part A₁ A₂ A₃ ∨ x ∉ A₁ ∪ A₂ ∪ A₃ ∨
      (x ∈ A₁ ∧ x ∈ A₂ ∧ x ∈ A₃) := by
  simp only [part, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

omit [Fintype V] in
theorem parts_disj (A₁ A₂ A₃ : Finset V) (x : V) :
    (x ∈ part A₂ A₃ A₁ → x ∈ A₁ ∪ A₂ ∪ A₃ ∧ x ∉ part A₁ A₃ A₂ ∧ x ∉ part A₁ A₂ A₃) ∧
    (x ∈ part A₁ A₃ A₂ → x ∈ A₁ ∪ A₂ ∪ A₃ ∧ x ∉ part A₁ A₂ A₃) ∧
    (x ∈ part A₁ A₂ A₃ → x ∈ A₁ ∪ A₂ ∪ A₃) := by
  simp only [part, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

omit [Fintype V] in
theorem union_rot (A₁ A₂ A₃ : Finset V) :
    A₁ ∪ A₂ ∪ A₃ = A₂ ∪ A₃ ∪ A₁ ∧ A₁ ∪ A₂ ∪ A₃ = A₁ ∪ A₃ ∪ A₂ := by
  constructor <;> (ext x; simp only [Finset.mem_union]; tauto)

/-- The starting triangle of rows. -/
theorem Setup.start (S : Setup t F z s ρ) :
    ∃ X Y Z : Finset V, m t X = 1 ∧ m t Y = 1 ∧ m t Z = 1 ∧
      (∀ x, x ∈ X → x ∉ Y) ∧ (∀ x, x ∈ X → x ∉ Z) ∧ (∀ x, x ∈ Y → x ∉ Z) ∧
      Rep t F (X ∪ Y) (30 * z) (37 * z) ∧ Rep t F (X ∪ Z) (30 * z) (37 * z) ∧
      Rep t F (Y ∪ Z) (30 * z) (37 * z) := by
  have hs := S.s_pos
  have hsz := S.hsz
  have hz := S.hz
  obtain ⟨A₁, h1, A₂, h2, h12⟩ := S.minp
  obtain ⟨T, hT, hT1⟩ := sel' S.tpos (grid_one S.tpos) (by linarith : 1 ≤ m t (A₁ ∩ A₂))
  obtain ⟨A₃, h3, h3T⟩ := S.avoid T hT1.le
  have hq : m t (A₁ ∩ A₂ ∩ A₃) ≤ s := by
    have : m t (A₁ ∩ A₂ ∩ A₃) + m t T ≤ m t (A₁ ∩ A₂) := by meas [hT, h3T] A₁ A₂ A₃ T
    linarith
  have hq0 : 0 ≤ m t (A₁ ∩ A₂ ∩ A₃) := m_nonneg _ _
  have eq1 : m t (A₂ ∩ A₃ ∩ A₁) = m t (A₁ ∩ A₂ ∩ A₃) := by meas [] A₁ A₂ A₃
  have eq2 : m t (A₁ ∩ A₃ ∩ A₂) = m t (A₁ ∩ A₂ ∩ A₃) := by meas [] A₁ A₂ A₃
  have eq3 : m t (A₂ ∩ A₁) = m t (A₁ ∩ A₂) := by meas [] A₁ A₂
  have eq4 : m t (A₃ ∩ A₁) = m t (A₁ ∩ A₃) := by meas [] A₁ A₃
  have eq5 : m t (A₃ ∩ A₂) = m t (A₂ ∩ A₃) := by meas [] A₂ A₃
  have h13 := S.pair A₁ h1 A₃ h3
  have h23 := S.pair A₂ h2 A₃ h3
  have hsum : m t (A₁ ∩ A₃) + m t (A₂ ∩ A₃) ≤ 2 + z - 2 * s + m t (A₁ ∩ A₂ ∩ A₃) := by
    have a1 := S.one h3 h1 h2 (by
      have : m t (A₃ ∩ A₁ ∩ A₂) = m t (A₁ ∩ A₂ ∩ A₃) := by meas [] A₁ A₂ A₃
      linarith)
    have a2 : m t (A₁ ∩ A₃) + m t (A₂ ∩ A₃) =
      m t (A₃ ∩ (A₁ ∪ A₂)) + m t (A₁ ∩ A₂ ∩ A₃) := by meas [] A₁ A₂ A₃
    linarith
  obtain ⟨G₁, hG₁⟩ : ∃ G, G = part A₂ A₃ A₁ := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G, G = part A₁ A₃ A₂ := ⟨_, rfl⟩
  obtain ⟨G₃, hG₃⟩ : ∃ G, G = part A₁ A₂ A₃ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ G, G = A₁ ∪ A₂ ∪ A₃ := ⟨_, rfl⟩
  obtain ⟨D₁, v1, d1, u1, o1⟩ := S.list_data (G := G₁) (U := U) h2 h3 h1 (by linarith)
    (by linarith) hG₁ (hU.trans (union_rot _ _ _).1)
  obtain ⟨D₂, v2, d2, u2, o2⟩ := S.list_data (G := G₂) (U := U) h1 h3 h2 (by linarith)
    (by linarith) hG₂ (hU.trans (union_rot _ _ _).2)
  obtain ⟨D₃, v3, d3, u3, o3⟩ := S.list_data (G := G₃) (U := U) h1 h2 h3 (by linarith)
    (by linarith) hG₃ hU
  rw [eq1, eq3, eq4] at d1 u1
  rw [eq2, eq5] at d2 u2
  have f1 : ∀ e ∈ listSet t F A₂ A₃ A₁, e ∈ F := fun e he => he.1
  have f2 : ∀ e ∈ listSet t F A₁ A₃ A₂, e ∈ F := fun e he => he.1
  have f3 : ∀ e ∈ listSet t F A₁ A₂ A₃, e ∈ F := fun e he => he.1
  have cover : ∀ x, x ∈ G₁ ∨ x ∈ G₂ ∨ x ∈ G₃ ∨ x ∉ U ∨ (x ∈ A₁ ∧ x ∈ A₂ ∧ x ∈ A₃) := by
    rw [hG₁, hG₂, hG₃, hU]; exact parts_cover A₁ A₂ A₃
  have disj := parts_disj A₁ A₂ A₃
  rw [← hG₁, ← hG₂, ← hG₃, ← hU] at disj
  have g1 := fun x => (disj x).1
  have g2 := fun x => (disj x).2.1
  have g3 := fun x => (disj x).2.2
  have o12 := S.overlap f1 f2 D₁ D₂ (P := G₁) (Q := G₂) (R := G₃) (U := U) (fun x =>
    (cover x).imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.imp_right
      fun h => o1 x h.2.1 h.2.2 h.1)
  have o13 := S.overlap f1 f3 D₁ D₃ (P := G₁) (Q := G₃) (R := G₂) (U := U) (fun x =>
    (cover x).imp_right fun h => (or_left_comm.1 h).imp_right fun h => h.imp_right
      fun h => h.imp_right fun h => o1 x h.2.1 h.2.2 h.1)
  have o23 := S.overlap f2 f3 D₂ D₃ (P := G₂) (Q := G₃) (R := G₁) (U := U) (fun x => by
    rcases cover x with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (o2 x h.1 h.2.2 h.2.1)))))
  have r1 : 1 ≤ m t G₁ := by
    have : m t A₁ ≤ m t G₁ + m t (A₁ ∩ A₂) + m t (A₁ ∩ A₃) := by
      rw [hG₁, part]; meas [] A₁ A₂ A₃
    rw [S.unif A₁ h1] at this
    linarith [S.rho_ge]
  have r2 : 1 ≤ m t G₂ := by
    have : m t A₂ ≤ m t G₂ + m t (A₁ ∩ A₂) + m t (A₂ ∩ A₃) := by
      rw [hG₂, part]; meas [] A₁ A₂ A₃
    rw [S.unif A₂ h2] at this
    linarith [S.rho_ge]
  have r3 : 1 ≤ m t G₃ := by
    have : m t A₃ ≤ m t G₃ + m t (A₁ ∩ A₃) + m t (A₂ ∩ A₃) := by
      rw [hG₃, part]; meas [] A₁ A₂ A₃
    rw [S.unif A₃ h3] at this
    linarith [S.rho_ge]
  have nn2 : ∀ {p : V → ℝ}, ∀ G, 0 ≤ integ t fun x => p x * p x * ind G x :=
    fun G => integ_nonneg fun x => mul_nonneg (mul_self_nonneg _) (ind_nonneg _ _)
  obtain ⟨w, hw⟩ : ∃ w, w = 3 + z + m t (A₁ ∩ A₂ ∩ A₃) - m t (A₁ ∩ A₂) - m t (A₁ ∩ A₃)
    - m t (A₂ ∩ A₃) := ⟨_, rfl⟩
  have u1' : (integ t fun x => pr D₁ x * ind U x) ≤ 2 + w := by linarith
  have u2' : (integ t fun x => pr D₂ x * ind U x) ≤ 2 + w := by linarith
  have u3' : (integ t fun x => pr D₃ x * ind U x) ≤ 2 + w := by linarith
  obtain ⟨X₁, a1, X₂, a2, X₃, a3, b1, b2, b3, c1, c2, c3⟩ := triangle_units S.tpos
    (pr_nonneg D₁) (pr_nonneg D₂) (pr_nonneg D₃) (pr_le_one D₁) (pr_le_one D₂) (pr_le_one D₃)
    g1 g2 g3 rfl rfl rfl (nn2 Uᶜ) (nn2 Uᶜ) (nn2 Uᶜ) (by linarith) o12 o13 o23 u1' u2' u3' r1 r2 r3
  have k1 := integ_ind_le (t := t) (pr_le_one D₁)
  have k2 := integ_ind_le (t := t) (pr_le_one D₂)
  have k3 := integ_ind_le (t := t) (pr_le_one D₃)
  have k12 := k1 X₂
  have k13 := k1 X₃
  have k21 := k2 X₁
  have k23 := k2 X₃
  have k31 := k3 X₁
  have k32 := k3 X₂
  rw [b1] at k21 k31
  rw [b2] at k12 k32
  rw [b3] at k13 k23
  have t1 : X₁ ⊆ U := fun x hx => (g1 x (a1 hx)).1
  have t2 : X₂ ⊆ U := fun x hx => (g2 x (a2 hx)).1
  have t3 : X₃ ⊆ U := fun x hx => g3 x (a3 hx)
  have d12 : ∀ x, x ∈ X₁ → x ∉ X₂ := fun x h h' => (g1 x (a1 h)).2.1 (a2 h')
  have d13 : ∀ x, x ∈ X₁ → x ∉ X₃ := fun x h h' => (g1 x (a1 h)).2.2 (a3 h')
  have d23 : ∀ x, x ∈ X₂ → x ∉ X₃ := fun x h h' => (g2 x (a2 h)).2 (a3 h')
  refine ⟨X₁, X₂, X₃, b1, b2, b3, d12, d13, d23, ?_, ?_, ?_⟩
  · exact rep_of_units (D₃.weaken f3) b1 b2 d12 t1 t2 (w := w) (by
      change 2 - (integ t fun x => pr D₃ x * ind X₁ x) - (integ t fun x => pr D₃ x * ind X₂ x) ≤ _
      linarith) u3' v3 (by linarith)
  · exact rep_of_units (D₂.weaken f2) b1 b3 d13 t1 t3 (w := w) (by
      change 2 - (integ t fun x => pr D₂ x * ind X₁ x) - (integ t fun x => pr D₂ x * ind X₃ x) ≤ _
      linarith) u2' v2 (by linarith)
  · exact rep_of_units (D₁.weaken f1) b2 b3 d23 t2 t3 (w := w) (by
      change 2 - (integ t fun x => pr D₁ x * ind X₂ x) - (integ t fun x => pr D₁ x * ind X₃ x) ≤ _
      linarith) u1' v1 (by linarith)

end Triangle

section Completion

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t : ℕ} {F : Set (Finset V)} {z s ρ : ℝ}

/-- A row with representatives nearly missing a prescribed set `Q`. -/
def RepAvoid (t : ℕ) (F : Set (Finset V)) (R Q : Finset V) (b c e₀ : ℝ) : Prop :=
  m t R = 2 ∧ ∃ D : Dist {e | e ∈ F ∧ m t (e ∩ Q) ≤ e₀}, (Ex D fun e => m t (R \ e)) ≤ b ∧
    (integ t fun x => pr D x * pr D x * ind Rᶜ x) ≤ c

/-- One of the two completed rows of a split. -/
theorem Setup.complete_half (S : Setup t F z s ρ) {A H H' P Q L : Finset V}
    (hA : A ∈ F) (hH : H ∈ F) (hH' : H' ∈ F) (hP : m t P = 1) (hQ : m t Q = 1)
    (hPQ : ∀ x, x ∈ P → x ∉ Q) (hR : Hits t F (P ∪ Q) (98 * z))
    (hPH : ∀ x, x ∈ H → x ∉ P) (hQH : ∀ x, x ∈ H' → x ∉ Q)
    (hq : m t (A ∩ H ∩ H') ≤ 1) (gQ : m t (Q \ (A ∩ H)) ≤ 129 * z)
    (gP : m t (P \ (A ∩ H')) ≤ 129 * z) (hL : L ⊆ H ∩ H') (hL1 : m t L = 1) :
    RepAvoid t F (P ∪ L) Q (12 * (230 * z)) (18 * (230 * z)) (2 * (230 * z)) := by
  have hs := S.s_pos
  have hsz := S.hsz
  have hz := S.hz
  have b1 := S.pair A hA H hH
  have b2 := S.pair A hA H' hH'
  have b3 := S.pair H hH H' hH'
  have i1 := S.one hA hH hH' hq
  have eq1 : m t (H ∩ A ∩ H') = m t (A ∩ H ∩ H') := by meas [] A H H'
  have eq2 : m t (A ∩ H' ∩ H) = m t (A ∩ H ∩ H') := by meas [] A H H'
  have eq3 : m t (H' ∩ H) = m t (H ∩ H') := by meas [] H H'
  have i2 := S.one hH hA hH' (eq1.trans_le hq)
  have hq0 : 0 ≤ m t (A ∩ H ∩ H') := m_nonneg _ _
  have k1 : m t (A ∩ H) + m t P ≤ m t (A ∩ (H ∪ H')) + m t (P \ (A ∩ H')) := by
    meas [hPH] A H H' P
  have k2 : m t (A ∩ H') + m t Q ≤ m t (A ∩ (H ∪ H')) + m t (Q \ (A ∩ H)) := by
    meas [hQH] A H H' Q
  have k3 : m t (A ∩ H ∩ H') + m t P + m t Q ≤
      m t (A ∩ (H ∪ H')) + m t (Q \ (A ∩ H)) + m t (P \ (A ∩ H')) := by
    meas [hPH, hQH, hPQ] A H H' P Q
  have k4 : m t (H ∩ H') + m t Q ≤ m t (H ∩ (A ∪ H')) + m t (Q \ (A ∩ H)) := by
    meas [hQH] A H H' Q
  have k5 : m t (A ∩ H ∩ H') + m t P ≤ m t (A ∩ H') + m t (P \ (A ∩ H')) := by
    meas [hPH] A H H' P
  rw [hP] at k1 k3 k5
  rw [hQ] at k2 k3 k4
  obtain ⟨U, hU⟩ : ∃ U, U = A ∪ H ∪ H' := ⟨_, rfl⟩
  obtain ⟨G₁, hG₁⟩ : ∃ G, G = part A H H' := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G, G = part A H' H := ⟨_, rfl⟩
  obtain ⟨G₃, hG₃⟩ : ∃ G, G = part H H' A := ⟨_, rfl⟩
  obtain ⟨D₁, v1, d1, u1, o1⟩ := S.list_data (G := G₁) (U := U) hA hH hH' (by linarith)
    (by linarith) hG₁ hU
  obtain ⟨D₂, v2, d2, u2, o2⟩ := S.list_data (G := G₂) (U := U) hA hH' hH (by linarith)
    (by linarith) hG₂ (hU.trans (union_rot _ _ _).2)
  rw [eq2, eq3] at d2 u2
  have cover := parts_cover A H H'
  rw [← hG₁, ← hG₂, ← hG₃, ← hU] at cover
  have o := S.overlap (fun e he => he.1) (fun e he => he.1) D₁ D₂ (P := G₁) (Q := G₂) (R := G₃)
    (U := U) (fun x => by
    rcases cover x with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (o1 x h.1 h.2.1 h.2.2)))))
  have o' := o.trans (integ_mul_le_left (t := t) (pr_nonneg D₁) (pr_le_one D₂) G₃)
  rw [← Ex_m t D₁ G₃] at o'
  have hPL : ∀ x, x ∈ P → x ∉ L := fun x h h' => hPH x (Finset.mem_inter.1 (hL h')).1 h
  -- bounds for each edge of the first list
  have e1 : ∀ e ∈ listSet t F A H H', m t (e ∩ Q) ≤ m t (A ∩ H) - 1 + 129 * z := by
    intro e he
    have : m t (e ∩ Q) ≤ m t (e ∩ (A ∩ H)) + m t (Q \ (A ∩ H)) := by meas [] e Q A H
    linarith [he.2.1]
  have e2 : ∀ e ∈ listSet t F A H H', m t (P \ e) ≤ 227 * z + (m t (A ∩ H) - 1) := by
    intro e he
    have h1 := hR e he.1
    have : m t ((P ∪ Q) ∩ e) + m t (P \ e) ≤ m t P + m t (e ∩ Q) := by meas [] e P Q
    linarith [e1 e he]
  have e3 : ∀ e ∈ listSet t F A H H', m t (e ∩ G₃) ≤ m t L - m t (L \ e) + (m t (H ∩ H') - 1)
      + (3 + z + m t (A ∩ H ∩ H') - m t (A ∩ H') - m t (H ∩ H')) + 129 * z + m t (P \ e) - 1 := by
    intro e he
    have h1 := S.list_union hA hH hH' he
    have h2 := S.pair e he.1 H hH
    have h3 : m t (e ∩ G₃) + m t (L \ e) + m t L ≤ m t L + m t (H ∩ H') +
        m t (e ∩ (A \ (H ∪ H'))) := by
      rw [hG₃, part]
      meas [hL] e A H H' L
    have h4 : m t (e ∩ (A \ (H ∪ H'))) + m t P + m t (e ∩ H) ≤ m t (e ∩ (A ∪ H ∪ H')) +
        m t (P \ (A ∩ H')) + m t (P \ e) + m t (e ∩ (A ∩ H)) := by
      meas [hPH] e A H H' P
    linarith [he.2.1]
  have E2 := Ex_le D₁ e2
  have E3 := Ex_mono D₁ e3
  simp only [Ex_add, Ex_sub, Ex_const] at E3
  have hrow : m t (P ∪ L) = 2 := by
    have : m t (P ∪ L) = m t P + m t L := by meas [hPL] P L
    linarith
  have hb : (Ex D₁ fun e => m t ((P ∪ L) \ e)) ≤ 12 * (230 * z) := by
    have : (Ex D₁ fun e => m t ((P ∪ L) \ e)) ≤ Ex D₁ fun e => m t (P \ e) + m t (L \ e) :=
      Ex_mono D₁ fun e _ => by meas [] P L e
    rw [Ex_add] at this
    linarith
  refine ⟨hrow, D₁.weaken (fun e he => ⟨he.1, ?_⟩), hb, ?_⟩
  · linarith [e1 e he]
  · change (integ t fun x => pr D₁ x * pr D₁ x * ind (P ∪ L)ᶜ x) ≤ _
    have h5 : (integ t fun x => pr D₁ x * pr D₁ x * ind (P ∪ L)ᶜ x) ≤
        integ t fun x => pr D₁ x * pr D₁ x * ind Uᶜ x + pr D₁ x * ind (U \ (P ∪ L)) x := by
      refine integ_mono fun x => ?_
      have a0 := pr_nonneg D₁ x
      have b1 := mul_le_of_le_one_right a0 (pr_le_one D₁ x)
      have b0 := mul_self_nonneg (pr D₁ x)
      by_cases x1 : x ∈ P ∪ L <;> by_cases x3 : x ∈ U <;>
        simp only [ind, Finset.mem_compl, Finset.mem_sdiff, x1, x3, not_true_eq_false, and_true,
          not_false_eq_true, and_false, ite_true, ite_false, mul_zero, mul_one, add_zero,
          zero_add, le_refl, b1, b0]
    rw [integ_add, ← Ex_m] at h5
    have h6 : (Ex D₁ fun e => m t (e ∩ (U \ (P ∪ L)))) ≤ Ex D₁ fun e =>
        (3 + z + m t (A ∩ H ∩ H') - m t (A ∩ H) - m t (A ∩ H') - m t (H ∩ H')) + 129 * z +
          m t ((P ∪ L) \ e) := by
      refine Ex_mono D₁ fun e he => ?_
      have h1 := S.list_union hA hH hH' he
      rw [← hU] at h1
      have h7 : m t (e ∩ (U \ (P ∪ L))) + m t (P ∪ L) ≤ m t (e ∩ U) + m t (P \ (A ∩ H')) +
          m t ((P ∪ L) \ e) := by
        have hL' : ∀ x, x ∈ L → x ∈ H := fun x hx => (Finset.mem_inter.1 (hL hx)).1
        rw [hU]
        meas [hL'] e A H H' P L
      linarith
    rw [Ex_add, Ex_const] at h6
    linarith

/-- Both completed rows of a split of a row with small errors. -/
theorem Setup.complete (S : Setup t F z s ρ) {P Q : Finset V} (hP : m t P = 1) (hQ : m t Q = 1)
    (hPQ : ∀ x, x ∈ P → x ∉ Q) (hR : Rep t F (P ∪ Q) (30 * z) (37 * z)) :
    ∃ L, m t L = 1 ∧ (∀ x, x ∈ L → x ∉ P ∪ Q) ∧
      RepAvoid t F (P ∪ L) Q (12 * (230 * z)) (18 * (230 * z)) (2 * (230 * z)) ∧
      RepAvoid t F (Q ∪ L) P (12 * (230 * z)) (18 * (230 * z)) (2 * (230 * z)) := by
  have hs := S.s_pos
  have hsz := S.hsz
  have hz := S.hz
  obtain ⟨hR2, D, hb, hc⟩ := hR
  have hit : Hits t F (P ∪ Q) (98 * z) := by
    have := S.hits (fun e he => he) D hR2 hb hc
    intro H hH
    linarith [this H hH]
  obtain ⟨H, hH, hPH⟩ := S.avoid P hP.le
  obtain ⟨H', hH', hQH⟩ := S.avoid Q hQ.le
  have hHH : m t (H ∩ H') ≤ 6 := by
    have := m_mono (t := t) (Finset.inter_subset_left : H ∩ H' ⊆ H)
    rw [S.unif H hH] at this
    linarith [S.rho_le]
  have hdis : ∀ x, x ∈ H ∩ H' → x ∉ P ∪ Q := by
    intro x hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_union, not_or]
    exact ⟨hPH x hx.1, hQH x hx.2⟩
  obtain ⟨D', hD'⟩ := exists_cond D (fun e => m t (e ∩ (H ∩ H')) ≤ 1)
    (prob_bound D hc (by linarith) hHH hdis)
  have h1 := hD' (fun e => m t ((P ∪ Q) \ e)) fun e => m_nonneg _ _
  have h2 : (Ex D' fun e => m t ((P ∪ Q) \ e)) ≤ 31 * z := by
    refine h1.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith
  obtain ⟨A, ⟨hA, hA1⟩, hAR⟩ := exists_le D' h2
  have hq : m t (A ∩ H ∩ H') ≤ 1 := by
    rw [Finset.inter_assoc]; exact hA1
  have hq' : m t (A ∩ H' ∩ H) ≤ 1 := by
    have : m t (A ∩ H' ∩ H) = m t (A ∩ H ∩ H') := by meas [] A H H'
    linarith
  have gQ : m t (Q \ (A ∩ H)) ≤ 129 * z := by
    have : m t (Q \ (A ∩ H)) + m t ((P ∪ Q) ∩ H) ≤ m t Q + m t ((P ∪ Q) \ A) := by
      meas [hPH] A H P Q
    linarith [hit H hH]
  have gP : m t (P \ (A ∩ H')) ≤ 129 * z := by
    have : m t (P \ (A ∩ H')) + m t ((P ∪ Q) ∩ H') ≤ m t P + m t ((P ∪ Q) \ A) := by
      meas [hQH] A H' P Q
    linarith [hit H' hH']
  obtain ⟨L, hL, hL1⟩ := sel' S.tpos (grid_one S.tpos)
    (by linarith [S.pair H hH H' hH'] : 1 ≤ m t (H ∩ H'))
  refine ⟨L, hL1, fun x hx => hdis x (hL hx), ?_, ?_⟩
  · exact S.complete_half hA hH hH' hP hQ hPQ hit hPH hQH hq gQ gP hL hL1
  · exact S.complete_half hA hH' hH hQ hP (fun x h h' => hPQ x h' h)
      (by rw [Finset.union_comm]; exact hit) hQH hPH hq' gP gQ
      (by rw [Finset.inter_comm]; exact hL) hL1

end Completion

section Split

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t : ℕ} {Row : Finset V → Prop} {a η : ℝ} {X Y Z I I' J J' N L L' M : Finset V}

/-- A completing unit `L` for the exchange of `I ⊆ X` with `J ⊆ Y`. -/
structure Comp (t : ℕ) (Row : Finset V → Prop) (a : ℝ) (X Y I J L : Finset V) : Prop where
  hI : I ⊆ X
  hJ : J ⊆ Y
  mI : m t I = a
  mJ : m t J = a
  mL : m t L = 1
  out : ∀ x, x ∈ L → x ∉ X ∪ Y
  r1 : Row ((X \ I) ∪ J ∪ L)
  r2 : Row (I ∪ (Y \ J) ∪ L)

theorem Comp.symm (h : Comp t Row a X Y I J L) : Comp t Row a Y X J I L where
  hI := h.hJ
  hJ := h.hI
  mI := h.mJ
  mJ := h.mI
  mL := h.mL
  out := by rw [Finset.union_comm]; exact h.out
  r1 := by rw [Finset.union_comm (Y \ J) I]; exact h.r2
  r2 := by rw [Finset.union_comm J]; exact h.r1

/-- Three disjoint units, a family of rows and completions of every split. -/
structure Sys (t : ℕ) (Row : Finset V → Prop) (a η : ℝ) (X Y Z : Finset V) : Prop where
  ht : 0 < t
  mX : m t X = 1
  mY : m t Y = 1
  mZ : m t Z = 1
  XY : ∀ x, x ∈ X → x ∉ Y
  XZ : ∀ x, x ∈ X → x ∉ Z
  YZ : ∀ x, x ∈ Y → x ∉ Z
  rXY : Row (X ∪ Y)
  rXZ : Row (X ∪ Z)
  rYZ : Row (Y ∪ Z)
  close : ∀ R R', Row R → Row R' → 1 - η ≤ m t (R ∩ R')
  cXY : ∀ I J, I ⊆ X → J ⊆ Y → m t I = a → m t J = a → ∃ L, Comp t Row a X Y I J L
  cXZ : ∀ I J, I ⊆ X → J ⊆ Z → m t I = a → m t J = a → ∃ L, Comp t Row a X Z I J L
  cYZ : ∀ I J, I ⊆ Y → J ⊆ Z → m t I = a → m t J = a → ∃ L, Comp t Row a Y Z I J L
  hη : 0 ≤ η
  ha : a ≤ 1 / 3
  haη : 170 * η < a
  ga : Grid t a
  ga2 : Grid t (a / 2)

theorem Sys.swap12 (S : Sys t Row a η X Y Z) : Sys t Row a η Y X Z where
  ht := S.ht
  mX := S.mY
  mY := S.mX
  mZ := S.mZ
  XY := fun x h h' => S.XY x h' h
  XZ := S.YZ
  YZ := S.XZ
  rXY := by rw [Finset.union_comm]; exact S.rXY
  rXZ := S.rYZ
  rYZ := S.rXZ
  close := S.close
  cXY := fun I J h1 h2 h3 h4 => (S.cXY J I h2 h1 h4 h3).imp fun _ h => h.symm
  cXZ := S.cYZ
  cYZ := S.cXZ
  hη := S.hη
  ha := S.ha
  haη := S.haη
  ga := S.ga
  ga2 := S.ga2

theorem Sys.swap23 (S : Sys t Row a η X Y Z) : Sys t Row a η X Z Y where
  ht := S.ht
  mX := S.mX
  mY := S.mZ
  mZ := S.mY
  XY := S.XZ
  XZ := S.XY
  YZ := fun x h h' => S.YZ x h' h
  rXY := S.rXZ
  rXZ := S.rXY
  rYZ := by rw [Finset.union_comm]; exact S.rYZ
  close := S.close
  cXY := S.cXZ
  cXZ := S.cXY
  cYZ := fun I J h1 h2 h3 h4 => (S.cYZ J I h2 h1 h4 h3).imp fun _ h => h.symm
  hη := S.hη
  ha := S.ha
  haη := S.haη
  ga := S.ga
  ga2 := S.ga2

theorem Sys.cmp0 (S : Sys t Row a η X Y Z) (h : Comp t Row a X Y I J L)
    (h' : Comp t Row a X Z I N M) :
    m t (J ∩ (Y \ M)) - m t (N ∩ (Z \ L)) + m t (Z \ L) - m t (L ∩ M) ≤ η ∧
      m t (L ∩ M) ≤ m t (Z \ L) := by
  have h1 := S.close _ _ h.r1 h'.r2
  have g1 : ∀ x, (x ∈ X → x ∉ Y) ∧ (x ∈ X → x ∉ Z) ∧ (x ∈ Y → x ∉ Z) :=
    fun x => ⟨S.XY x, S.XZ x, S.YZ x⟩
  have g2 : ∀ x, (x ∈ L → x ∉ X ∪ Y) ∧ (x ∈ M → x ∉ X ∪ Z) := fun x => ⟨h.out x, h'.out x⟩
  have g3 : ∀ x, (x ∈ I → x ∈ X) ∧ (x ∈ J → x ∈ Y) ∧ (x ∈ N → x ∈ Z) :=
    fun x => ⟨@h.hI x, @h.hJ x, @h'.hJ x⟩
  have k1 : m t (((X \ I) ∪ J ∪ L) ∩ (I ∪ (Z \ N) ∪ M)) + m t (J ∩ (Y \ M)) + m t (Z \ L) + m t N ≤
      m t J + m t Z + m t (N ∩ (Z \ L)) + m t (L ∩ M) := by
    meas [g1, g2, g3] X Y Z L M I J N
  have k2 : m t (L ∩ M) + m t Z ≤ m t L + m t (Z \ L) := by
    meas [g2] X Y Z L M
  rw [h.mJ, h'.mJ, S.mZ] at k1
  rw [h.mL, S.mZ] at k2
  constructor <;> linarith

/-- The symmetry between two missing functions sharing one argument. -/
theorem Sys.cmp (S : Sys t Row a η X Y Z) (h : Comp t Row a X Y I J L)
    (h' : Comp t Row a X Z I N M) :
    m t (J ∩ (Y \ M)) ≤ m t (N ∩ (Z \ L)) + η ∧ m t (N ∩ (Z \ L)) ≤ m t (J ∩ (Y \ M)) + η ∧
      m t (Z \ L) ≤ m t (Y \ M) + 2 * η ∧ m t (Y \ M) ≤ m t (Z \ L) + 2 * η := by
  obtain ⟨h1, h2⟩ := S.cmp0 h h'
  obtain ⟨h3, h4⟩ := S.swap23.cmp0 h' h
  rw [Finset.inter_comm M L] at h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem Sys.size (S : Sys t Row a η X Y Z) (h : Comp t Row a X Y I J L) :
    m t (Z \ L) ≤ a + η := by
  have h1 := S.close _ _ h.r1 S.rYZ
  have g1 : ∀ x, (x ∈ X → x ∉ Y) ∧ (x ∈ X → x ∉ Z) ∧ (x ∈ Y → x ∉ Z) :=
    fun x => ⟨S.XY x, S.XZ x, S.YZ x⟩
  have k1 : m t (((X \ I) ∪ J ∪ L) ∩ (Y ∪ Z)) + m t (Z \ L) ≤ m t J + m t Z := by
    have g2 := h.out
    meas [g1, g2] X Y Z L I J
  rw [h.mJ, S.mZ] at k1
  linarith

def Miss (t : ℕ) (Row : Finset V → Prop) (a : ℝ) (X Y Z : Finset V) (c : ℝ) : Prop :=
  ∃ I J L, Comp t Row a X Y I J L ∧ m t (Z \ L) = c

/-- `c` is the size of a missing set of one of the three functions. -/
def AnyMiss (t : ℕ) (Row : Finset V → Prop) (a : ℝ) (X Y Z : Finset V) (c : ℝ) : Prop :=
  Miss t Row a X Y Z c ∨ Miss t Row a X Z Y c ∨ Miss t Row a Y Z X c

theorem Miss.symm {c : ℝ} (h : Miss t Row a X Y Z c) : Miss t Row a Y X Z c := by
  obtain ⟨I, J, L, h, h'⟩ := h
  exact ⟨J, I, L, h.symm, h'⟩

theorem AnyMiss.swap12 {c : ℝ} (h : AnyMiss t Row a X Y Z c) : AnyMiss t Row a Y X Z c := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem AnyMiss.swap23 {c : ℝ} (h : AnyMiss t Row a X Y Z c) : AnyMiss t Row a X Z Y c := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem Sys.near2 (S : Sys t Row a η X Y Z) {c c' : ℝ} (h : Miss t Row a X Y Z c)
    (h' : Miss t Row a X Z Y c') : c ≤ c' + 4 * η := by
  obtain ⟨I, J, L, h, rfl⟩ := h
  obtain ⟨I', N, M, h', rfl⟩ := h'
  obtain ⟨M1, h1⟩ := S.cYZ J N h.hJ h'.hJ h.mJ h'.mJ
  have a1 := (S.swap12.cmp h.symm h1).2.2.1
  have a2 := (S.swap23.swap12.cmp h'.symm h1.symm).2.2.2
  linarith

theorem Sys.near1 (S : Sys t Row a η X Y Z) {c c' : ℝ} (h : Miss t Row a X Y Z c)
    (h' : Miss t Row a X Y Z c') : c ≤ c' + 6 * η := by
  obtain ⟨I', J', L', h', rfl⟩ := h'
  obtain ⟨N, hN, mN⟩ := sel' S.ht S.ga (by rw [S.mZ]; linarith [S.ha] : a ≤ m t Z)
  obtain ⟨M2, h2⟩ := S.cXZ I' N h'.hI hN h'.mI mN
  have a1 := S.near2 h ⟨I', N, M2, h2, rfl⟩
  have a2 := (S.cmp h' h2).2.2.2
  linarith

theorem Sys.near (S : Sys t Row a η X Y Z) {c c' : ℝ} (h : AnyMiss t Row a X Y Z c)
    (h' : AnyMiss t Row a X Y Z c') : c ≤ c' + 6 * η := by
  have main : ∀ {X Y Z : Finset V}, Sys t Row a η X Y Z → Miss t Row a X Y Z c →
      AnyMiss t Row a X Y Z c' → c ≤ c' + 6 * η := by
    intro X Y Z S h h'
    have := S.hη
    rcases h' with h' | h' | h'
    · exact S.near1 h h'
    · linarith [S.near2 h h']
    · linarith [S.swap12.near2 h.symm h']
  rcases h with h | h | h
  · exact main S h h'
  · exact main S.swap23 h h'.swap23
  · exact main S.swap12.swap23 h h'.swap12.swap23

/-- The two missing sets for disjoint choices of one argument. -/
theorem Sys.sum_bound (S : Sys t Row a η X Y Z) (h : Comp t Row a X Y I J L)
    (h' : Comp t Row a X Y I' J L') (hd : ∀ x, x ∈ I → x ∉ I') (hN : N ⊆ Z) (mN : m t N = a) :
    ∃ M, Comp t Row a Y Z J N M ∧
      m t (N ∩ (Z \ L)) + m t (N ∩ (Z \ L')) ≤ m t (X \ M) + 2 * η ∧
      m t (Z \ L) ≤ m t (Z \ L') + 4 * η := by
  obtain ⟨M, hM⟩ := S.cYZ J N h.hJ hN h.mJ mN
  refine ⟨M, hM, ?_⟩
  obtain ⟨-, a1, a2, -⟩ := S.swap12.cmp h.symm hM
  obtain ⟨-, b1, -, b2⟩ := S.swap12.cmp h'.symm hM
  have : m t (I ∩ (X \ M)) + m t (I' ∩ (X \ M)) ≤ m t (X \ M) := by
    meas [hd] I I' X M
  constructor <;> linarith

theorem Sys.dichotomy (S : Sys t Row a η X Y Z) (h : Comp t Row a X Y I J L)
    (hmax : ∀ c, AnyMiss t Row a X Y Z c → c ≤ m t (Z \ L)) :
    m t (Z \ L) ≤ 6 * η ∨ a - 2 * η ≤ m t (Z \ L) := by
  have ha := S.ha
  obtain ⟨I', hI', mI'⟩ := sel' S.ht S.ga (B := X \ I) (by
    have h1 := h.hI
    have : m t (X \ I) = m t X - m t I := by meas [h1] X I
    rw [this, S.mX, h.mI]; linarith)
  have hd : ∀ x, x ∈ I → x ∉ I' := fun x h1 h2 => (Finset.mem_sdiff.1 (hI' h2)).2 h1
  obtain ⟨L', h'⟩ := S.cXY I' J (hI'.trans Finset.sdiff_subset) h.hJ mI' h.mJ
  rcases le_total a (m t ((Z \ L) ∪ (Z \ L'))) with hu | hu
  · right
    obtain ⟨N, hN, mN⟩ := sel' S.ht S.ga hu
    obtain ⟨M, hM, b1, b2⟩ := S.sum_bound h h' hd
      (hN.trans (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset)) mN
    have b3 := hmax _ (Or.inr (Or.inr ⟨J, N, M, hM, rfl⟩))
    have : m t N ≤ m t (N ∩ (Z \ L)) + m t (N ∩ (Z \ L')) := by meas [hN] N Z L L'
    linarith
  · left
    obtain ⟨N, hN, hN', mN⟩ := sel S.ht (Finset.union_subset Finset.sdiff_subset
      Finset.sdiff_subset : (Z \ L) ∪ (Z \ L') ⊆ Z) S.ga hu (by rw [S.mZ]; linarith)
    obtain ⟨M, hM, b1, b2⟩ := S.sum_bound h h' hd hN' mN
    have b3 := hmax _ (Or.inr (Or.inr ⟨J, N, M, hM, rfl⟩))
    have : m t (Z \ L) + m t (Z \ L') ≤ m t (N ∩ (Z \ L)) + m t (N ∩ (Z \ L')) := by
      meas [hN] N Z L L'
    linarith

/-- Disjoint choices of one argument have nearly disjoint missing sets, in the large case. -/
theorem Sys.nearly_disjoint (S : Sys t Row a η X Y Z)
    (low : ∀ c, AnyMiss t Row a X Y Z c → a - 8 * η ≤ c) (h : Comp t Row a X Y I J L)
    (h' : Comp t Row a X Y I' J L') (hd : ∀ x, x ∈ I → x ∉ I') :
    m t ((Z \ L) ∩ (Z \ L')) ≤ 3 * η := by
  have ha := S.ha
  have haη := S.haη
  have hη := S.hη
  have hsub : (Z \ L) ∪ (Z \ L') ⊆ Z := Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset
  rcases le_total a (m t ((Z \ L) ∪ (Z \ L'))) with hu | hu
  · rcases le_total (m t ((Z \ L) ∩ (Z \ L'))) a with hw | hw
    · obtain ⟨N, hN, hN', mN⟩ := sel S.ht (Finset.inter_subset_left.trans
        Finset.subset_union_left : (Z \ L) ∩ (Z \ L') ⊆ (Z \ L) ∪ (Z \ L')) S.ga hw hu
      obtain ⟨M, hM, b1, -⟩ := S.sum_bound h h' hd (hN'.trans hsub) mN
      have b3 := S.swap12.swap23.size hM
      have : m t N + m t ((Z \ L) ∩ (Z \ L')) ≤ m t (N ∩ (Z \ L)) + m t (N ∩ (Z \ L')) := by
        meas [hN, hN'] N Z L L'
      linarith
    · obtain ⟨N, hN, mN⟩ := sel' S.ht S.ga hw
      obtain ⟨M, hM, b1, -⟩ := S.sum_bound h h' hd (hN.trans (Finset.inter_subset_left.trans
        Finset.sdiff_subset)) mN
      have b3 := S.swap12.swap23.size hM
      have : m t N + m t N ≤ m t (N ∩ (Z \ L)) + m t (N ∩ (Z \ L')) := by
        meas [hN] N Z L L'
      linarith
  · obtain ⟨N, hN, hN', mN⟩ := sel S.ht hsub S.ga hu (by rw [S.mZ]; linarith)
    obtain ⟨M, hM, b1, -⟩ := S.sum_bound h h' hd hN' mN
    have b3 := S.swap12.swap23.size hM
    have : m t (Z \ L) + m t (Z \ L') ≤ m t (N ∩ (Z \ L)) + m t (N ∩ (Z \ L')) := by
      meas [hN] N Z L L'
    have b4 := low _ (Or.inl ⟨_, _, _, h, rfl⟩)
    have b5 := low _ (Or.inl ⟨_, _, _, h', rfl⟩)
    linarith

/-- Replacing one half of an exchanged set changes the missing set little inside `N`. -/
theorem Sys.replace_half (S : Sys t Row a η X Y Z) {A K₁ K₂ B L₁ L₂ M₁ : Finset V}
    (hM₁ : Comp t Row a X Z I N M₁) (hA : A = Y \ M₁)
    (h1 : Comp t Row a X Y I (J ∪ K₁) L₁) (h2 : Comp t Row a X Y I (J ∪ K₂) L₂)
    (hB : B ∪ K₁ ⊆ Y) (mB : m t (B ∪ K₁) = a) (hAB : m t ((B ∪ K₁) ∩ A) ≤ 12 * η) :
    m t (N ∩ ((Z \ L₁) \ (Z \ L₂))) ≤ 18 * η := by
  have ha := S.ha
  have haη := S.haη
  have hη := S.hη
  subst hA
  obtain ⟨W, hW⟩ := S.cXY I (B ∪ K₁) h1.hI hB h1.mI mB
  have w1 := (S.cmp hW hM₁).2.1
  have s2 := S.size h2
  have sW := S.size hW
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = N ∩ ((Z \ L₁) \ (Z \ L₂)) := ⟨_, rfl⟩
  have hNZ := hM₁.hJ
  have hN₀Z : N₀ ⊆ Z := by rw [hN₀]; exact Finset.inter_subset_left.trans hNZ
  have key : ∃ T, T ⊆ Z ∧ m t T = a ∧ N₀ ⊆ T ∧ T ⊆ Z \ (Z \ L₂) ∧
      m t (T ∩ (Z \ W)) ≤ 15 * η := by
    have mN₀ : m t N₀ ≤ a := by
      rw [← hM₁.mJ, hN₀]; exact m_mono Finset.inter_subset_left
    have sub1 : N₀ ⊆ (Z \ ((Z \ L₂) ∪ (Z \ W))) ∪ N₀ := Finset.subset_union_right
    have sub2 : (Z \ ((Z \ L₂) ∪ (Z \ W))) ∪ N₀ ⊆ Z \ (Z \ L₂) := by
      intro x
      rw [hN₀]
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rcases le_total a (m t ((Z \ ((Z \ L₂) ∪ (Z \ W))) ∪ N₀)) with hu | hu
    · obtain ⟨T, t1, t2, t3⟩ := sel S.ht sub1 S.ga mN₀ hu
      refine ⟨T, (t2.trans sub2).trans Finset.sdiff_subset, t3, t1, t2.trans sub2, ?_⟩
      have : m t (T ∩ (Z \ W)) ≤ m t (N ∩ (Z \ W)) := by
        refine m_mono fun x hx => ?_
        have := t2 (Finset.mem_inter.1 hx).1
        rw [hN₀] at this
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at this hx ⊢
        tauto
      linarith
    · obtain ⟨T, t1, t2, t3⟩ := sel S.ht sub2 S.ga hu (by
        have : m t (Z \ (Z \ L₂)) = m t Z - m t (Z \ L₂) := by meas [] Z L₂
        rw [this, S.mZ]; linarith)
      refine ⟨T, t2.trans Finset.sdiff_subset, t3, sub1.trans t1, t2, ?_⟩
      have k1 : m t (T ∩ (Z \ W)) + m t Z ≤ m t (N ∩ (Z \ W)) + m t T + m t (Z \ L₂) +
          m t (Z \ W) := by
        have hh : N₀ ⊆ N := by rw [hN₀]; exact Finset.inter_subset_left
        have t1' : ∀ x, x ∈ Z → x ∈ L₂ → x ∈ W → x ∈ T := by
          intro x a1 a2 a3
          refine t1 ?_
          simp only [Finset.mem_union, Finset.mem_sdiff]
          tauto
        meas [t1'] Z T L₂ W N
      rw [S.mZ, t3] at k1
      linarith
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := key
  obtain ⟨M', hM'⟩ := S.cXZ I T h1.hI t1 h1.mI t2
  have c1 := (S.cmp h1 hM').2.1
  have c2 := (S.cmp h2 hM').1
  have c3 := (S.cmp hW hM').1
  have c4 : m t (T ∩ (Z \ L₂)) = 0 := by
    rw [← m_empty (V := V) t]
    congr 1
    ext x
    have := @t4 x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false] at this ⊢
    tauto
  have c5 : m t N₀ ≤ m t (T ∩ (Z \ L₁)) := by
    refine m_mono fun x hx => Finset.mem_inter.2 ⟨t3 hx, ?_⟩
    rw [hN₀] at hx
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).1
  have c6 : m t ((J ∪ K₁) ∩ (Y \ M')) ≤ m t ((J ∪ K₂) ∩ (Y \ M')) + m t ((B ∪ K₁) ∩ (Y \ M')) := by
    meas [] J K₁ K₂ B Y M'
  rw [← hN₀]
  linarith

end Split

section SplitMain

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t : ℕ} {Row : Finset V → Prop} {a η : ℝ} {X Y Z I J N L : Finset V}

/-- Two disjoint `a`-sets nearly containing two nearly disjoint sets of size about `a`. -/
theorem exists_JK (ht : 0 < t) (ga : Grid t a) (ha : a ≤ 1 / 3) (hη : 0 ≤ η) {A₁ A₂ : Finset V}
    (mY : m t Y = 1) (h1 : A₁ ⊆ Y) (h2 : A₂ ⊆ Y) (l1 : a - 8 * η ≤ m t A₁) (l2 : a - 8 * η ≤ m t A₂)
    (u1 : m t A₁ ≤ a + η) (u2 : m t A₂ ≤ a + η) (h12 : m t (A₁ ∩ A₂) ≤ 3 * η) :
    ∃ J K, J ⊆ Y ∧ K ⊆ Y ∧ m t J = a ∧ m t K = a ∧ (∀ x, x ∈ J → x ∉ K) ∧
      m t (J \ A₁) ≤ 11 * η ∧ m t (K \ A₂) ≤ 11 * η ∧ m t (A₁ \ J) ≤ 12 * η ∧
      m t (A₂ \ K) ≤ 12 * η := by
  have e1 : m t (A₁ \ A₂) = m t A₁ - m t (A₁ ∩ A₂) := by meas [] A₁ A₂
  have e2 : m t (A₂ \ A₁) = m t A₂ - m t (A₁ ∩ A₂) := by meas [] A₁ A₂
  obtain ⟨J₀, a1, a2⟩ := sel' ht (ga.min (grid_m t (A₁ \ A₂))) (min_le_right a (m t (A₁ \ A₂)))
  obtain ⟨K₀, b1, b2⟩ := sel' ht (ga.min (grid_m t (A₂ \ A₁))) (min_le_right a (m t (A₂ \ A₁)))
  have a3 : a - 11 * η ≤ m t J₀ := by rw [a2]; exact le_min (by linarith) (by linarith)
  have b3 : a - 11 * η ≤ m t K₀ := by rw [b2]; exact le_min (by linarith) (by linarith)
  have a4 : m t J₀ ≤ a := by rw [a2]; exact min_le_left _ _
  have b4 : m t K₀ ≤ a := by rw [b2]; exact min_le_left _ _
  have s1 : J₀ ⊆ Y \ K₀ := by
    intro x hx
    have h3 := Finset.mem_sdiff.1 (a1 hx)
    exact Finset.mem_sdiff.2 ⟨h1 h3.1, fun h => (Finset.mem_sdiff.1 (b1 h)).2 h3.1⟩
  obtain ⟨J, j1, j2, j3⟩ := sel ht s1 ga a4 (by
    have : m t Y ≤ m t (Y \ K₀) + m t K₀ := by meas [] Y K₀
    linarith)
  have s2 : K₀ ⊆ Y \ J := by
    intro x hx
    exact Finset.mem_sdiff.2 ⟨h2 (Finset.mem_sdiff.1 (b1 hx)).1,
      fun h => (Finset.mem_sdiff.1 (j2 h)).2 hx⟩
  obtain ⟨K, k1, k2, k3⟩ := sel ht s2 ga b4 (by
    have : m t Y ≤ m t (Y \ J) + m t J := by meas [] Y J
    linarith)
  have a5 : J₀ ⊆ A₁ := a1.trans Finset.sdiff_subset
  have b5 : K₀ ⊆ A₂ := b1.trans Finset.sdiff_subset
  refine ⟨J, K, j2.trans Finset.sdiff_subset, k2.trans Finset.sdiff_subset, j3, k3,
    fun x h h' => (Finset.mem_sdiff.1 (k2 h')).2 h, ?_, ?_, ?_, ?_⟩
  · have : m t (J \ A₁) + m t J₀ ≤ m t J := by meas [j1, a5] J J₀ A₁
    linarith
  · have : m t (K \ A₂) + m t K₀ ≤ m t K := by meas [k1, b5] K K₀ A₂
    linarith
  · have : m t (A₁ \ J) + m t J₀ ≤ m t A₁ := by meas [j1, a5] J J₀ A₁
    linarith
  · have : m t (A₂ \ K) + m t K₀ ≤ m t A₂ := by meas [k1, b5] K K₀ A₂
    linarith

theorem halves (ht : 0 < t) (ga : Grid t (a / 2)) {J : Finset V} (hJ : m t J = a) (h0 : 0 ≤ a) :
    ∃ J₁ J₂, J₁ ⊆ J ∧ J₂ ⊆ J ∧ m t J₁ = a / 2 ∧ m t J₂ = a / 2 ∧ ∀ x, x ∈ J₁ → x ∉ J₂ := by
  obtain ⟨J₁, h1, h2⟩ := sel' ht ga (by linarith : a / 2 ≤ m t J)
  refine ⟨J₁, J \ J₁, h1, Finset.sdiff_subset, h2, ?_, fun x h h' => (Finset.mem_sdiff.1 h').2 h⟩
  have : m t (J \ J₁) = m t J - m t J₁ := by meas [h1] J J₁
  linarith

/-- The large case is impossible. -/
theorem Sys.not_large (S : Sys t Row a η X Y Z)
    (low : ∀ c, AnyMiss t Row a X Y Z c → a - 8 * η ≤ c) : False := by
  have ht := S.ht
  have ha := S.ha
  have haη := S.haη
  have hη := S.hη
  obtain ⟨I₁, i1, i2⟩ := sel' ht S.ga (by rw [S.mX]; linarith : a ≤ m t X)
  obtain ⟨I₂, i3, i4⟩ := sel' ht S.ga (B := X \ I₁) (by
    have : m t (X \ I₁) = m t X - m t I₁ := by meas [i1] X I₁
    rw [this, S.mX, i2]; linarith)
  have hI : ∀ x, x ∈ I₁ → x ∉ I₂ := fun x h h' => (Finset.mem_sdiff.1 (i3 h')).2 h
  replace i3 := i3.trans Finset.sdiff_subset
  obtain ⟨N, n1, n2⟩ := sel' ht S.ga (by rw [S.mZ]; linarith : a ≤ m t Z)
  obtain ⟨M₁, m1⟩ := S.cXZ I₁ N i1 n1 i2 n2
  obtain ⟨M₂, m2⟩ := S.cXZ I₂ N i3 n1 i4 n2
  have low' : ∀ c, AnyMiss t Row a X Z Y c → a - 8 * η ≤ c := fun c h => low c h.swap23
  have low'' : ∀ c, AnyMiss t Row a Y X Z c → a - 8 * η ≤ c := fun c h => low c h.swap12
  obtain ⟨J, K, j1, k1, j2, k2, hJK, c1, c2, c3, c4⟩ := exists_JK ht S.ga ha hη S.mY
    (Finset.sdiff_subset : Y \ M₁ ⊆ Y) (Finset.sdiff_subset : Y \ M₂ ⊆ Y)
    (low _ (Or.inr (Or.inl ⟨_, _, _, m1, rfl⟩))) (low _ (Or.inr (Or.inl ⟨_, _, _, m2, rfl⟩)))
    (S.swap23.size m1) (S.swap23.size m2) (S.swap23.nearly_disjoint low' m1 m2 hI)
  obtain ⟨J₁, J₂, p1, p2, p3, p4, p5⟩ := halves ht S.ga2 j2 (by linarith)
  obtain ⟨K₁, K₂, q1, q2, q3, q4, q5⟩ := halves ht S.ga2 k2 (by linarith)
  obtain ⟨B, b1, b2⟩ := sel' ht S.ga2 (B := Y \ (J ∪ K)) (by
    have : m t Y ≤ m t (Y \ (J ∪ K)) + m t J + m t K := by meas [] Y J K
    linarith [S.mY])
  have b3 : ∀ x, x ∈ B → x ∈ Y ∧ x ∉ J ∧ x ∉ K := by
    intro x hx
    have := b1 hx
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at this
    exact this
  have mu : ∀ {P Q : Finset V}, m t P = a / 2 → m t Q = a / 2 → (∀ x, x ∈ P → x ∉ Q) →
      m t (P ∪ Q) = a := by
    intro P Q h1 h2 h3
    have : m t (P ∪ Q) = m t P + m t Q := by meas [h3] P Q
    linarith
  have djk : ∀ {P Q : Finset V}, P ⊆ J → Q ⊆ K → ∀ x, x ∈ P → x ∉ Q :=
    fun h1 h2 x h h' => hJK x (h1 h) (h2 h')
  have m11 := mu p3 q3 (djk p1 q1)
  have m12 := mu p3 q4 (djk p1 q2)
  have m21 := mu p4 q3 (djk p2 q1)
  have m22 := mu p4 q4 (djk p2 q2)
  have y1 := p1.trans j1
  have y2 := p2.trans j1
  have y3 := q1.trans k1
  have y4 := q2.trans k1
  have hBY : B ⊆ Y := fun x hx => (b3 x hx).1
  obtain ⟨U₁₁, u11⟩ := S.cXY I₁ (J₁ ∪ K₁) i1 (Finset.union_subset y1 y3) i2 m11
  obtain ⟨U₁₂, u12⟩ := S.cXY I₁ (J₁ ∪ K₂) i1 (Finset.union_subset y1 y4) i2 m12
  obtain ⟨V₁₁, v11⟩ := S.cXY I₂ (J₁ ∪ K₁) i3 (Finset.union_subset y1 y3) i4 m11
  obtain ⟨V₁₂, v12⟩ := S.cXY I₂ (J₁ ∪ K₂) i3 (Finset.union_subset y1 y4) i4 m12
  obtain ⟨V₂₂, v22⟩ := S.cXY I₂ (J₂ ∪ K₂) i3 (Finset.union_subset y2 y4) i4 m22
  -- lower bounds inside `N`
  have lower : ∀ {P Q A C : Finset V}, P ⊆ C → m t P = a / 2 → m t (C \ A) ≤ 11 * η →
      a / 2 - 11 * η ≤ m t ((P ∪ Q) ∩ A) := by
    intro P Q A C h1 h2 h3
    have : m t P ≤ m t ((P ∪ Q) ∩ A) + m t (C \ A) := by meas [h1] P Q A C
    linarith
  have l1 := (S.cmp u11 m1).1
  have l2 := (S.cmp v11 m2).1
  have l3 := (S.cmp v12 m2).1
  have l1' := lower (Q := K₁) p1 p3 c1
  have l2' := lower (Q := J₁) q1 q3 c2
  have l3' := lower (Q := J₁) q2 q4 c2
  rw [Finset.union_comm] at l2' l3'
  -- replacements
  have r1 := S.replace_half (J := J₁) (B := B) m1 rfl u11 u12 (Finset.union_subset hBY y3)
    (mu b2 q3 fun x h h' => (b3 x h).2.2 (q1 h')) (by
      refine (m_mono fun x hx => ?_).trans c3
      rw [Finset.mem_inter, Finset.mem_union] at hx
      refine Finset.mem_sdiff.2 ⟨hx.2, fun h => ?_⟩
      rcases hx.1 with h' | h'
      · exact (b3 x h').2.1 h
      · exact hJK x h (q1 h'))
  have v12' : Comp t Row a X Y I₂ (K₂ ∪ J₁) V₁₂ := by rw [Finset.union_comm]; exact v12
  have v22' : Comp t Row a X Y I₂ (K₂ ∪ J₂) V₂₂ := by rw [Finset.union_comm]; exact v22
  have r2 := S.replace_half (J := K₂) (B := B) m2 rfl v12' v22' (Finset.union_subset hBY y1)
    (mu b2 p3 fun x h h' => (b3 x h).2.1 (p1 h')) (by
      refine (m_mono fun x hx => ?_).trans c4
      rw [Finset.mem_inter, Finset.mem_union] at hx
      refine Finset.mem_sdiff.2 ⟨hx.2, fun h => ?_⟩
      rcases hx.1 with h' | h'
      · exact (b3 x h').2.2 h
      · exact hJK x (p1 h') h)
  have d1 := S.nearly_disjoint low u11 v11 hI
  have d2 := S.nearly_disjoint low u12 v12 hI
  have d3 := S.swap12.nearly_disjoint low'' v11.symm v22.symm (by
    intro x h h'
    rw [Finset.mem_union] at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact p5 x h h'
    · exact hJK x (p1 h) (q2 h')
    · exact hJK x (p2 h') (q1 h)
    · exact q5 x h h')
  have final : ∀ D₁ D₂ D₃ D₄ D₅ : Finset V, m t (N ∩ D₁) + m t (N ∩ D₃) + m t (N ∩ D₄) ≤ m t N +
      m t (D₁ ∩ D₃) + (m t (N ∩ (D₁ \ D₂)) + m t (D₂ ∩ D₄)) +
        (m t (N ∩ (D₄ \ D₅)) + m t (D₃ ∩ D₅)) := by
    intro D₁ D₂ D₃ D₄ D₅
    meas [] N D₁ D₂ D₃ D₄ D₅
  have := final (Z \ U₁₁) (Z \ U₁₂) (Z \ V₁₁) (Z \ V₁₂) (Z \ V₂₂)
  linarith

/-- The split lemma: every completion is within `6η` of the third unit. -/
theorem Sys.split (S : Sys t Row a η X Y Z) (h : Comp t Row a X Y I J L) :
    m t (Z \ L) ≤ 6 * η := by
  have hη := S.hη
  have hfin : {c | AnyMiss t Row a X Y Z c}.Finite := by
    refine (Set.finite_range fun D : Finset V => m t D).subset ?_
    rintro c (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> exact ⟨_, h⟩
  obtain ⟨c, hc, hmax⟩ := Set.exists_max_image _ id hfin ⟨_, Or.inl ⟨_, _, _, h, rfl⟩⟩
  have main : c ≤ 6 * η ∨ a - 2 * η ≤ c := by
    rcases hc with ⟨_, _, _, h, h'⟩ | ⟨_, _, _, h, h'⟩ | ⟨_, _, _, h, h'⟩
    · rw [← h']
      exact S.dichotomy h fun d hd => h'.symm ▸ hmax d hd
    · rw [← h']
      exact S.swap23.dichotomy h fun d hd => h'.symm ▸ hmax d hd.swap23
    · rw [← h']
      exact S.swap12.swap23.dichotomy h fun d hd => h'.symm ▸ hmax d hd.swap23.swap12
  rcases main with h1 | h1
  · exact (hmax _ (Or.inl ⟨_, _, _, h, rfl⟩)).trans h1
  · refine (S.not_large fun d hd => ?_).elim
    linarith [S.near hc hd]

end SplitMain

section FourEdges

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {t : ℕ} {F : Set (Finset V)} {z s ρ a : ℝ}

/-- The rows used in the split lemma. -/
def RowSet (t : ℕ) (F : Set (Finset V)) (z : ℝ) (R : Finset V) : Prop :=
  Rep t F R (12 * (230 * z)) (18 * (230 * z))

theorem RepAvoid.toRep {R Q : Finset V} {b c e : ℝ} (h : RepAvoid t F R Q b c e) :
    Rep t F R b c := by
  obtain ⟨h1, D, h2, h3⟩ := h
  exact ⟨h1, D.weaken fun e he => he.1, h2, h3⟩

theorem Setup.rowSet_of_start (S : Setup t F z s ρ) {R : Finset V}
    (h : Rep t F R (30 * z) (37 * z)) : RowSet t F z R := by
  obtain ⟨h1, D, h2, h3⟩ := h
  have := S.s_pos
  have := S.hsz
  exact ⟨h1, D, by linarith, by linarith⟩

theorem Setup.rowSet_hits (S : Setup t F z s ρ) {R : Finset V} (h : RowSet t F z R) :
    Hits t F R (43 * (230 * z)) := by
  obtain ⟨h1, D, h2, h3⟩ := h
  have := S.s_pos
  have := S.hsz
  intro H hH
  linarith [S.hits (fun e he => he) D h1 h2 h3 H hH]

theorem Setup.rowSet_close (S : Setup t F z s ρ) {R R' : Finset V} (h : RowSet t F z R)
    (h' : RowSet t F z R') : 1 - 350 * (230 * z) ≤ m t (R ∩ R') := by
  have q1 := S.rowSet_hits h
  have q2 := S.rowSet_hits h'
  obtain ⟨h1, D, h2, h3⟩ := h
  have hs := S.s_pos
  have hsz := S.hsz
  have hz := S.hz
  have := S.compare (fun e he => he) D h1 h'.1 h2 h3 (by linarith) q1 q2 (by linarith)
    (by linarith) (by linarith)
  norm_num at this
  linarith

/-- Completing one exchange, with the representatives needed later. -/
theorem Setup.mkComp (S : Setup t F z s ρ) {X Y I J : Finset V} (mX : m t X = 1) (mY : m t Y = 1)
    (XY : ∀ x, x ∈ X → x ∉ Y) (hR : Rep t F (X ∪ Y) (30 * z) (37 * z)) (hI : I ⊆ X) (hJ : J ⊆ Y)
    (mI : m t I = a) (mJ : m t J = a) :
    ∃ L, Comp t (RowSet t F z) a X Y I J L ∧ RepAvoid t F ((X \ I) ∪ J ∪ L) (I ∪ (Y \ J))
      (12 * (230 * z)) (18 * (230 * z)) (2 * (230 * z)) := by
  have hu : X ∪ Y = ((X \ I) ∪ J) ∪ (I ∪ (Y \ J)) := by
    ext x
    have h1 := @hI x
    have h2 := @hJ x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have m1 : m t ((X \ I) ∪ J) = 1 := by
    have : m t ((X \ I) ∪ J) + m t I = m t X + m t J := by meas [hI, hJ, XY] X Y I J
    linarith
  have m2 : m t (I ∪ (Y \ J)) = 1 := by
    have : m t (I ∪ (Y \ J)) + m t J = m t Y + m t I := by meas [hI, hJ, XY] X Y I J
    linarith
  have hd : ∀ x, x ∈ (X \ I) ∪ J → x ∉ I ∪ (Y \ J) := by
    intro x
    have h1 := @hI x
    have h2 := @hJ x
    have h3 := XY x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [hu] at hR
  obtain ⟨L, h1, h2, h3, h4⟩ := S.complete m1 m2 hd hR
  exact ⟨L, ⟨hI, hJ, mI, mJ, h1, by rw [hu]; exact h2, h3.toRep, h4.toRep⟩, h3⟩

/-- Every edge meets the complement in `X ∪ Y ∪ Z` of a hole. -/
theorem Setup.hole (S : Setup t F z s ρ) {X Y Z I J : Finset V}
    (hS : Sys t (RowSet t F z) a (350 * (230 * z)) X Y Z) (hI : I ⊆ X) (hJ : J ⊆ Y)
    (mI : m t I = a) (mJ : m t J = a) {H : Finset V} (hH : H ∈ F) :
    1 - (43 * (230 * z) + 6 * (350 * (230 * z))) ≤ m t (((X \ I) ∪ J ∪ Z) ∩ H) := by
  obtain ⟨L, hL⟩ := hS.cXY I J hI hJ mI mJ
  have h1 := hS.split hL
  have h2 := S.rowSet_hits hL.r1 H hH
  have k1 : m t (((X \ I) ∪ J ∪ L) ∩ H) ≤ m t (((X \ I) ∪ J ∪ Z) ∩ H) + m t (L \ Z) := by
    meas [] X I J L Z H
  have k2 : m t (L \ Z) + m t Z = m t L + m t (Z \ L) := by meas [] L Z
  rw [hL.mL, hS.mZ] at k2
  linarith

theorem exists_heavy (ht : 0 < t) (ga : Grid t a) {Q B : Finset V} {γ : ℝ} (hγ : 0 ≤ γ)
    (h1 : a - γ ≤ m t (B ∩ Q)) (h2 : a ≤ m t Q) :
    ∃ A ⊆ Q, m t A = a ∧ a - γ ≤ m t (B ∩ A) := by
  rcases le_total (m t (B ∩ Q)) a with h | h
  · obtain ⟨A, a1, a2, a3⟩ := sel ht (Finset.inter_subset_right : B ∩ Q ⊆ Q) ga h h2
    refine ⟨A, a2, a3, h1.trans (m_mono fun x hx => ?_)⟩
    exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, a1 hx⟩
  · obtain ⟨A, a1, a2⟩ := sel' ht ga h
    refine ⟨A, a1.trans Finset.inter_subset_right, a2, ?_⟩
    have : m t A ≤ m t (B ∩ A) := m_mono fun x hx =>
      Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (a1 hx)).1, hx⟩
    linarith

/-- Choosing two representatives with small total error. -/
theorem choose_two {G G' : Set (Finset V)} (D : Dist G) (D' : Dist G') {R R' K : Finset V}
    {b c : ℝ} (h1 : (Ex D fun e => m t (R \ e)) ≤ b) (h2 : (Ex D' fun e => m t (R' \ e)) ≤ b)
    (h3 : (integ t fun x => pr D x * pr D x * ind Rᶜ x) ≤ c)
    (h4 : (integ t fun x => pr D' x * pr D' x * ind R'ᶜ x) ≤ c) :
    ∃ e ∈ G, ∃ e' ∈ G', m t (R \ e) + m t (R' \ e') + 3 * m t (e ∩ e' ∩ (K ∪ R ∪ R')ᶜ) ≤
      2 * b + 3 * c := by
  have h5 : (integ t fun x => pr D x * pr D' x * ind (K ∪ R ∪ R')ᶜ x) ≤ c := by
    have : (integ t fun x => pr D x * pr D' x * ind (K ∪ R ∪ R')ᶜ x) ≤
        integ t fun x => 1 / 2 * (pr D x * pr D x * ind Rᶜ x) +
          1 / 2 * (pr D' x * pr D' x * ind R'ᶜ x) := by
      refine integ_mono fun x => ?_
      have a1 := mul_nonneg (mul_self_nonneg (pr D x)) (ind_nonneg Rᶜ x)
      have a2 := mul_nonneg (mul_self_nonneg (pr D' x)) (ind_nonneg R'ᶜ x)
      by_cases hx : x ∈ (K ∪ R ∪ R')ᶜ
      · have hx1 : x ∈ Rᶜ := by
          simp only [Finset.mem_compl, Finset.mem_union, not_or] at hx ⊢; exact hx.1.2
        have hx2 : x ∈ R'ᶜ := by
          simp only [Finset.mem_compl, Finset.mem_union, not_or] at hx ⊢; exact hx.2
        simp only [ind, hx, hx1, hx2, ite_true, mul_one]
        nlinarith [sq_nonneg (pr D x - pr D' x)]
      · have e : ind (K ∪ R ∪ R')ᶜ x = 0 := by simp only [ind, hx, ite_false]
        rw [e]; linarith
    rw [integ_add, integ_mul, integ_mul] at this
    linarith
  have h6 : (Ex D fun e => Ex D' fun e' =>
      m t (R \ e) + m t (R' \ e') + 3 * m t (e ∩ e' ∩ (K ∪ R ∪ R')ᶜ)) ≤ 2 * b + 3 * c := by
    simp only [Ex_add, Ex_const, Ex_mul]
    rw [Ex_Ex_m]
    linarith
  obtain ⟨e, he, h7⟩ := exists_le D h6
  obtain ⟨e', he', h8⟩ := exists_le D' h7
  exact ⟨e, he, e', he', h8⟩

set_option maxHeartbeats 2000000 in
-- Many pointwise case splits occur in this single counting argument.
/-- The normalized data are contradictory. -/
theorem Setup.false (S : Setup t F z s ρ) : False := by
  have ht := S.tpos
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hs := S.s_pos
  have hsz := S.hsz
  have hz := S.hz
  obtain ⟨X, Y, Z, mX, mY, mZ, XY, XZ, YZ, rXY, rXZ, rYZ⟩ := S.start
  -- the exchange size
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((2 * (t / 8) : ℕ) : ℝ) / t := ⟨_, rfl⟩
  have a1 : a ≤ 1 / 4 := by
    rw [ha, div_le_iff₀ ht']
    have : 4 * (2 * (t / 8)) ≤ t := by omega
    have : (4 * (2 * (t / 8) : ℕ) : ℝ) ≤ t := by exact_mod_cast this
    linarith
  have a2 : 1 / 4 - z ≤ a := by
    have h1 : t ≤ 4 * (2 * (t / 8)) + 7 := by omega
    have h2 : (t : ℝ) ≤ 4 * (2 * (t / 8) : ℕ) + 7 := by exact_mod_cast h1
    have h3 := div_le_div_of_nonneg_right h2 ht'.le
    rw [div_self ht'.ne', add_div, mul_div_assoc, ← ha] at h3
    have h4 : (7 : ℝ) / t = 7 * (1 / t) := by ring
    linarith [S.inv_t]
  have hS : Sys t (RowSet t F z) a (350 * (230 * z)) X Y Z :=
    { ht := ht, mX := mX, mY := mY, mZ := mZ, XY := XY, XZ := XZ, YZ := YZ
      rXY := S.rowSet_of_start rXY, rXZ := S.rowSet_of_start rXZ, rYZ := S.rowSet_of_start rYZ
      close := fun _ _ h h' => S.rowSet_close h h'
      cXY := fun _ _ h1 h2 h3 h4 => (S.mkComp mX mY XY rXY h1 h2 h3 h4).imp fun _ h => h.1
      cXZ := fun _ _ h1 h2 h3 h4 => (S.mkComp mX mZ XZ rXZ h1 h2 h3 h4).imp fun _ h => h.1
      cYZ := fun _ _ h1 h2 h3 h4 => (S.mkComp mY mZ YZ rYZ h1 h2 h3 h4).imp fun _ h => h.1
      hη := by linarith, ha := by linarith, haη := by linarith
      ga := ⟨_, ha⟩, ga2 := ⟨t / 8, by rw [ha]; push_cast; ring⟩ }
  obtain ⟨W, hW, mW⟩ := sel' ht hS.ga (by linarith : a ≤ m t X)
  obtain ⟨J, hJ, mJ⟩ := sel' ht hS.ga (by linarith : a ≤ m t Y)
  obtain ⟨N, hN, mN⟩ := sel' ht hS.ga (by linarith : a ≤ m t Z)
  obtain ⟨L, hL, mR, D₂, hb2, hc2⟩ := S.mkComp mX mY XY rXY hW hJ mW mJ
  obtain ⟨M, hM, mR', D₃, hb3, hc3⟩ := S.mkComp mX mZ XZ rXZ hW hN mW mN
  have sL := hS.split hL
  have sM := hS.swap23.split hM
  obtain ⟨E₁, hE₁, hE₁X⟩ := S.avoid X mX.le
  have hitXY := S.rowSet_hits (S.rowSet_of_start rXY)
  have hitXZ := S.rowSet_hits (S.rowSet_of_start rXZ)
  have hitYZ := S.rowSet_hits (S.rowSet_of_start rYZ)
  obtain ⟨K, hK⟩ : ∃ K, K = X ∪ Y ∪ Z := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (X \ W) ∪ J ∪ L := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = (X \ W) ∪ N ∪ M := ⟨_, rfl⟩
  rw [← hR] at hb2 hc2 mR
  rw [← hR'] at hb3 hc3 mR'
  obtain ⟨E₂, ⟨hE₂, t2⟩, E₃, ⟨hE₃, t3⟩, tot⟩ := choose_two (K := K) D₂ D₃ hb2 hb3 hc2 hc3
  have pos1 := m_nonneg t (R \ E₂)
  have pos2 := m_nonneg t (R' \ E₃)
  have pos3 := m_nonneg t (E₂ ∩ E₃ ∩ (K ∪ R ∪ R')ᶜ)
  have eL : m t (L \ Z) + m t Z = m t L + m t (Z \ L) := by meas [] L Z
  have eM : m t (M \ Y) + m t Y = m t M + m t (Y \ M) := by meas [] M Y
  rw [hL.mL, mZ] at eL
  rw [hM.mL, mY] at eM
  have out : m t ((E₂ ∩ E₃) \ K) ≤ m t (E₂ ∩ E₃ ∩ (K ∪ R ∪ R')ᶜ) + m t (L \ Z) + m t (M \ Y) := by
    have g : ∀ x, (x ∈ R → x ∈ K ∨ x ∈ L) ∧ (x ∈ R' → x ∈ K ∨ x ∈ M) ∧ (x ∈ Y → x ∈ K) ∧
        (x ∈ Z → x ∈ K) := by
      intro x
      have h1 := @hW x
      have h2 := @hJ x
      have h3 := @hN x
      simp only [hR, hR', hK, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hsub : (E₂ ∩ E₃) \ K ⊆ (E₂ ∩ E₃ ∩ (K ∪ R ∪ R')ᶜ ∪ (L \ Z)) ∪ (M \ Y) := by
      intro x hx
      obtain ⟨g1, g2, g3, g4⟩ := g x
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]
      by_cases h1 : x ∈ R
      · exact Or.inl (Or.inr ⟨(g1 h1).resolve_left hx2, fun h => hx2 (g4 h)⟩)
      · by_cases h2 : x ∈ R'
        · exact Or.inr ⟨(g2 h2).resolve_left hx2, fun h => hx2 (g3 h)⟩
        · refine Or.inl (Or.inl ⟨Finset.mem_inter.1 hx1, ?_⟩)
          rintro ((h | h) | h)
          · exact hx2 h
          · exact h1 h
          · exact h2 h
    refine (m_mono hsub).trans ((m_union_le _ _ _).trans ?_)
    linarith [m_union_le t (E₂ ∩ E₃ ∩ (K ∪ R ∪ R')ᶜ) (L \ Z)]
  -- the fourth edge
  have hT : m t ((E₁ ∩ E₂ ∩ E₃) ∪ (W ∪ J ∪ N)) ≤ m t W + m t J + m t N +
      m t (E₂ ∩ (W ∪ (Y \ J))) + m t (E₃ ∩ (W ∪ (Z \ N))) + m t ((E₂ ∩ E₃) \ K) := by
    have hsub : (E₁ ∩ E₂ ∩ E₃) ∪ (W ∪ J ∪ N) ⊆ ((W ∪ J) ∪ N) ∪
        ((E₂ ∩ (W ∪ (Y \ J))) ∪ ((E₃ ∩ (W ∪ (Z \ N))) ∪ ((E₂ ∩ E₃) \ K))) := by
      intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · simp only [Finset.mem_inter] at hx
        obtain ⟨⟨h1, h2⟩, h3⟩ := hx
        have h4 := hE₁X x h1
        simp only [hK, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, h2, h3, h4,
          true_and, false_or]
        by_cases a1 : x ∈ J <;> by_cases a2 : x ∈ N <;> by_cases a3 : x ∈ Y <;>
          by_cases a4 : x ∈ Z <;> simp [a1, a2, a3, a4]
      · exact Finset.mem_union_left _ hx
    refine (m_mono hsub).trans ((m_union_le _ _ _).trans ?_)
    linarith [m_union_le t (W ∪ J) N, m_union_le t W J, m_union_le t (E₂ ∩ (W ∪ (Y \ J)))
      ((E₃ ∩ (W ∪ (Z \ N))) ∪ ((E₂ ∩ E₃) \ K)), m_union_le t (E₃ ∩ (W ∪ (Z \ N)))
      ((E₂ ∩ E₃) \ K)]
  obtain ⟨B, hB, hBT⟩ := S.avoid ((E₁ ∩ E₂ ∩ E₃) ∪ (W ∪ J ∪ N)) (by linarith)
  have hB1 : ∀ x, x ∈ B → x ∉ W ∧ x ∉ J ∧ x ∉ N := by
    intro x hx
    have := hBT x hx
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.2.1.1, this.2.1.2, this.2.2⟩
  have hB2 : ∀ x, x ∈ E₁ → x ∈ E₂ → x ∈ E₃ → x ∉ B := by
    intro x h1 h2 h3 h4
    exact hBT x h4 (by simp [h1, h2, h3])
  have hfour := S.four E₁ hE₁ E₂ hE₂ E₃ hE₃ B hB hB2
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 43 * (230 * z) + 6 * (350 * (230 * z)) := ⟨_, rfl⟩
  have hole1 := fun {I J : Finset V} (hI : I ⊆ X) (hJ : J ⊆ Y) (mI : m t I = a) (mJ : m t J = a) =>
    S.hole hS hI hJ mI mJ hB
  have hole2 := fun {I J : Finset V} (hI : I ⊆ X) (hJ : J ⊆ Z) (mI : m t I = a) (mJ : m t J = a) =>
    S.hole hS.swap23 hI hJ mI mJ hB
  have hole3 := fun {I J : Finset V} (hI : I ⊆ Y) (hJ : J ⊆ X) (mI : m t I = a) (mJ : m t J = a) =>
    S.hole hS.swap12 hI hJ mI mJ hB
  rw [← hγ] at hole1 hole2 hole3
  have y23 : 1 - γ ≤ m t (B ∩ (Y \ J)) + m t (B ∩ (Z \ N)) := by
    have h1 := hitYZ B hB
    have : m t ((Y ∪ Z) ∩ B) ≤ m t (B ∩ (Y \ J)) + m t (B ∩ (Z \ N)) := by
      meas [hB1] Y Z B J N W
    linarith
  have y13 : 1 - γ ≤ m t (B ∩ (X \ W)) + m t (B ∩ (Z \ N)) := by
    refine (hole1 hW hJ mW mJ).trans ?_
    meas [hB1] X Z B J N W
  have y12 : 1 - γ ≤ m t (B ∩ (X \ W)) + m t (B ∩ (Y \ J)) := by
    refine (hole2 hW hN mW mN).trans ?_
    meas [hB1] X Y B J N W
  have mQ1 : m t (X \ W) = m t X - m t W := by meas [hW] X W
  have mQ2 : m t (Y \ J) = m t Y - m t J := by meas [hJ] Y J
  have mQ3 : m t (Z \ N) = m t Z - m t N := by meas [hN] Z N
  have le1 : m t (B ∩ (X \ W)) ≤ m t (X \ W) := m_mono Finset.inter_subset_right
  have le2 : m t (B ∩ (Y \ J)) ≤ m t (Y \ J) := m_mono Finset.inter_subset_right
  have hγ0 : 0 ≤ γ := by linarith
  obtain ⟨A, A1, A2, A3⟩ := exists_heavy ht hS.ga (Q := X \ W) (B := B) hγ0 (by linarith)
    (by linarith)
  obtain ⟨A', A1', A2', A3'⟩ := exists_heavy ht hS.ga (Q := Y \ J) (B := B) hγ0 (by linarith)
    (by linarith)
  have z13 : 1 + a - 2 * γ ≤ m t (B ∩ (X \ W)) + m t (B ∩ (Z \ N)) := by
    have h1 := hole1 (A1.trans Finset.sdiff_subset) hJ A2 mJ
    have : m t (((X \ A) ∪ J ∪ Z) ∩ B) + m t (B ∩ A) ≤ m t (B ∩ (X \ W)) + m t (B ∩ (Z \ N)) := by
      meas [hB1, A1, XZ] X Z B J N W A
    linarith
  have z12 : 1 + a - 2 * γ ≤ m t (B ∩ (X \ W)) + m t (B ∩ (Y \ J)) := by
    have h1 := hole2 (A1.trans Finset.sdiff_subset) hN A2 mN
    have : m t (((X \ A) ∪ N ∪ Y) ∩ B) + m t (B ∩ A) ≤ m t (B ∩ (X \ W)) + m t (B ∩ (Y \ J)) := by
      meas [hB1, A1, XY] X Y B J N W A
    linarith
  have z23 : 1 + a - 2 * γ ≤ m t (B ∩ (Y \ J)) + m t (B ∩ (Z \ N)) := by
    have h1 := hole3 (A1'.trans Finset.sdiff_subset) hW A2' mW
    have : m t (((Y \ A') ∪ W ∪ Z) ∩ B) + m t (B ∩ A') ≤
        m t (B ∩ (Y \ J)) + m t (B ∩ (Z \ N)) := by
      meas [hB1, A1', YZ] Y Z B J N W A'
    linarith
  -- counting inside `K`
  have cB : m t (B ∩ (X \ W)) + m t (B ∩ (Y \ J)) + m t (B ∩ (Z \ N)) ≤ m t (B ∩ K) := by
    rw [hK]
    have g1 : ∀ x, (x ∈ X → x ∉ Y) ∧ (x ∈ X → x ∉ Z) ∧ (x ∈ Y → x ∉ Z) :=
      fun x => ⟨XY x, XZ x, YZ x⟩
    meas [g1] X Y Z B W J N
  have c1 : 2 - 2 * (43 * (230 * z)) ≤ m t (E₁ ∩ K) := by
    have h1 := hitXY E₁ hE₁
    have h2 := hitXZ E₁ hE₁
    have : m t ((X ∪ Y) ∩ E₁) + m t ((X ∪ Z) ∩ E₁) ≤ m t (E₁ ∩ K) := by
      rw [hK]
      meas [hE₁X, YZ] X Y Z E₁
    linarith
  have c2 : 2 - m t (R \ E₂) - m t (Z \ L) ≤ m t (E₂ ∩ K) := by
    have : m t (X \ W) + m t J + m t Z ≤ m t (E₂ ∩ K) + m t (R \ E₂) + m t (Z \ L) := by
      have g1 : ∀ x, (x ∈ X → x ∉ Y) ∧ (x ∈ X → x ∉ Z) ∧ (x ∈ Y → x ∉ Z) ∧ (x ∈ J → x ∈ Y) :=
        fun x => ⟨XY x, XZ x, YZ x, @hJ x⟩
      rw [hK, hR]
      meas [g1] X Y Z J W L E₂
    linarith
  have c3 : 2 - m t (R' \ E₃) - m t (Y \ M) ≤ m t (E₃ ∩ K) := by
    have : m t (X \ W) + m t N + m t Y ≤ m t (E₃ ∩ K) + m t (R' \ E₃) + m t (Y \ M) := by
      have g1 : ∀ x, (x ∈ X → x ∉ Y) ∧ (x ∈ X → x ∉ Z) ∧ (x ∈ Y → x ∉ Z) ∧ (x ∈ N → x ∈ Z) :=
        fun x => ⟨XY x, XZ x, YZ x, @hN x⟩
      rw [hK, hR']
      meas [g1] X Y Z N W M E₃
    linarith
  have cU : m t ((E₁ ∪ E₂ ∪ E₃ ∪ B) ∩ K) + m t W ≤ m t X + m t Y + m t Z +
      m t (E₂ ∩ (W ∪ (Y \ J))) + m t (E₃ ∩ (W ∪ (Z \ N))) := by
    have g1 : ∀ x, (x ∈ W → x ∈ K) ∧ (x ∈ B → x ∉ W) ∧ (x ∈ E₁ → x ∉ W) := fun x =>
      ⟨fun h => by rw [hK]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (hW h)),
        fun h => (hB1 x h).1, fun h h' => hE₁X x h (hW h')⟩
    have h1 : m t ((E₁ ∪ E₂ ∪ E₃ ∪ B) ∩ K) + m t W ≤ m t K + m t (E₂ ∩ W) + m t (E₃ ∩ W) := by
      meas [g1] W K E₁ E₂ E₃ B
    have h2 : m t (E₂ ∩ W) ≤ m t (E₂ ∩ (W ∪ (Y \ J))) :=
      m_mono (Finset.inter_subset_inter_left Finset.subset_union_left)
    have h3 : m t (E₃ ∩ W) ≤ m t (E₃ ∩ (W ∪ (Z \ N))) :=
      m_mono (Finset.inter_subset_inter_left Finset.subset_union_left)
    have h4 : m t K ≤ m t X + m t Y + m t Z := by
      rw [hK]; linarith [m_union_le t (X ∪ Y) Z, m_union_le t X Y]
    linarith
  have cE : m t (E₁ ∩ K) + m t (E₂ ∩ K) + m t (E₃ ∩ K) + m t (B ∩ K) ≤
      m t (E₁ ∩ E₂) + m t (E₃ ∩ (E₁ ∪ E₂)) + m t (B ∩ (E₁ ∪ E₂ ∪ E₃)) +
        m t ((E₁ ∪ E₂ ∪ E₃ ∪ B) ∩ K) := by
    meas [] K E₁ E₂ E₃ B
  linarith

end FourEdges

section Main

variable {V : Type*}

/-- Every nonempty subfamily of `F` spanning at most `3r - 3` vertices has a common vertex. -/
def LocallyIntersecting (r : ℕ) (F : Set (Finset V)) : Prop :=
  ∀ G ⊆ F, G.Nonempty → (⋃ e ∈ G, (e : Set V)).encard ≤ ((3 * r - 3 : ℕ) : ℕ∞) →
    ∃ v, ∀ e ∈ G, v ∈ e

/-- A set of vertices meeting every edge. -/
def IsTransversal (F : Set (Finset V)) (T : Set V) : Prop := ∀ e ∈ F, ∃ v ∈ e, v ∈ T

/-- The least cardinality of a transversal. -/
noncomputable def transversalNumber (F : Set (Finset V)) : ℕ∞ :=
  ⨅ (T : Set V) (_ : IsTransversal F T), T.encard

/-- A finite subfamily already has no transversal of size at most `n`. -/
theorem exists_finite_subfamily [DecidableEq V] (n : ℕ) : ∀ F : Set (Finset V),
    (∀ T : Finset V, T.card ≤ n → ∃ e ∈ F, ∀ x, x ∈ e → x ∉ T) →
    ∃ G : Finset (Finset V), (∀ e ∈ G, e ∈ F) ∧
      ∀ T : Finset V, T.card ≤ n → ∃ e ∈ G, ∀ x, x ∈ e → x ∉ T := by
  induction n with
  | zero =>
    intro F h
    obtain ⟨e, he, -⟩ := h ∅ (by simp)
    refine ⟨{e}, by simpa using he, fun T hT => ⟨e, by simp, fun x _ => ?_⟩⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hT)]
    exact Finset.notMem_empty x
  | succ n ih =>
    intro F h
    obtain ⟨e, he, -⟩ := h ∅ (by simp)
    have h1 : ∀ v : V, ∃ G : Finset (Finset V), (∀ f ∈ G, f ∈ {f | f ∈ F ∧ v ∉ f}) ∧
        ∀ T : Finset V, T.card ≤ n → ∃ f ∈ G, ∀ x, x ∈ f → x ∉ T := by
      intro v
      refine ih _ fun T hT => ?_
      obtain ⟨f, hf, hfT⟩ := h (insert v T) ((Finset.card_insert_le v T).trans (by omega))
      exact ⟨f, ⟨hf, fun hv => hfT v hv (Finset.mem_insert_self v T)⟩,
        fun x hx hxT => hfT x hx (Finset.mem_insert_of_mem hxT)⟩
    choose G hG1 hG2 using h1
    refine ⟨insert e (e.biUnion G), ?_, fun T hT => ?_⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact he
      · obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.1 hf
        exact (hG1 v f hv).1
    · by_cases hc : ∀ x, x ∈ e → x ∉ T
      · exact ⟨e, Finset.mem_insert_self _ _, hc⟩
      · push Not at hc
        obtain ⟨v, hv, hvT⟩ := hc
        obtain ⟨f, hf, hfT⟩ := hG2 v (T.erase v) (by
          rw [Finset.card_erase_of_mem hvT]; omega)
        refine ⟨f, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨v, hv, hf⟩), fun x hx hxT => ?_⟩
        refine hfT x hx (Finset.mem_erase.2 ⟨?_, hxT⟩)
        rintro rfl
        exact (hG1 x f hf).2 hx

/-- **Erdős problem 616, partial result.** Let `F` be an `r`-uniform family, finite or infinite,
on an arbitrary vertex type, in which every nonempty subfamily spanning at most `3r - 3` vertices
has a common vertex. If `F` has no transversal of size at most `t`, then
`r + 2 > (5 + 10⁻⁸) t`. -/
theorem lt_of_lt_transversalNumber {r t : ℕ} (hr : 3 ≤ r) (ht : 0 < t) {F : Set (Finset V)}
    (unif : ∀ e ∈ F, e.card = r) (loc : LocallyIntersecting r F)
    (h : (t : ℕ∞) < transversalNumber F) :
    (5 + 1 / 10 ^ 8 : ℝ) * t < r + 2 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨G, hG1, hG2⟩ := exists_finite_subfamily t F (by
    intro T hT
    by_contra hno
    push Not at hno
    have h1 : transversalNumber F ≤ (T : Set V).encard :=
      iInf₂_le (T : Set V) (fun e he => (hno e he).imp fun v hv => ⟨hv.1, hv.2⟩)
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    exact absurd (h.trans_le h1) (not_lt.2 (by exact_mod_cast hT)))
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = G.biUnion id := ⟨_, rfl⟩
  let ι : {x // x ∈ Ω} ↪ V := Function.Embedding.subtype _
  obtain ⟨z, s, ρ, S⟩ := normalize (V := {x // x ∈ Ω}) (F := {e | e.map ι ∈ G}) ht hr
    (by
      intro e he
      rw [← Finset.card_map ι]
      exact unif _ (hG1 _ he))
    (by
      intro G' h1 h2 h3
      obtain ⟨v, hv⟩ := loc {f | ∃ e ∈ G', e.map ι = f} (by
          rintro f ⟨e, he, rfl⟩
          exact hG1 _ (h2 e he)) (by
          obtain ⟨e, he⟩ := h1
          exact ⟨_, e, he, rfl⟩) (by
          have : (⋃ f ∈ {f | ∃ e ∈ G', e.map ι = f}, (f : Set V)) =
              (((G'.biUnion id).map ι : Finset V) : Set V) := by
            ext x
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_map,
              Finset.mem_biUnion, id]
            constructor
            · rintro ⟨f, ⟨e, he, rfl⟩, hx⟩
              obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
              exact ⟨y, ⟨e, he, hy⟩, rfl⟩
            · rintro ⟨y, ⟨e, he, hy⟩, rfl⟩
              exact ⟨_, ⟨e, he, rfl⟩, Finset.mem_map_of_mem ι hy⟩
          rw [this, Set.encard_coe_eq_coe_finsetCard, Finset.card_map]
          exact_mod_cast h3)
      obtain ⟨e₀, he₀⟩ := h1
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 (hv _ ⟨e₀, he₀, rfl⟩)
      exact ⟨w, fun e he => (Finset.mem_map' ι).1 (hv _ ⟨e, he, rfl⟩)⟩)
    (by
      intro T hT
      obtain ⟨e, he, heT⟩ := hG2 (T.map ι) (by rwa [Finset.card_map])
      have hsub : ∀ x ∈ e, x ∈ Ω := fun x hx => by
        rw [hΩ]; exact Finset.mem_biUnion.2 ⟨e, he, hx⟩
      have hmap : (e.subtype (· ∈ Ω)).map ι = e := by
        ext x
        simp only [Finset.mem_map, Finset.mem_subtype]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · exact fun hx => ⟨⟨x, hsub x hx⟩, hx, rfl⟩
      refine ⟨e.subtype (· ∈ Ω), by simpa only [Set.mem_ofPred_eq, hmap] using he,
        fun x hx hxT => ?_⟩
      exact heT _ (Finset.mem_subtype.1 hx) (Finset.mem_map_of_mem ι hxT))
    hc
  exact S.false

/-- **Erdős problem 616, partial result**: the bound
`τ(F) ≤ ⌈(r + 2) / (5 + 10⁻⁸)⌉` for the transversal number. -/
theorem transversalNumber_le {r : ℕ} (hr : 3 ≤ r) {F : Set (Finset V)}
    (unif : ∀ e ∈ F, e.card = r) (loc : LocallyIntersecting r F) :
    transversalNumber F ≤ (⌈((r : ℝ) + 2) / (5 + 1 / 10 ^ 8)⌉₊ : ℕ∞) := by
  by_contra hc
  push Not at hc
  have hpos : 0 < ⌈((r : ℝ) + 2) / (5 + 1 / 10 ^ 8)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h1 := lt_of_lt_transversalNumber hr hpos unif loc hc
  have h2 := Nat.le_ceil (((r : ℝ) + 2) / (5 + 1 / 10 ^ 8))
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

end Main

end Erdos616LocalTransversals

