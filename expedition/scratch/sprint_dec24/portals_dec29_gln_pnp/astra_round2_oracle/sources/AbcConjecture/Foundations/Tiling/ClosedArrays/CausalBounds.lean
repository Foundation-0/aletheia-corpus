module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling
variable {V : Type} {Zi Wo Zi' Wo' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Zi v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (Zi' v)] [∀ v, Fintype (Wo' v)]

def HasSequentialSubprobabilityBound (T : (∀ v, Zi v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, Zi v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : Zi v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

def orientedProduct₂ (S : (∀ v, Zi v × Wo v) → ℚ) (T : (∀ v, Zi' v × Wo' v) → ℚ)
    (x : ∀ v, (Zi v × Zi' v) × (Wo v × Wo' v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

def orientedPower₂ (n : ℕ) (T : (∀ v, Zi v × Wo v) → ℚ) (x : ∀ v, (Fin n → Zi v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace ClosedArrays
set_option linter.unusedSectionVars false

private theorem map_update {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) :=
  funext fun w => Function.apply_update g x v a w

theorem hasSequentialSubprobabilityBound_kronecker {S : (∀ v, Zi v × Wo v) → ℚ} {T : (∀ v, Zi' v × Wo' v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : HasSequentialSubprobabilityBound S ord h) (hT : HasSequentialSubprobabilityBound T ord h') : HasSequentialSubprobabilityBound (orientedProduct₂ S T) ord (h + h') := by
  obtain ⟨p, p0, pdep, psum, pS⟩ := hS
  obtain ⟨q, q0, qdep, qsum, qT⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (p0 ..) (q0 ..), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ _ (pdep v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
      (qdep v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
  · simp only [map_update (X := fun w => (Zi w × Zi' w) × (Wo w × Wo' w)) fun w a => (a.1.1, a.2.1),
      map_update (X := fun w => (Zi w × Zi' w) × (Wo w × Wo' w)) fun w a => (a.1.2, a.2.2)]
    simp only [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => q0 ..) (psum v _)).trans (qsum v _)
  · rw [orientedProduct₂, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul (pS _) (qT _) (abs_nonneg _) ((abs_nonneg _).trans (pS _))

theorem hasSequentialSubprobabilityBound_power {T : (∀ v, Zi v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : HasSequentialSubprobabilityBound T ord h) (n : ℕ) :
    HasSequentialSubprobabilityBound (orientedPower₂ n T) ord (n * h) := by
  obtain ⟨p, p0, pdep, psum, pT⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i), fun v x => prod_nonneg fun _ _ => p0 ..,
    fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => pdep v _ _ (congrFun h1 i) fun u hu => by simp only [h2 u hu]
  · have e (i : Fin n) := map_update (X := fun w => (Fin n → Zi w) × (Fin n → Wo w)) fun w a => (a.1 i, a.2 i)
    simp only [e]
    rw [← Fintype.prod_sum fun i a => p v (Function.update (fun w => ((x w).1 i, (x w).2 i)) v (a, (x v).2 i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => p0 ..) fun i _ => psum v _
  · rw [orientedPower₂, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => pT _

section rows
variable (T : (∀ v, Zi v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def mass (k : ℕ) (x : ∀ v, Zi v × Wo v) : ℝ := ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem mass_nonneg (k : ℕ) (x : ∀ v, Zi v × Wo v) : 0 ≤ mass T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem mass_congr {k k' : ℕ} {x y : ∀ v, Zi v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : mass T ord k x = mass T ord k' y := by
  classical
  unfold mass
  refine sum_congr (filter_congr fun x' _ => forall_congr' fun u => ?_) fun _ _ => rfl
  rw [← hk]
  exact forall_congr' fun hu => by rw [h u hu]

private theorem mass_succ_le (k : ℕ) (x : ∀ v, Zi v × Wo v) : mass T ord (k + 1) x ≤ mass T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (Nat.lt_succ_of_lt hu)

private theorem sum_mass_le (v : V) (x : ∀ v, Zi v × Wo v) :
    ∑ a : Zi v, mass T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤ mass T ord (ord v) x := by
  classical
  rw [mass, ← sum_fiberwise _ fun x' : ∀ v, Zi v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (Nat.lt_succ_self _)]⟩
  rw [hx' u (Nat.lt_succ_of_lt hu), Function.update_of_ne (ne_of_apply_ne ord hu.ne)]

private theorem abs_le_mass (k : ℕ) (x : ∀ v, Zi v × Wo v) : |(T x : ℝ)| ≤ mass T ord k x :=
  single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem causal_of_rows (hord : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (Zi t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : HasSequentialSubprobabilityBound T ord h := by
  let p : V → (∀ v, Zi v × Wo v) → ℝ := fun v x =>
    if v = t then 1 else mass T ord (ord v + 1) x / mass T ord (ord v) x
  have p0 (v x) : 0 ≤ p v x := by
    simp only [p]
    split_ifs
    exacts [zero_le_one, div_nonneg (mass_nonneg ..) (mass_nonneg ..)]
  refine ⟨p, p0, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases hv : v = t
    · simp only [p, hv, ite_true]
    have := hW v hv
    have h3 : ∀ u, ord u < ord v + 1 → x u = x' u := fun u hu => by
      rcases (Nat.le_of_lt_succ hu).eq_or_lt with e | e
      · obtain rfl := hord e
        exact Prod.ext h1 (Subsingleton.elim ..)
      · exact h2 u e
    simp only [p, mass_congr T ord (fun _ => Iff.rfl) h2, mass_congr T ord (fun _ => Iff.rfl) h3]
  · by_cases hv : v = t
    · subst hv
      simpa [p] using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have e (a : Zi v) : mass T ord (ord v) (Function.update x v (a, (x v).2)) = mass T ord (ord v) x :=
      mass_congr T ord (fun _ => Iff.rfl) fun u hu => Function.update_of_ne (ne_of_apply_ne ord hu.ne) ..
    simp only [p, hv, ite_false, e, ← sum_div]
    exact div_le_one_of_le₀ (sum_mass_le T ord v x) (mass_nonneg ..)
  have tele : ∀ k, ord t + 1 ≤ k → mass T ord k x ≤ Real.exp h * ∏ v with ord v < k, p v x := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have only (v : V) : ord v < ord t + 1 ↔ v = t :=
        ⟨fun hv => by_contra fun hne => (ht v hne).not_ge (Nat.le_of_lt_succ hv), fun e => e ▸ Nat.lt_succ_self _⟩
      rw [prod_eq_one fun v hv => ite_eq_left ((only v).1 (mem_filter.1 hv).2), mul_one]
      refine le_trans (le_of_eq ?_) (hh (x t))
      exact sum_congr (by ext x'; simp [only]) fun _ _ => rfl
    | succ k hk ih =>
      by_cases hv : ∃ v, ord v = k
      · obtain ⟨v, rfl⟩ := hv
        have hvt : v ≠ t := fun e => by simp [e] at hk
        have hs : (univ.filter fun u => ord u < ord v + 1) = insert v (univ.filter fun u => ord u < ord v) := by
          ext u
          simp [le_iff_eq_or_lt, hord.eq_iff]
        rw [hs, prod_insert (by simp), mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (p0 v x))
        simp only [p, hvt, ite_false]
        rcases (mass_nonneg T ord (ord v) x).eq_or_lt with e | e
        · rw [← e, mul_zero]
          exact e ▸ mass_succ_le T ord (ord v) x
        · rw [div_mul_cancel₀ _ e.ne']
      · have same (u : V) : ord u < k + 1 ↔ ord u < k := by
          have := not_exists.1 hv u
          omega
        simp only [same]
        exact (mass_succ_le T ord k x).trans ih
  obtain ⟨k, hk⟩ := Finite.exists_le ord
  have := (abs_le_mass T ord _ x).trans (tele (k + 1) (Nat.succ_le_succ (hk t)))
  rwa [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (hk v)] at this

end rows
end ClosedArrays
end AbcFoundations.Tiling
