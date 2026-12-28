import DiscreteHodgeExpanders.GraphTools

/-!
# Complete graphs, bipartite graphs and a far pair

Families with a free size parameter that attain the Hoffman and variance bounds.
-/

namespace DiscreteHodgeExpanders

open Graph

variable {n : Nat}

/-! ## Complete graphs -/

/-- Complete graph on `n` vertices. -/
def complete (n : Nat) : Graph n where
  adj u v := decide (u ≠ v)
  symm u v := by simp [eq_comm]
  irrefl u := by simp

theorem complete_A (n : Nat) (u v : Fin n) : (complete n).A u v = 1 - delta u v := by
  unfold Graph.A complete delta
  by_cases h : u = v <;> simp [h] <;> grind

theorem complete_regular (m : Nat) : (complete (m + 1)).Regular m := fun u => by
  apply Rat.natCast_inj.mp
  rw [card_cast, ip_one]
  have e : fsum (ind ((complete (m + 1)).adj u)) = fsum (fun v => 1 - delta u v * 1) :=
    fsum_congr (fun v => by
      have := complete_A (m + 1) u v
      unfold Graph.A at this; unfold ind; rw [this]; grind)
  rw [e, fsum_sub, fsum_delta u (fun _ => 1), fsum_const, Rat.natCast_add]
  grind

/-- On mean-zero vectors the complete graph acts as `-1`. -/
theorem complete_action {x : Vec n} (hx : Mean0 x) : mv (complete n).A x = (-1 : Rat) * x := by
  funext u
  have e : mv (complete n).A x u = fsum (fun v => 1 * x v - delta u v * x v) :=
    fsum_congr (fun v => by rw [complete_A]; grind)
  unfold Mean0 ip one at hx
  rw [e, fsum_sub, fsum_delta, hx]
  show 0 - x u = -1 * x u
  grind

theorem complete_normBound (n : Nat) : NormBound (complete n).A 1 := fun x hx => by
  rw [complete_action hx, ip_smul_left, ip_smul_right]; grind

theorem complete_lower (n : Nat) : FormLower (complete n).A (-1) := fun x hx => by
  rw [complete_action hx, ip_smul_right]; exact Rat.le_refl

/-- The variance bound is an equality for complete graphs: with `n = m + 1`, `d = m`. -/
theorem complete_variance_tight (m : Nat) :
    (m : Rat) * (((m + 1 : Nat) : Rat) - (m : Rat)) = 1 * (((m + 1 : Nat) : Rat) - 1) := by
  rw [Rat.natCast_add]; grind

/-- Complete graphs on at least three vertices are Ramanujan. -/
theorem complete_ramanujan {m : Nat} (hm : 2 ≤ m) : (complete (m + 1)).Ramanujan m := by
  refine ⟨complete_regular m, fun x hx => ?_⟩
  have h1 := complete_normBound (m + 1) x hx
  have h2 : (2 : Rat) ≤ (m : Rat) := cast_le hm
  have h3 := Rat.mul_nonneg (a := 4 * ((m : Rat) - 1) - 1) (by grind) (ip_self_nonneg x)
  grind

/-- Hoffman bound for complete graphs: independent sets have at most one vertex. -/
theorem complete_independent_le (m : Nat) {S : VSet (m + 1)}
    (hS : (complete (m + 1)).Independent S) : card S ≤ 1 := by
  have h := (complete (m + 1)).hoffman_mul (Nat.succ_pos m) (complete_regular m) (μ := 1)
    (by decide +kernel) (complete_lower _) hS
  have hp : (0 : Rat) < ((m + 1 : Nat) : Rat) := cast_pos (Nat.succ_pos m)
  have e : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
  rw [e] at h hp
  apply Rat.natCast_le_natCast.mp
  have e1 : ((1 : Nat) : Rat) = 1 := rfl
  rw [e1]
  exact le_of_mul hp (by grind)

/-! ## Balanced complete bipartite graphs -/

/-- Sign of the parity class of a vertex. -/
def sgn {n : Nat} : Vec n := fun v => if v.val % 2 = 0 then 1 else -1

/-- Complete bipartite graph between even and odd vertices. -/
def bipartite (m : Nat) : Graph (2 * m) where
  adj u v := decide (u.val % 2 ≠ v.val % 2)
  symm u v := by simp [eq_comm]
  irrefl u := by simp

theorem sgn_sq (v : Fin n) : sgn v * sgn v = 1 := by
  unfold sgn; split <;> decide +kernel

theorem sgn_sum : ∀ m : Nat, fsum (sgn : Vec (2 * m)) = 0
  | 0 => rfl
  | m + 1 => by
    have h := sgn_sum m
    have e : fsum (sgn : Vec (2 * (m + 1))) = 1 + (-1 + fsum (sgn : Vec (2 * m))) := by
      show (1 : Rat) + (-1 + fsum (fun i : Fin (2 * m) => sgn (i.succ.succ))) = _
      have e1 : fsum (fun i : Fin (2 * m) => sgn (i.succ.succ)) = fsum (sgn : Vec (2 * m)) :=
        fsum_congr (fun i => by
          unfold sgn
          have : i.succ.succ.val % 2 = i.val % 2 := by simp only [Fin.val_succ]; omega
          rw [this])
      rw [e1]
    rw [e, h]; decide +kernel

theorem bipartite_A (m : Nat) (u v : Fin (2 * m)) :
    (bipartite m).A u v = (1 - sgn u * sgn v) / 2 := by
  unfold Graph.A bipartite sgn
  rcases Nat.mod_two_eq_zero_or_one u.val with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one v.val with h2 | h2 <;> simp [h1, h2] <;> decide +kernel

theorem bipartite_regular (m : Nat) : (bipartite m).Regular m := fun u => by
  apply Rat.natCast_inj.mp
  rw [card_cast, ip_one]
  have e : fsum (ind ((bipartite m).adj u)) = fsum (fun v => 1 / 2 - sgn u / 2 * sgn v) :=
    fsum_congr (fun v => by
      have := bipartite_A m u v
      unfold Graph.A at this; unfold ind; rw [this]; grind)
  have hs : fsum (fun v : Fin (2 * m) => (sgn v : Rat)) = 0 := sgn_sum m
  rw [e, fsum_sub, fsum_mul_left, hs, fsum_const, Rat.natCast_mul]
  have e2 : ((2 : Nat) : Rat) = 2 := rfl
  rw [e2]; grind

/-- The adjacency form of the balanced complete bipartite graph is at least `-m`. -/
theorem bipartite_lower (m : Nat) : FormLower (bipartite m).A (-(m : Rat)) := fun x hx => by
  have e1 : mv (bipartite m).A x = (1 / 2 * ip one x) * one - (1 / 2 * ip sgn x) * sgn := by
    funext u
    have h1 : mv (bipartite m).A x u
        = fsum (fun v => 1 / 2 * (1 * x v) - 1 / 2 * sgn u * (sgn v * x v)) :=
      fsum_congr (fun v => by rw [bipartite_A]; grind)
    rw [h1, fsum_sub, fsum_mul_left, fsum_mul_left, fsum_mul_left, ip_one]
    show 1 / 2 * (1 * fsum x) - 1 / 2 * sgn u * ip sgn x
      = 1 / 2 * fsum x * 1 - 1 / 2 * ip sgn x * sgn u
    grind
  have hn : ip (sgn : Vec (2 * m)) sgn = 2 * (m : Rat) := by
    have : ip (sgn : Vec (2 * m)) sgn = fsum (fun _ : Fin (2 * m) => 1) :=
      fsum_congr (fun v => sgn_sq v)
    rw [this, fsum_const, Rat.natCast_mul]
    have e2 : ((2 : Nat) : Rat) = 2 := rfl
    rw [e2]; grind
  have hc := cauchy_schwarz (sgn : Vec (2 * m)) x
  unfold Mean0 at hx
  rw [hn] at hc
  rw [e1, hx, ip_sub_right, ip_smul_right, ip_smul_right, ip_comm x sgn]
  generalize ip sgn x = b at *
  generalize ip x x = c at *
  generalize ip x one = z
  grind

/-- Even vertices form an independent set of size `m`. -/
theorem bipartite_attained (m : Nat) :
    ∃ S : VSet (2 * m), (bipartite m).Independent S ∧ card S = m := by
  refine ⟨fun v => decide (v.val % 2 = 0), fun u v hu hv => ?_, ?_⟩
  · simp only [decide_eq_true_eq] at hu hv
    simp [bipartite, hu, hv]
  · apply Rat.natCast_inj.mp
    rw [card_cast, ip_one]
    have e : fsum (ind (fun v : Fin (2 * m) => decide (v.val % 2 = 0)))
        = fsum (fun v => 1 / 2 + 1 / 2 * sgn v) :=
      fsum_congr (fun v => by
        unfold ind sgn
        rcases Nat.mod_two_eq_zero_or_one v.val with h | h <;> simp [h] <;> decide +kernel)
    have hs : fsum (fun v : Fin (2 * m) => (sgn v : Rat)) = 0 := sgn_sum m
    rw [e, fsum_add, fsum_mul_left, hs, fsum_const, Rat.natCast_mul]
    have e2 : ((2 : Nat) : Rat) = 2 := rfl
    rw [e2]; grind

/-- Hoffman bound for balanced complete bipartite graphs: at most `m` vertices. -/
theorem bipartite_independent_le {m : Nat} (hm : 0 < m) {S : VSet (2 * m)}
    (hS : (bipartite m).Independent S) : card S ≤ m := by
  have hp : (0 : Rat) < (m : Rat) := cast_pos hm
  have h := (bipartite m).hoffman_mul (by omega) (bipartite_regular m) hp (bipartite_lower m) hS
  rw [Rat.natCast_mul] at h
  have e2 : ((2 : Nat) : Rat) = 2 := rfl
  rw [e2] at h
  apply Rat.natCast_le_natCast.mp
  exact le_of_mul hp (by grind)

/-! ## A pair of far vertices -/

/-- Cycle on ten vertices. -/
def cycleTen : Graph 10 where
  adj u v := (u.val + 1) % 10 == v.val || (v.val + 1) % 10 == u.val
  symm := by decide +kernel
  irrefl := by decide +kernel

/-- The far-pair hypothesis is satisfiable: in the 10-cycle it gives `λ² ≥ 3`. -/
theorem cycleTen_far {q : Rat} (h : NormBound cycleTen.A q) : 3 ≤ q := by
  have := cycleTen.far_pair_two (d := 2) (by decide) (by decide +kernel) h
    (u := 0) (v := 5) (by decide +kernel) (by decide +kernel)
  have e : 2 * ((2 : Nat) : Rat) - 1 = 3 := by decide +kernel
  rwa [e] at this

end DiscreteHodgeExpanders
