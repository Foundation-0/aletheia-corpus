module

public import AbcConjecture.Foundations.Tiling.HolderBound.Defs
import AbcConjecture.Foundations.Tiling.HolderBound.GreedyChoice
import AbcConjecture.Foundations.Tiling.HolderBound.Real
import AbcConjecture.Foundations.Tiling.HolderBound.UpperBounds
import AbcConjecture.Foundations.Tiling.HolderBound.LowerBound
import AbcConjecture.Foundations.Tiling.HolderBound.Segment

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.HolderBound
variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [Group G] [MulAction G I] [MulAction.IsPretransitive G I]
variable (F : Flat) {T : (V → X) → ℚ} {u : V} {c : X → I} {y : V → E2} {a p b : E2}

theorem step_loss (hG : Moves G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) {R : ℕ} (hR : Fintype.card I < 2 ^ R) :
    (F.g (place₁ p y) - F.g (place₁ a y)) * Real.log (Fintype.card I) -
        (F.g (place₁ p y) * Real.log 2 + 2 * F.g (place₁ p y) * Real.log R) ≤
      F.val (at' (withHolder T u c) (place₁ b y)) - F.val (at' (withHolder T u c) (place₁ p y)) := by
  obtain ⟨m, w, A, hm, hm', hA, hinj⟩ := exists_kept G I
  have hN : 0 < Fintype.card I := Fintype.card_pos
  have m0 : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, m0⟩⟩
  have start := (twist_le_of_q F.toPFun w T u c y a p).trans (add_le_add_left (two_le T u c F ha) _)
  have stop := (twist_le_of_p F.toPFun w T u c y b p hG).trans
    (add_le_add_left ((two_comm T u c F.toPFun y b p).trans (two_le T u c F hp)) _)
  have middle := le_twist F.toPFun w u c y p A hinj fun j => le_keep F.toPFun u c hG h0 (hA j) hR (place₁ p y)
  have conv := (convexOn_place F (twist w T u c) (place₁ p y)).2 (Set.mem_univ a) (Set.mem_univ b)
    one_half_pos.le one_half_pos.le (add_halves 1)
  simp only [← mid, smul_eq_mul] at conv
  rw [Fintype.card_fin] at start stop middle
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have up : Real.log m ≤ Real.log (Fintype.card I) := Real.log_le_log m0' (by exact_mod_cast hm')
  have down : Real.log (Fintype.card I) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul two_ne_zero m0'.ne']
    exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hm)
  have h₁ := mul_le_mul_of_nonneg_left up (F.g_nonneg (place₁ a y))
  have h₂ := mul_le_mul_of_nonneg_left down (F.g_nonneg (place₁ p y))
  simp only [place₂] at start stop middle
  linarith

omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem isPretransitive_pi (k : ℕ) : MulAction.IsPretransitive (Fin k → G) (Fin k → I) := ⟨fun i z => by
  choose g hg using fun n => MulAction.exists_smul_eq G (i n) (z n)
  exact ⟨g, funext hg⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Nonempty I]
  [MulAction.IsPretransitive G I] in
theorem Moves.pw (hG : Moves G T u c) (k : ℕ) : Moves (Fin k → G) (pw k T) u fun (x : Fin k → X) n => c (x n) := by
  choose r hT hc using hG
  refine fun g => ⟨fun v x n => r (g n) v (x n), fun x => ?_, fun x => funext fun n => hc ..⟩
  exact prod_congr rfl fun n _ => hT (g n) fun v => x v n

omit [Nonempty I] in
theorem val_withHolder_power (T : (V → X) → ℚ) (u : V) (c : X → I) (y' : Option V → E2) (k : ℕ) :
    F.val (at' (withHolder (pw k T) u fun (x : Fin k → X) n => c (x n)) y') =
      k * F.val (at' (withHolder T u c) y') := by
  rw [← F.pow]
  refine F.congr (ZEquiv.of_equiv (fun _ => (Equiv.arrowProdEquivProdArrow ..).symm) fun z => ?_) y'
  simp [withHolder, AbcFoundations.pw, prod_ite_zero, funext_iff]

theorem step (hG : Moves G T u c) (h0 : T ≠ 0) (ha : a ∈ segment ℝ (y u) p) (hp : p ∈ segment ℝ (y u) b)
    (mid : p = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) :
    (F.g (place₁ p y) - F.g (place₁ a y)) * Real.log (Fintype.card I) ≤
      F.val (at' (withHolder T u c) (place₁ b y)) - F.val (at' (withHolder T u c) (place₁ p y)) := by
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← sub_nonpos]
  refine nonpos_of_le_log (C := F.g (place₁ p y) * Real.log 2 + 2 * F.g (place₁ p y) * Real.log (Fintype.card I))
    (D := 2 * F.g (place₁ p y)) fun k hk => ?_
  have hR : Fintype.card (Fin k → I) < 2 ^ (Fintype.card I * k) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  have := isPretransitive_pi (G := G) (I := I) k
  have h := step_loss F (hG.pw k) (tensorPow_ne_zero h0 k) ha hp mid hR
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [val_withHolder_power, val_withHolder_power, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Real.log_mul hN.ne' hk'] at h
  linarith

end AbcFoundations.Tiling.HolderBound
