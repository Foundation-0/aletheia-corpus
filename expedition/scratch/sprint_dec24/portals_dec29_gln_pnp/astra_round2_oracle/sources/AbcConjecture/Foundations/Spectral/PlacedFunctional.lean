module

public import AbcConjecture.Foundations.Spectral.Tensor
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Metric
import AbcConjecture.Foundations.Spectral.PlacedFunctional.SpectralPoint

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

namespace PFun
variable {P Q : Type} (F : PFun P)

@[ext] theorem ext {F G : PFun P} (h : F.val = G.val) : F = G := by
  cases F; cases G; congr

private theorem val_one (y : V → P) : F.val (at' (Point.one V) y) = 0 := by
  have h0 := Point.one_ne_zero' (V := V)
  have h1 : Res (kr (Point.one V) (Point.one V)) (Point.one V) :=
    Res.sub' (fun _ _ => ()) fun _ => by simp [kr, Point.one]
  have h2 : Res (Point.one V) (kr (Point.one V) (Point.one V)) :=
    Res.sub' (fun _ _ => ((), ())) fun _ => by simp [kr, Point.one]
  have := le_antisymm (F.mono _ _ y h1 (kronecker_ne_zero₂ h0 h0)) (F.mono _ _ y h2 h0)
  rw [F.mul _ _ y h0 h0] at this
  linarith

private theorem val_empty [IsEmpty V] (T : (∀ v, X v) → ℚ) (y : V → P) : F.val (at' T y) = 0 :=
  F.onePlace T y fun u => isEmptyElim u

private theorem nonneg_at (T : (∀ v, X v) → ℚ) (y : V → P) : 0 ≤ F.val (at' T y) := by
  by_cases hT : T = 0
  · rw [hT, F.zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.val_empty]
  have h : Res (Point.one V) T := by
    convert Res.rankOne (X := fun _ : V => Unit) (fun _ _ => 1) hT using 1
    funext x; simp [Point.one]
  exact (F.val_one y).symm.trans_le (F.mono _ _ y h Point.one_ne_zero')

theorem nonneg (x : Placed P) : 0 ≤ F.val x := F.nonneg_at x.T x.y

theorem res {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : Res S T) (y : V → P) :
    F.val (at' S y) ≤ F.val (at' T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]; exact F.nonneg _
  · exact F.mono S T y h hS

protected theorem congr {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : ZEquiv S T) (y : V → P) :
    F.val (at' S y) = F.val (at' T y) := le_antisymm (F.res h.1.res y) (F.res h.2.res y)
protected theorem smul {c : ℚ} (hc : c ≠ 0) (T : (∀ v, X v) → ℚ) (y : V → P) :
    F.val (at' (c • T) y) = F.val (at' T y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.val_empty, F.val_empty]
  refine le_antisymm (F.res (Res.smul c T) y) (F.res ?_ y)
  simpa [smul_smul, inv_mul_cancel₀ hc] using Res.smul c⁻¹ (c • T)

theorem mul_le (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (y : V → P) :
    F.val (at' (kr S T) y) ≤ F.val (at' S y) + F.val (at' T y) := by
  by_cases h : kr S T = 0
  · rw [h, F.zero]; exact add_nonneg (F.nonneg _) (F.nonneg _)
  refine (F.mul S T y ?_ ?_).le <;> rintro rfl <;> exact h (funext fun z => by simp [kr])

private theorem val_const_one {S : (∀ v, X v) → ℚ} (h : ∀ z, S z = 1) (y : V → P) : F.val (at' S y) = 0 :=
  le_antisymm ((F.res (Res.sub' (T := Point.one V) (fun _ _ => ()) h) y).trans (F.val_one y).le) (F.nonneg _)

private theorem prod_lanes {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) (s : Finset ι) :
    F.val (at' (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) y) = ∑ i ∈ s, F.val (at' (T i) y) := by
  choose t ht using fun i => Function.ne_iff.1 (h i)
  induction s using Finset.induction_on with
  | empty => exact F.val_const_one (fun _ => prod_empty) y
  | insert j s hj ih =>
    have h0 : (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) ≠ 0 :=
      Function.ne_iff.2 ⟨fun v i => t i v, prod_ne_zero_iff.2 fun i _ => ht i⟩
    rw [sum_insert hj, ← ih, ← F.mul _ _ y (h j) h0]
    refine le_antisymm (F.res (Res.sub' (fun _ x => (x j, x)) fun z => ?_) y)
      (F.res (Res.sub' (fun v x => Function.update (β := fun i => X i v) x.2 j x.1) fun z => ?_) y)
    · rw [prod_insert hj]; rfl
    · simp only [prod_insert hj, kr, Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      simp only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

protected theorem val_kroneckerPi {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    (T : ∀ i, (∀ v, X i v) → ℚ) (h : ∀ i, T i ≠ 0) (y : V → P) :
    F.val (at' (tensorProdFamily T) y) = ∑ i, F.val (at' (T i) y) := F.prod_lanes T h y univ

protected theorem pow (T : (∀ v, X v) → ℚ) (y : V → P) (n : ℕ) : F.val (at' (pw n T) y) = n * F.val (at' T y) := by
  by_cases hT : T ≠ 0
  · rw [tensorPow_eq_kroneckerPi, F.val_kroneckerPi _ fun _ => hT]; simp
  obtain rfl := not_not.1 hT
  rw [F.zero, mul_zero]
  rcases n with _ | n
  · exact F.val_const_one (fun _ => by simp [pw]) y
  · rw [show pw (n + 1) (0 : (∀ v, X v) → ℚ) = 0 from funext fun _ => by simp [pw], F.zero]

theorem push' [Fintype V'] [DecidableEq V'] (h : V → V') (T : (∀ v, X v) → ℚ) (y : V' → P) :
    F.val (at' (AbcFoundations.push h T) y) = F.val (at' T (y ∘ h)) := by
  by_cases hT : T = 0
  · subst hT; exact (F.zero y).trans (F.zero _).symm
  · exact F.push h T y hT

theorem le_of_reads [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] (h : V → V')
    (S : (∀ v, X' v) → ℚ) (T : (∀ v, X v) → ℚ) (a : ∀ v', X' v' → ℚ) (r : ∀ v, X' (h v) → X v)
    (hS : ∀ z, S z = (∏ v', a v' (z v')) * T fun v => r v (z (h v))) (y : V' → P) :
    F.val (at' S y) ≤ F.val (at' T (y ∘ h)) := by
  by_cases hT : T = 0
  · rw [show S = 0 from funext fun z => by simp [hS, hT], F.zero]; exact F.nonneg _
  obtain ⟨t, -⟩ := Function.ne_iff.1 hT
  rw [← F.push' h T y]
  refine F.res (Res.sub a (fun v' x v => if hv : h v = v' then r v (hv ▸ x) else t v) fun z => ?_) y
  simp [hS, AbcFoundations.push]

theorem sumElim [Fintype V'] [DecidableEq V'] {X' : V' → Type} [∀ v, Fintype (X' v)] {W : V ⊕ V' → Type}
    [∀ v, Fintype (W v)] (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (hS : S ≠ 0) (hT : T ≠ 0)
    (l : ∀ v, W (.inl v) ≃ X v) (r : ∀ v, W (.inr v) ≃ X' v) (y : V ⊕ V' → P) :
    F.val (at' (fun z : ∀ v, W v => S (fun v => l v (z (.inl v))) * T fun v => r v (z (.inr v))) y) =
      F.val (at' S (y ∘ .inl)) + F.val (at' T (y ∘ .inr)) := by
  refine le_antisymm ?_ ?_
  · refine (F.res (T := kr (fun z : ∀ v, W v => S fun v => l v (z (.inl v)))
      fun z : ∀ v, W v => T fun v => r v (z (.inr v))) (Res.sub' (fun _ x => (x, x)) fun _ => rfl) y).trans ?_
    exact (F.mul_le _ _ y).trans (add_le_add
      (F.le_of_reads Sum.inl _ S (fun _ _ => 1) (fun v => l v) (fun _ => by simp) y)
      (F.le_of_reads Sum.inr _ T (fun _ _ => 1) (fun v => r v) (fun _ => by simp) y))
  · rw [← F.push' _ S, ← F.push' _ T, ← F.mul _ _ y (push_ne_zero hS _) (push_ne_zero hT _)]
    refine F.res (Res.sub' (fun w x => match w with
      | .inl v => (l v).symm (x.1 v)
      | .inr v => (r v).symm (x.2 v)) fun z => ?_) y
    simp [kr, AbcFoundations.push]

private theorem unitOn_empty {A : Type} [Fintype A] [DecidableEq A] [IsEmpty A] (S : Finset V) (c : ℝ) (y : V → P) :
    F.val (at' (unitOn (A := A) S) y) = c * Real.log (Fintype.card A) := by
  rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.val_empty _ y
  · rw [Subsingleton.elim (unitOn (A := A) S) 0]; exact F.zero y

private theorem unit_bool (y : V → P) :
    F.val (at' (unitOn (A := Bool) (univ : Finset V)) y) = F.g y * Real.log 2 :=
  (div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm

private theorem unit_pow {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (y : V → P) :
    F.val (at' (unitOn (A := Fin n → A) (univ : Finset V)) y) =
      n * F.val (at' (unitOn (A := A) (univ : Finset V)) y) := by
  rw [← F.congr (tensorPow_unitOn_intEquiv univ n) y, F.pow]

protected theorem unit {A : Type} [Fintype A] [DecidableEq A] (y : V → P) :
    F.val (at' (unitOn (A := A) (univ : Finset V)) y) = F.g y * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · exact F.unitOn_empty _ _ y
  have hq : 0 < Fintype.card A := Fintype.card_pos
  have hg : 0 ≤ F.g y := div_nonneg (F.nonneg _) (Real.log_nonneg one_le_two)
  have hb := F.unit_bool y
  have key : ∀ n : ℕ, |n * (F.val (at' (unitOn (A := A) (univ : Finset V)) y) - F.g y * Real.log (Fintype.card A))| ≤
      F.g y * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card A ^ n)).le
    generalize Nat.log 2 _ = k at h1 h2
    have u1 := F.res (unitOn_mono (A := Fin k → Bool) (B := Fin n → A) univ (by simpa using h1)).res y
    have u2 := F.res (unitOn_mono (A := Fin n → A) (B := Fin (k + 1) → Bool) univ (by simpa using h2)).res y
    rw [F.unit_pow, F.unit_pow, hb] at u1 u2
    have l1 : k * Real.log 2 ≤ n * Real.log (Fintype.card A) := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    have l2 : n * Real.log (Fintype.card A) ≤ (k + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
    have m1 := mul_le_mul_of_nonneg_left l1 hg
    have m2 := mul_le_mul_of_nonneg_left l2 hg
    push_cast at u2 m2
    rw [abs_le]
    constructor <;> linarith
  have := Point.nonpos_of_mul_le fun n => by simpa only [abs_mul, Nat.abs_cast] using key n
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

theorem unitOn_eq {A : Type} [Fintype A] [DecidableEq A] (S : Finset V) (y : V → P) :
    F.val (at' (unitOn (A := A) S) y) = (F.g fun v : S => y v) * Real.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · exact F.unitOn_empty _ _ y
  rw [← F.unit]
  refine le_antisymm (F.le_of_reads Subtype.val _ _ (fun _ _ => 1) (fun _ x => x) (fun z => ?_) y) ?_
  · simp [unitOn]
  · refine (F.push' Subtype.val (unitOn (A := A) (univ : Finset S)) y).symm.trans_le (F.res ?_ y)
    refine Res.sub' (fun v x => if hv : v ∈ S then x ⟨v, hv⟩ else a₀) fun z => ?_
    unfold AbcFoundations.push unitOn
    congr 1
    refine propext ⟨fun H u hu v hv => ?_, fun H u _ v _ => ?_⟩
    · simpa [hu, hv] using H ⟨u, hu⟩ (mem_univ _) ⟨v, hv⟩ (mem_univ _)
    · simpa using H u u.2 v v.2

theorem g_nonneg (y : V → P) : 0 ≤ F.g y := div_nonneg (F.nonneg _) (Real.log_nonneg one_le_two)

theorem g_mono [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y ⊆ Set.range y') :
    F.g y ≤ F.g y' := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [g, F.val_empty, zero_div]; exact F.g_nonneg _
  choose f hf using fun v => h (Set.mem_range_self v)
  obtain rfl : y = y' ∘ f := funext fun v => (hf v).symm
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  rw [← F.push']
  exact F.res (Point.push_unit_res f) y'

theorem g_congr [Fintype V'] [DecidableEq V'] {y : V → P} {y' : V' → P} (h : Set.range y = Set.range y') :
    F.g y = F.g y' := le_antisymm (F.g_mono h.le) (F.g_mono h.ge)
theorem unitOn_pair {A : Type} [Fintype A] [DecidableEq A] (u v : V) (y : V → P) :
    F.val (at' (unitOn (A := A) {u, v}) y) = F.d (y u) (y v) * Real.log (Fintype.card A) := by
  rw [F.unitOn_eq, d, F.g_congr (y' := ![y u, y v])]
  ext p
  simp [eq_comm, or_comm]

protected theorem wireSystem {E : Type} [Fintype E] [DecidableEq E] (en : E → Bool → V) (A : E → Type)
    [∀ e, DecidableEq (A e)] [∀ e, Fintype (A e)] [∀ e, Nonempty (A e)] (y : V → P) : F.val (at' (wireSystem en A) y) =
      ∑ e, F.d (y (en e false)) (y (en e true)) * Real.log (Fintype.card (A e)) := by
  rw [Point.wireSystem_eq]
  refine (F.val_kroneckerPi _ (fun e => unitOn_ne_zero _) y).trans (sum_congr rfl fun e _ => F.unitOn_pair ..)

theorem d_nonneg (p q : P) : 0 ≤ F.d p q := F.g_nonneg _
theorem d_self (p : P) : F.d p p = 0 := by
  rw [d, g, F.onePlace _ _ fun u v => by fin_cases u <;> fin_cases v <;> rfl, zero_div]

theorem d_comm (p q : P) : F.d p q = F.d q p := F.g_congr (by ext; simp [or_comm])

theorem move (T : (∀ v, X v) → ℚ) (y : V → P) (v : V) (q : P) (A : Finset (X v)) (hA : ∀ x, T x ≠ 0 → x v ∈ A) :
    F.val (at' T (Function.update y v q)) ≤ F.val (at' T y) + Real.log A.card * F.d (y v) q := by
  have h := F.res (IsIntegerRestriction.push_update T some v none A hA).res fun w => w.elim q y
  have hy : (fun w : Option V => w.elim q y) ∘ Function.update some v none = Function.update y v q := by
    rw [Function.comp_update]; rfl
  rw [F.push', hy] at h
  refine h.trans ((F.mul_le _ _ _).trans_eq ?_)
  rw [F.push', F.unitOn_pair, Fintype.card_fin, mul_comm]
  rfl

theorem move_all (T : (∀ v, X v) → ℚ) (y y' : V → P) (A : ∀ v, Finset (X v)) (hA : ∀ x, T x ≠ 0 → ∀ v, x v ∈ A v) :
    F.val (at' T y') ≤ F.val (at' T y) + ∑ v, Real.log (A v).card * F.d (y v) (y' v) := by
  have key : ∀ s : Finset V, F.val (at' T (s.piecewise y' y)) ≤
      F.val (at' T y) + ∑ v ∈ s, Real.log (A v).card * F.d (y v) (y' v) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert v s hv ih =>
      have := F.move T (s.piecewise y' y) v (y' v) (A v) fun x hx => hA x hx v
      rw [piecewise_eq_of_notMem _ _ _ hv] at this
      rw [piecewise_insert, sum_insert hv]
      linarith
  simpa using key univ

theorem d_triangle (p q r : P) : F.d p r ≤ F.d p q + F.d q r := by
  have h := F.move (unitOn (A := Bool) (univ : Finset (Fin 2))) ![p, q] 1 r univ fun _ _ => mem_univ _
  have hy : Function.update ![p, q] 1 r = ![p, r] := by ext i; fin_cases i <;> rfl
  rw [hy, F.unit_bool, F.unit_bool] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [d, mul_add, mul_comm] using h

theorem d_le_g (y : V → P) (u v : V) : F.d (y u) (y v) ≤ F.g y := F.g_mono (by simp [Set.insert_subset_iff])

theorem g_le_sum (y : V → P) (p : P) : F.g y ≤ ∑ v, F.d p (y v) := by
  have h := F.move_all (unitOn (A := Bool) (univ : Finset V)) (fun _ => p) y (fun _ => univ) fun _ _ _ => mem_univ _
  rw [F.onePlace _ (fun _ => p) fun _ _ => rfl, F.unit_bool, zero_add, ← mul_sum] at h
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  simpa [mul_comm] using h

private theorem add_le (S T : (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hS : F.val (at' S y) ≤ b)
    (hT : F.val (at' T y) ≤ b) : F.val (at' (S + T) y) ≤ b + F.g y * Real.log 2 := by
  have hu : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.g_nonneg y) (Real.log_nonneg one_le_two)
  by_cases h1 : S = 0
  · rw [h1, zero_add]; linarith
  by_cases h2 : T = 0
  · rw [h2, add_zero]; linarith
  by_cases h3 : S + T = 0
  · rw [h3, F.zero]; linarith [F.nonneg (at' S y)]
  exact (F.add S T y h1 h2 h3).trans (add_le_add (max_le hS hT) (F.unit_bool y).le)

private theorem sum_le_halves {ι : Type} (T : ι → (∀ v, X v) → ℚ) (y : V → P) {b : ℝ} (hb : 0 ≤ b) (m : ℕ)
    (s : Finset ι) (hs : s.card ≤ 2 ^ m) (h : ∀ i ∈ s, F.val (at' (T i) y) ≤ b) :
    F.val (at' (∑ i ∈ s, T i) y) ≤ b + m * (F.g y * Real.log 2) := by
  classical
  induction m generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa [F.zero] using hb
    · obtain rfl : s = {i} := eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => card_le_one.1 hs j hj i hi⟩
      simpa using h
  | succ m ih =>
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (show s.card / 2 ≤ s.card by omega)
    rw [pow_succ] at hs
    rw [← sum_sdiff hts]
    refine (F.add_le _ _ y (ih _ ?_ fun i hi => h i (sdiff_subset hi)) (ih _ ?_ fun i hi => h i (hts hi))).trans_eq ?_
    · rw [card_sdiff_of_subset hts]; omega
    · omega
    · push_cast; ring

theorem exp_add_le (S T : (∀ v, X v) → ℚ) (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) (hS : S ≠ 0)
    (hT : T ≠ 0) : Real.exp (F.val (at' (S + T) y) / G) ≤
      Real.exp (F.val (at' S y) / G) + Real.exp (F.val (at' T y) / G) := by
  have ha := F.nonneg (at' S y)
  have hb := F.nonneg (at' T y)
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [F.val_empty]
  set α := Real.exp (F.val (at' S y) / G) with hα
  set β := Real.exp (F.val (at' T y) / G) with hβ
  have hα1 : 1 ≤ α := Real.one_le_exp (by positivity)
  have hβ1 : 1 ≤ β := Real.one_le_exp (by positivity)
  have hg := F.g_nonneg y
  refine SpectralPoints.le_of_pow (C := 2) 1 (by positivity) fun n => ?_
  obtain ⟨W, hW, hres⟩ := Point.exists_types S T n
  have hpow : 1 ≤ (α + β) ^ n := one_le_pow₀ (by linarith)
  have hWk : ∀ k ∈ range (n + 1), F.val (at' (W k) y) ≤ G * Real.log ((α + β) ^ n) := fun k hk => by
    have hC : (1 : ℝ) ≤ n.choose k := by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (mem_range.1 hk))
    have h1 := (F.res (hres k) y).trans ((F.mul_le _ _ y).trans (add_le_add_right (F.mul_le _ _ y) _))
    rw [F.unit, F.pow, F.pow, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] at h1
    have h2 : α ^ k * β ^ (n - k) * n.choose k ≤ (α + β) ^ n := by
      rw [add_pow]
      exact single_le_sum (f := fun k => α ^ k * β ^ (n - k) * n.choose k) (fun _ _ => by positivity) hk
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, hα, hβ, Real.log_exp, Real.log_exp, mul_add, mul_add, mul_left_comm G, mul_left_comm G,
      mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_right hG (Real.log_nonneg hC)
    linarith
  have h5 := F.sum_le_halves W y (mul_nonneg h0.le (Real.log_nonneg hpow)) (Nat.log 2 (n + 1) + 1) (range (n + 1))
    (by rw [card_range]; exact (Nat.lt_pow_succ_log_self one_lt_two _).le) hWk
  have h6 : (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
    have := Nat.pow_log_le_self 2 n.succ_ne_zero
    rw [pow_succ']
    gcongr
    exact_mod_cast this
  generalize Nat.log 2 (n + 1) + 1 = m at h5 h6
  rw [← hW, F.pow] at h5
  have h7 : n * (F.val (at' (S + T) y) / G) ≤ Real.log (2 ^ m) + Real.log ((α + β) ^ n) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (Real.log_nonneg one_le_two)) m.cast_nonneg
    rw [← mul_div_assoc, div_le_iff₀ h0, Real.log_pow 2]
    linarith
  rw [← Real.exp_nat_mul, pow_one]
  refine (Real.exp_le_exp.2 h7).trans ?_
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  gcongr

theorem exp_sum_le {ι : Type} (s : Finset ι) (hs : s.Nonempty) (T : ι → (∀ v, X v) → ℚ) (y : V → P) {G : ℝ}
    (hG : F.g y ≤ G) (h0 : 0 < G) :
    Real.exp (F.val (at' (∑ i ∈ s, T i) y) / G) ≤ ∑ i ∈ s, Real.exp (F.val (at' (T i) y) / G) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi _ ih =>
    rw [sum_cons, sum_cons]
    refine le_trans ?_ (add_le_add_right ih _)
    by_cases h1 : T i = 0
    · rw [h1, zero_add]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    by_cases h2 : ∑ i ∈ s, T i = 0
    · rw [h2, add_zero]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    exact F.exp_add_le _ _ y hG h0 h1 h2

private theorem val_eq_zero_of_g (T : (∀ v, X v) → ℚ) {y : V → P} (hg : F.g y = 0) : F.val (at' T y) = 0 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.val_empty T y
  have := F.res (Res.unit T id fun x _ => ⟨x, rfl⟩) y
  rw [F.unit, hg, zero_mul] at this
  exact le_antisymm this (F.nonneg _)

theorem sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → F.val (at' (T i) y) ≤ s) (h0 : ∑ i, T i ≠ 0) :
    F.val (at' (∑ i, T i) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hs : 0 ≤ s := (F.nonneg _).trans (h i₀ hi₀)
  have h' : ∀ i, F.val (at' (T i) y) ≤ s := fun i => by
    by_cases hi : T i = 0
    · rwa [hi, F.zero]
    · exact h i hi
  rcases (F.g_nonneg y).eq_or_lt with hg | hg
  · rw [F.val_eq_zero_of_g _ hg.symm, ← hg, zero_mul, add_zero]; exact hs
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  have h1 := (F.exp_sum_le univ ⟨i₀, mem_univ _⟩ T y le_rfl hg).trans
    (sum_le_card_nsmul _ _ (Real.exp (s / F.g y)) fun i _ =>
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h' i) hg.le))
  rw [card_univ, nsmul_eq_mul, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hg, add_mul,
    div_mul_cancel₀ _ hg.ne'] at h1
  linarith

theorem val_tensorDirectSum_le {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, F.val (at' (T i) y) ≤ s) :
    F.val (at' (tensorDirectSum T) y) ≤ s + F.g y * Real.log (Fintype.card ι) := by
  obtain ⟨S, hS, hres⟩ := directSum_eq_sum_intRestriction T
  rw [hS]
  by_cases h0 : ∑ i, S i = 0
  · rw [h0, F.zero]
    exact add_nonneg hs (mul_nonneg (F.g_nonneg y) (Real.log_natCast_nonneg _))
  · exact F.sum_le S y (fun i _ => (F.res (hres i).res y).trans (h i)) h0

theorem val_le_val_directSum {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    (T : ∀ i, (∀ v, W i v) → ℚ) (y : V → P) (i : ι) : F.val (at' (T i) y) ≤ F.val (at' (tensorDirectSum T) y) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.val_empty, F.val_empty]
  · exact F.res (IsIntegerRestriction.intRestriction_directSum T i).res y

theorem move_nats {x : Placed P} {N r : ℝ} (hN : x.NatsLe N) (y' : x.V → P) (hr : 0 ≤ r)
    (h : ∀ v, F.d (x.y v) (y' v) ≤ r) : F.val { x with y := y' } ≤ F.val x + r * N := by
  obtain ⟨A, hA, hN⟩ := hN
  refine (F.move_all x.T x.y y' A hA).trans (add_le_add le_rfl ?_)
  refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (Real.log_natCast_nonneg _)) ?_
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hN hr

theorem le_nats {x : Placed P} {N r : ℝ} (hN : x.NatsLe N) (p : P) (hr : 0 ≤ r) (h : ∀ v, F.d p (x.y v) ≤ r) :
    F.val x ≤ r * N := by
  have := F.move_nats (x := at' x.T fun _ => p) hN x.y hr h
  rwa [F.onePlace x.T (fun _ => p) fun _ _ => rfl, zero_add] at this

def comap (f : Q → P) : PFun Q where
  val x := F.val { x with y := f ∘ x.y }
  zero y := F.zero _
  mono S T y := F.mono S T _
  mul S T y := F.mul S T _
  push h T y := F.push h T _
  add S T y := F.add S T _
  onePlace T y h := F.onePlace T _ fun u v => congrArg f (h u v)

@[simp] theorem comap_val (f : Q → P) (T : (∀ v, X v) → ℚ) (y : V → Q) :
    (F.comap f).val (at' T y) = F.val (at' T (f ∘ y)) := rfl
@[simp] theorem comap_g (f : Q → P) (y : V → Q) : (F.comap f).g y = F.g (f ∘ y) := rfl
@[simp] theorem comap_d (f : Q → P) (p q : Q) : (F.comap f).d p q = F.d (f p) (f q) := by
  have : f ∘ ![p, q] = ![f p, f q] := by ext i; fin_cases i <;> rfl
  simp only [d, comap_g, this]
theorem Mod.comap {O : ThresholdClass} {F : PFun P} (h : F.Mod O) (f : Q → P) : (F.comap f).Mod O :=
  fun S T _ => h S T _

def scale (c : ℝ) (hc : 0 ≤ c) : PFun P where
  val x := c * F.val x
  zero y := by rw [F.zero, mul_zero]
  mono S T y h h0 := mul_le_mul_of_nonneg_left (F.mono S T y h h0) hc
  mul S T y hS hT := by rw [F.mul S T y hS hT, mul_add]
  push h T y h0 := by rw [F.push h T y h0]
  add S T y hS hT h := by
    have := mul_le_mul_of_nonneg_left (F.add S T y hS hT h) hc
    rwa [mul_add, mul_max_of_nonneg _ _ hc] at this
  onePlace T y h := by rw [F.onePlace T y h, mul_zero]

@[simp] theorem scale_val (c : ℝ) (hc : 0 ≤ c) (x : Placed P) : (F.scale c hc).val x = c * F.val x := rfl
@[simp] theorem scale_g (c : ℝ) (hc : 0 ≤ c) (y : V → P) : (F.scale c hc).g y = c * F.g y := mul_div_assoc ..
@[simp] theorem scale_d (c : ℝ) (hc : 0 ≤ c) (p q : P) : (F.scale c hc).d p q = c * F.d p q := F.scale_g ..
theorem Mod.scale {O : ThresholdClass} {F : PFun P} (h : F.Mod O) (c : ℝ) (hc : 0 ≤ c) : (F.scale c hc).Mod O :=
  fun S T y hS hT hS' hT' H => mul_le_mul_of_nonneg_left (h S T y hS hT hS' hT' H) hc

theorem exists_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (G : ι → PFun P) (f : Placed P → ℝ)
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (f x))) :
    ∃ F : PFun P, F.val = f ∧ ∀ O, (∀ᶠ i in l, (G i).Mod O) → F.Mod O := by
  refine ⟨⟨f, fun y => ?_, fun S T y H hS => ?_, fun S T y hS hT => ?_, fun e T y hT => ?_,
    fun S T y hS hT hST => ?_, fun T y hy => ?_⟩, rfl, fun O hO V X Y _ _ _ _ S T y hS hT hS0 hT0 H => ?_⟩
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (h _) fun i => (G i).mono S T y H hS
  · exact tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((G i).mul S T y hS hT).symm)
  · exact tendsto_nhds_unique (h _) ((h _).congr fun i => ((G i).push e T y hT).symm)
  · exact le_of_tendsto_of_tendsto' (h _) (((h _).max (h _)).add (h _)) fun i => (G i).add S T y hS hT hST
  · exact tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => ((G i).onePlace T y hy).symm)
  · exact le_of_tendsto_of_tendsto (h _) (h _) (hO.mono fun i hi => hi S T y hS hT hS0 hT0 H)

theorem exists_ultralimit₂ {ι : Type*} (𝒰 : Ultrafilter ι) (G : ι → PFun P)
    (h : ∀ p q, ∃ b, ∀ᶠ i in (𝒰 : Filter ι), (G i).d p q ≤ b) :
    ∃ F : PFun P, (∀ x, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 (F.val x))) ∧
      ∀ O, (∀ᶠ i in (𝒰 : Filter ι), (G i).Mod O) → F.Mod O := by
  choose b hb using h
  have bdd : ∀ x : Placed P, ∃ B, ∀ᶠ i in (𝒰 : Filter ι), (G i).val x ≤ B := fun x => by
    rcases isEmpty_or_nonempty x.V with hV | ⟨⟨v₀⟩⟩
    · exact ⟨0, .of_forall fun i => ((G i).val_empty x.T x.y).le⟩
    refine ⟨(∑ v, |b (x.y v₀) (x.y v)|) * x.nats, ?_⟩
    filter_upwards [eventually_all.2 fun v => hb (x.y v₀) (x.y v)] with i hi
    refine (G i).le_nats x.natsLe_nats (x.y v₀) (sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
    exact ((hi v).trans (le_abs_self _)).trans
      (single_le_sum (f := fun v => |b (x.y v₀) (x.y v)|) (fun _ _ => abs_nonneg _) (mem_univ v))
  have lim : ∀ x : Placed P, ∃ a, Tendsto (fun i => (G i).val x) 𝒰 (𝓝 a) := fun x => by
    obtain ⟨B, hB⟩ := bdd x
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := 0) (b := B)).ultrafilter_le_nhds (𝒰.map fun i => (G i).val x)
      (le_principal_iff.2 (hB.mono fun i hi => ⟨(G i).nonneg x, hi⟩))
    exact ⟨a, ha⟩
  choose f hf using lim
  obtain ⟨F, rfl, hF⟩ := exists_of_tendsto G f hf
  exact ⟨F, hf, hF⟩

theorem tendsto_d {ι : Type*} {l : Filter ι} {G : ι → PFun P} {F : PFun P}
    (h : ∀ x, Tendsto (fun i => (G i).val x) l (𝓝 (F.val x))) (p q : P) :
    Tendsto (fun i => (G i).d p q) l (𝓝 (F.d p q)) := (h _).div_const _

open Classical in
noncomputable def toSpectralPoint (y : V → P) (G : ℝ) (T : SpectralPoints.BundledTensor ℚ V) : ℝ :=
  if T.f = 0 then 0 else Real.exp (F.val (at' T.f y) / G)

private theorem toSpectralPoint_of_ne_zero (y : V → P) (G : ℝ) {T : SpectralPoints.BundledTensor ℚ V} (hT : T.f ≠ 0) :
    F.toSpectralPoint y G T = Real.exp (F.val (at' T.f y) / G) := ite_eq_right hT

private theorem toSpectralPoint_zero (y : V → P) (G : ℝ) {A : Type} [Fintype A] :
    F.toSpectralPoint y G (SpectralPoints.tn (0 : (V → A) → ℚ)) = 0 := ite_eq_left rfl

theorem isSpectralPoint_toSpectralPoint [Inhabited V] (y : V → P) {G : ℝ} (hG : F.g y ≤ G) (h0 : 0 < G) : SpectralPoints.Sp (F.toSpectralPoint y G) := by
  have nn : ∀ T, 0 ≤ F.toSpectralPoint y G T := fun T => by
    unfold toSpectralPoint; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
  have le : ∀ T : SpectralPoints.BundledTensor ℚ V, F.toSpectralPoint y G T ≤ Real.exp (F.val (at' T.f y) / G) := fun T => by
    unfold toSpectralPoint; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  refine ⟨⟨fun S T H => ?_, fun X _ S T => ?_, fun X _ => F.toSpectralPoint_zero y G⟩, ?_, fun S T => ?_⟩
  · by_cases hS : S.f = 0
    · rw [toSpectralPoint, ite_eq_left hS]; exact nn T
    · rw [F.toSpectralPoint_of_ne_zero y G hS, F.toSpectralPoint_of_ne_zero y G (Res.ne_zero H hS)]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (F.res H y) h0.le)
  · by_cases hS : S = 0
    · rw [hS, zero_add, F.toSpectralPoint_zero, zero_add]
    by_cases hT : T = 0
    · rw [hT, add_zero, F.toSpectralPoint_zero, add_zero]
    rw [F.toSpectralPoint_of_ne_zero y G (T := SpectralPoints.tn S) hS, F.toSpectralPoint_of_ne_zero y G (T := SpectralPoints.tn T) hT]
    exact (le _).trans (F.exp_add_le S T y hG h0 hS hT)
  · rw [F.toSpectralPoint_of_ne_zero y G (T := 1) Point.one_ne_zero']
    exact (congrArg (fun a => Real.exp (a / G)) (F.val_one y)).trans (by simp)
  · by_cases h : S.f = 0 ∨ T.f = 0
    · have : (S * T).f = 0 := funext fun z => by
        show S.f _ * T.f _ = 0
        rcases h with h | h <;> simp [h]
      rw [toSpectralPoint, ite_eq_left this]
      rcases h with h | h <;> simp [toSpectralPoint, h]
    · obtain ⟨hS, hT⟩ := not_or.1 h
      rw [F.toSpectralPoint_of_ne_zero y G hS, F.toSpectralPoint_of_ne_zero y G hT, F.toSpectralPoint_of_ne_zero y G (T := S * T) (kronecker_ne_zero₂ hS hT),
        ← Real.exp_add, ← add_div, ← F.mul _ _ y hS hT]
      rfl

theorem d_toSpectralPoint [Inhabited V] (y : V → P) {G : ℝ} (h0 : 0 < G) (u v : V) :
    SpectralPoints.d (F.toSpectralPoint y G) u v = F.d (y u) (y v) / G := by
  have h : SpectralPoints.uni ℚ Bool u v v = unitOn {u, v} := funext fun z => by
    simp [SpectralPoints.uni, SpectralPoints.ind_eq, Point.unitOn_pair_apply]
  rw [SpectralPoints.d, SpectralPoints.g, h, F.toSpectralPoint_of_ne_zero y G (T := SpectralPoints.tn (unitOn {u, v})) (unitOn_ne_zero _), Real.log_exp,
    F.unitOn_pair, Fintype.card_bool, Nat.cast_ofNat, div_right_comm,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

theorem exists_of_spectralPoint [Fintype P] [DecidableEq P] [Inhabited P] {φ : SpectralPoints.BundledTensor ℚ P → ℝ} (h : SpectralPoints.Sp φ) :
    ∃ F : PFun P, ∀ x : Placed P, F.val x = Real.log (φ (SpectralPoints.tn (AbcFoundations.push x.y x.T))) := ⟨Point.ofSpectralPoint h, fun _ => rfl⟩

end PFun

end AbcFoundations
