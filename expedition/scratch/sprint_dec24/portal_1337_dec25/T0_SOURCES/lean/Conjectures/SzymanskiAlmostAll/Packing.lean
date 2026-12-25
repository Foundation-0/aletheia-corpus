import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Fin

/-!
# A random packing of weighted routes

This file proves the packing theorem behind the almost-all routing bound for
hypercube permutations (`results/szymanski-almost-all/PROOF.md`, sections 2 to 5).

`I` is a finite set of labelled routes, `s E` the set of resources used by the
route `E`, and `w0 E` its initial fractional weight.  The written proof runs a
continuous-time random process.  Here the process is a finite Markov chain with
time step `δ`; the identity for the probability that a fixed route is selected is
then exact, and the drift estimates acquire only errors of order `δ ^ 2`.
-/

namespace SzymanskiRouting

open Finset

variable {I ρ : Type*} [Fintype I] [Fintype ρ] [DecidableEq I] [DecidableEq ρ]

/-- The parameters of the process. -/
structure Setup (I ρ : Type*) [Fintype I] [Fintype ρ] [DecidableEq I] [DecidableEq ρ] where
  /-- the resources used by a route -/
  s : I → Finset ρ
  /-- the initial weight of a route -/
  w0 : I → ℝ
  /-- the large parameter (the dimension of the cube) -/
  x : ℝ

namespace Setup

variable (P : Setup I ρ)

/-- The exponent `γ = 10⁻⁶`. -/
noncomputable def γ : ℝ := 1 / 1000000

/-- The individual barrier `L = 1 + n ^ (-γ)`. -/
noncomputable def L : ℝ := 1 + P.x ^ (-γ)

/-- The initial joint load of two resources. -/
def d (a b : ρ) : ℝ :=
  if a = b then 0 else ∑ E, if a ∈ P.s E ∧ b ∈ P.s E then P.w0 E else 0

/-- The pair barrier `B_{ab}`. -/
noncomputable def B (a b : ρ) : ℝ := P.x ^ (1 / 5 : ℝ) * P.d a b + P.x ^ (-3 : ℝ)

/-- The current load of a resource. -/
def D (w : I → ℝ) (a : ρ) : ℝ := ∑ E, if a ∈ P.s E then w E else 0

/-- The current joint load of two resources. -/
def D2 (w : I → ℝ) (a b : ρ) : ℝ :=
  if a = b then 0 else ∑ E, if a ∈ P.s E ∧ b ∈ P.s E then w E else 0

/-- The support of an event: nothing, a route event or a dummy event. -/
def sup : Option (I ⊕ ρ) → Finset ρ
  | none => ∅
  | some (.inl E) => P.s E
  | some (.inr a) => {a}

/-- The rate of a route event or a dummy event. -/
noncomputable def rate (w : I → ℝ) : I ⊕ ρ → ℝ
  | .inl E => w E
  | .inr a => P.L - P.D w a

/-- The total rate of the events whose support meets `U`. -/
noncomputable def R (w : I → ℝ) (U : Finset ρ) : ℝ :=
  ∑ y : I ⊕ ρ, if Disjoint (P.sup (some y)) U then 0 else P.rate w y

/-- The one-step transition probabilities. -/
noncomputable def pr (δ : ℝ) (w : I → ℝ) : Option (I ⊕ ρ) → ℝ
  | none => 1 - δ * ∑ y, P.rate w y
  | some y => δ * P.rate w y

/-- The weights after an event, before barrier discards. -/
noncomputable def upd (δ : ℝ) (w : I → ℝ) (Y : Option (I ⊕ ρ)) (E : I) : ℝ :=
  if Disjoint (P.sup Y) (P.s E) then w E * ((1 - δ * P.L) / (1 - δ * P.R w (P.s E))) else 0

/-- A route contributes to an exceeded barrier. -/
def bad (w : I → ℝ) (E : I) : Prop :=
  (∃ a ∈ P.s E, P.L < P.D w a) ∨ ∃ a ∈ P.s E, ∃ b ∈ P.s E, P.B a b < P.D2 w a b

open scoped Classical in
/-- Barrier discards. -/
noncomputable def clean (w : I → ℝ) (E : I) : ℝ := if P.bad w E then 0 else w E

/-- The next state. -/
noncomputable def next (δ : ℝ) (w : I → ℝ) (Y : Option (I ⊕ ρ)) : I → ℝ :=
  P.clean (P.upd δ w Y)

/-- The route selected by an event. -/
def pick : Option (I ⊕ ρ) → Finset I
  | some (.inl E) => {E}
  | _ => ∅

/-- The expectation of `f (selected routes)` after `k` steps. -/
noncomputable def Ex (δ : ℝ) : ℕ → (I → ℝ) → (Finset I → ℝ) → ℝ
  | 0, _, f => f ∅
  | k + 1, w, f => ∑ Y, P.pr δ w Y * Ex δ k (P.next δ w Y) (fun C => f (pick Y ∪ C))

/-- An admissible state. -/
structure Good (w : I → ℝ) : Prop where
  nonneg : ∀ E, 0 ≤ w E
  le_L : ∀ a, P.D w a ≤ P.L
  le_B : ∀ a b, P.D2 w a b ≤ P.B a b

/-- The structural hypotheses on the routes. -/
structure Base : Prop where
  one_le : 1 ≤ P.x
  ne : ∀ E, (P.s E).Nonempty
  w0_nonneg : ∀ E, 0 ≤ P.w0 E
  load : ∀ a, P.D P.w0 a ≤ 1

/-- A uniform bound on all rates. -/
noncomputable def K (_P : Setup I ρ) : ℝ := 2 * Fintype.card ρ + 2

variable {P}

theorem K_ge_two : 2 ≤ P.K := by
  have : (0 : ℝ) ≤ Fintype.card ρ := Nat.cast_nonneg _
  unfold K; linarith

theorem Base.x_pos (h : P.Base) : 0 < P.x := lt_of_lt_of_le one_pos h.one_le

theorem Base.L_le_two (h : P.Base) : P.L ≤ 2 := by
  have : P.x ^ (-γ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h.one_le (by unfold γ; norm_num)
  unfold L; linarith

theorem Base.one_le_L (h : P.Base) : 1 ≤ P.L := by
  have : 0 ≤ P.x ^ (-γ) := Real.rpow_nonneg h.x_pos.le _
  unfold L; linarith

theorem D_nonneg {w : I → ℝ} (hw : ∀ E, 0 ≤ w E) (a : ρ) : 0 ≤ P.D w a :=
  sum_nonneg fun E _ => by split <;> simp [hw]

theorem D2_nonneg {w : I → ℝ} (hw : ∀ E, 0 ≤ w E) (a b : ρ) : 0 ≤ P.D2 w a b := by
  unfold D2
  split
  · exact le_rfl
  · exact sum_nonneg fun E _ => by split <;> simp [hw]

theorem D_mono {w w' : I → ℝ} (h : ∀ E, w E ≤ w' E) (a : ρ) : P.D w a ≤ P.D w' a :=
  sum_le_sum fun E _ => by split <;> simp [h]

theorem D2_mono {w w' : I → ℝ} (h : ∀ E, w E ≤ w' E) (a b : ρ) : P.D2 w a b ≤ P.D2 w' a b := by
  unfold D2
  split
  · exact le_rfl
  · exact sum_le_sum fun E _ => by split <;> simp [h]

theorem d_nonneg (h : P.Base) (a b : ρ) : 0 ≤ P.d a b :=
  D2_nonneg (P := P) h.w0_nonneg a b

theorem B_pos (h : P.Base) (a b : ρ) : 0 < P.B a b := by
  have h1 : 0 ≤ P.x ^ (1 / 5 : ℝ) * P.d a b :=
    mul_nonneg (Real.rpow_nonneg h.x_pos.le _) (d_nonneg h a b)
  have h2 : 0 < P.x ^ (-3 : ℝ) := Real.rpow_pos_of_pos h.x_pos _
  unfold B; linarith

theorem d_le_B (h : P.Base) (a b : ρ) : P.d a b ≤ P.B a b := by
  have h1 : 1 ≤ P.x ^ (1 / 5 : ℝ) := Real.one_le_rpow h.one_le (by norm_num)
  have h2 : 0 ≤ P.x ^ (-3 : ℝ) := Real.rpow_nonneg h.x_pos.le _
  have h3 := le_mul_of_one_le_left (d_nonneg h a b) h1
  unfold B; linarith

theorem good_w0 (h : P.Base) : P.Good P.w0 :=
  ⟨h.w0_nonneg, fun a => (h.load a).trans h.one_le_L, fun a b => d_le_B h a b⟩

theorem rate_nonneg {w : I → ℝ} (hw : P.Good w) (y : I ⊕ ρ) : 0 ≤ P.rate w y := by
  cases y with
  | inl E => exact hw.nonneg E
  | inr a => exact sub_nonneg.2 (hw.le_L a)

theorem R_nonneg {w : I → ℝ} (hw : P.Good w) (U : Finset ρ) : 0 ≤ P.R w U :=
  sum_nonneg fun y _ => by split <;> simp [rate_nonneg hw]

theorem R_mono {w : I → ℝ} (hw : P.Good w) {U V : Finset ρ} (hUV : U ⊆ V) :
    P.R w U ≤ P.R w V := by
  refine sum_le_sum fun y _ => ?_
  by_cases h1 : Disjoint (P.sup (some y)) V
  · rw [ite_eq_left h1, ite_eq_left (h1.mono_right hUV)]
  · rw [ite_eq_right h1]
    split
    · exact rate_nonneg hw y
    · exact le_rfl

/-- The total rate of the events meeting one resource is exactly `L`. -/
theorem R_singleton (w : I → ℝ) (a : ρ) : P.R w {a} = P.L := by
  unfold R
  rw [Fintype.sum_sum_type]
  have h1 : (∑ E, if Disjoint (P.sup (some (.inl E))) {a} then 0 else P.rate w (.inl E))
      = P.D w a := by
    refine sum_congr rfl fun E _ => ?_
    simp [sup, rate, ite_not]
  have h2 : (∑ b, if Disjoint (P.sup (some (.inr b))) {a} then 0 else P.rate w (.inr b))
      = P.L - P.D w a := by
    rw [sum_eq_single a]
    · simp [sup, rate]
    · intro b _ hb
      exact ite_eq_left (by simp [sup, hb])
    · simp
  rw [h1, h2]; ring

theorem R_union_le {w : I → ℝ} (hw : P.Good w) (U V : Finset ρ) :
    P.R w (U ∪ V) ≤ P.R w U + P.R w V := by
  unfold R
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have hr := rate_nonneg hw y
  simp only [disjoint_union_right]
  by_cases h1 : Disjoint (P.sup (some y)) U <;>
    by_cases h2 : Disjoint (P.sup (some y)) V <;> simp [h1, h2, hr]

theorem R_le_card {w : I → ℝ} (hw : P.Good w) (U : Finset ρ) : P.R w U ≤ U.card * P.L := by
  induction U using Finset.induction_on with
  | empty => simp [R]
  | insert a U ha ih =>
    rw [insert_eq, card_union_of_disjoint (by simpa using ha)]
    refine (R_union_le hw _ _).trans ?_
    rw [R_singleton]
    push_cast [card_singleton]
    nlinarith

theorem L_le_R {w : I → ℝ} (hw : P.Good w) {U : Finset ρ} (hU : U.Nonempty) :
    P.L ≤ P.R w U := by
  obtain ⟨a, ha⟩ := hU
  rw [← R_singleton w a]
  exact R_mono hw (singleton_subset_iff.2 ha)

theorem R_le_K (h : P.Base) {w : I → ℝ} (hw : P.Good w) (U : Finset ρ) : P.R w U ≤ P.K := by
  refine (R_le_card hw U).trans ?_
  have h1 : (U.card : ℝ) ≤ Fintype.card ρ := by exact_mod_cast card_le_univ U
  have h2 := h.L_le_two
  have h3 := h.one_le_L
  unfold K
  nlinarith [Nat.cast_nonneg (α := ℝ) U.card]

theorem sum_rate_eq_R (h : P.Base) (w : I → ℝ) : ∑ y, P.rate w y = P.R w univ := by
  refine sum_congr rfl fun y _ => ?_
  rw [ite_eq_right]
  rw [disjoint_left]
  push Not
  cases y with
  | inl E =>
    obtain ⟨a, ha⟩ := h.ne E
    exact ⟨a, ha, mem_univ a⟩
  | inr a => exact ⟨a, mem_singleton_self a, mem_univ a⟩

/-- The time step is small. -/
structure Small (δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ * P.K ≤ 1 / 2

theorem Small.δL (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) : δ * P.L ≤ 1 / 2 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hδ.pos.le) hδ.le
  have := h.L_le_two
  have := P.K_ge_two
  linarith

theorem Small.δR (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (U : Finset ρ) : δ * P.R w U ≤ 1 / 2 :=
  le_trans (mul_le_mul_of_nonneg_left (R_le_K h hw U) hδ.pos.le) hδ.le

theorem pr_nonneg (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (Y : Option (I ⊕ ρ)) : 0 ≤ P.pr δ w Y := by
  cases Y with
  | none =>
    have := hδ.δR h hw univ
    rw [← sum_rate_eq_R h] at this
    simp only [pr]; linarith
  | some y => exact mul_nonneg hδ.pos.le (rate_nonneg hw y)

theorem sum_pr (δ : ℝ) (w : I → ℝ) : ∑ Y, P.pr δ w Y = 1 := by
  rw [Fintype.sum_option]
  simp only [pr, ← mul_sum]
  ring

theorem upd_nonneg (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (Y : Option (I ⊕ ρ)) (E : I) : 0 ≤ P.upd δ w Y E := by
  unfold upd
  split
  · have h1 := hδ.δR h hw (P.s E)
    have h2 := hδ.δL h
    exact mul_nonneg (hw.nonneg E) (div_nonneg (by linarith) (by linarith))
  · exact le_rfl

theorem clean_le {w : I → ℝ} (hw : ∀ E, 0 ≤ w E) (E : I) : P.clean w E ≤ w E := by
  unfold clean
  split
  · exact hw E
  · exact le_rfl

theorem clean_nonneg {w : I → ℝ} (hw : ∀ E, 0 ≤ w E) (E : I) : 0 ≤ P.clean w E := by
  unfold clean
  split
  · exact le_rfl
  · exact hw E

theorem good_clean (h : P.Base) {w : I → ℝ} (hw : ∀ E, 0 ≤ w E) : P.Good (P.clean w) := by
  refine ⟨clean_nonneg hw, fun a => ?_, fun a b => ?_⟩
  · by_cases ha : P.L < P.D w a
    · have : P.D (P.clean w) a = 0 := by
        refine sum_eq_zero fun E _ => ?_
        split
        · rename_i haE
          exact ite_eq_left (Or.inl ⟨a, haE, ha⟩)
        · rfl
      rw [this]
      exact le_trans zero_le_one h.one_le_L
    · exact (D_mono (clean_le hw) a).trans (not_lt.1 ha)
  · by_cases hab : P.B a b < P.D2 w a b
    · have : P.D2 (P.clean w) a b = 0 := by
        unfold D2
        split
        · rfl
        refine sum_eq_zero fun E _ => ?_
        split
        · rename_i haE
          exact ite_eq_left (Or.inr ⟨a, haE.1, b, haE.2, hab⟩)
        · rfl
      rw [this]
      exact (B_pos h a b).le
    · exact (D2_mono (clean_le hw) a b).trans (not_lt.1 hab)

theorem good_next (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (Y : Option (I ⊕ ρ)) : P.Good (P.next δ w Y) :=
  good_clean h (upd_nonneg h hδ hw Y)

theorem next_eq_zero {δ : ℝ} {w : I → ℝ} {Y : Option (I ⊕ ρ)} {E : I}
    (hE : w E = 0 ∨ ¬ Disjoint (P.sup Y) (P.s E)) : P.next δ w Y E = 0 := by
  have : P.upd δ w Y E = 0 := by
    unfold upd
    split
    · rcases hE with hE | hE
      · rw [hE, zero_mul]
      · exact absurd ‹_› hE
    · rfl
  unfold next clean
  split
  · rfl
  · exact this

/-! ### The law of the selected routes -/

theorem Ex_const (δ : ℝ) (c : ℝ) (k : ℕ) (w : I → ℝ) : P.Ex δ k w (fun _ => c) = c := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp only [Ex, ih, ← sum_mul, sum_pr, one_mul]

theorem Ex_sum {ι : Type*} (δ : ℝ) (t : Finset ι) (k : ℕ) (w : I → ℝ)
    (f : ι → Finset I → ℝ) :
    P.Ex δ k w (fun C => ∑ i ∈ t, f i C) = ∑ i ∈ t, P.Ex δ k w (f i) := by
  induction k generalizing w f with
  | zero => rfl
  | succ k ih =>
    simp only [Ex]
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    rw [← mul_sum]
    exact congrArg _ (ih _ _)

theorem Ex_mul (δ : ℝ) (c : ℝ) (k : ℕ) (w : I → ℝ) (f : Finset I → ℝ) :
    P.Ex δ k w (fun C => c * f C) = c * P.Ex δ k w f := by
  induction k generalizing w f with
  | zero => rfl
  | succ k ih =>
    simp only [Ex]
    rw [mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    rw [ih]; ring

theorem Ex_nonneg (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (k : ℕ) {w : I → ℝ}
    (hw : P.Good w) {f : Finset I → ℝ} (hf : ∀ C, 0 ≤ f C) : 0 ≤ P.Ex δ k w f := by
  induction k generalizing w f with
  | zero => exact hf _
  | succ k ih =>
    exact sum_nonneg fun Y _ => mul_nonneg (pr_nonneg h hδ hw Y)
      (ih (good_next h hδ hw Y) fun C => hf _)

/-- The routes of `C` use disjoint sets of resources. -/
def Packed (P : Setup I ρ) (C : Finset I) : Prop :=
  (C : Set I).PairwiseDisjoint P.s

/-- Only disjoint families of available routes are ever selected. -/
theorem Ex_congr (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (k : ℕ) {w : I → ℝ}
    (hw : P.Good w) {f g : Finset I → ℝ}
    (hfg : ∀ C, P.Packed C → (∀ E ∈ C, w E ≠ 0) → f C = g C) :
    P.Ex δ k w f = P.Ex δ k w g := by
  induction k generalizing w f g with
  | zero => exact hfg ∅ (by simp [Packed]) (by simp)
  | succ k ih =>
    refine sum_congr rfl fun Y _ => ?_
    rcases eq_or_ne (P.pr δ w Y) 0 with hY | hY
    · rw [hY, zero_mul, zero_mul]
    congr 1
    refine ih (good_next h hδ hw Y) fun C hC hC0 => ?_
    have hsurv : ∀ E ∈ C, w E ≠ 0 ∧ Disjoint (P.sup Y) (P.s E) := by
      intro E hE
      constructor
      · exact fun h0 => hC0 E hE (next_eq_zero (Or.inl h0))
      · by_contra hd
        exact hC0 E hE (next_eq_zero (Or.inr hd))
    match Y, hY, hsurv with
    | none, _, hs =>
      simp only [pick, empty_union]
      exact hfg C hC fun E hE => (hs E hE).1
    | some (.inr a), _, hs =>
      simp only [pick, empty_union]
      exact hfg C hC fun E hE => (hs E hE).1
    | some (.inl F), hY, hs =>
      simp only [pick]
      have hF : w F ≠ 0 := by
        intro h0
        exact hY (by simp [pr, rate, h0])
      refine hfg _ ?_ ?_
      · unfold Packed
        rw [coe_union, coe_singleton, Set.singleton_union]
        refine Set.PairwiseDisjoint.insert hC fun E hE _ => ?_
        exact (hs E hE).2
      · intro E hE
        rcases mem_union.1 hE with hE | hE
        · rw [mem_singleton.1 hE]; exact hF
        · exact (hs E hE).1

/-! ### Protecting a fixed route -/

/-- The transition probabilities when the events meeting `F` are suppressed. -/
noncomputable def q (P : Setup I ρ) (δ : ℝ) (F : I) (w : I → ℝ) (Y : Option (I ⊕ ρ)) : ℝ :=
  if Disjoint (P.sup Y) (P.s F) then P.pr δ w Y / (1 - δ * P.R w (P.s F)) else 0

theorem q_nonneg (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (F : I) (Y : Option (I ⊕ ρ)) : 0 ≤ P.q δ F w Y := by
  unfold q
  split
  · have := hδ.δR h hw (P.s F)
    exact div_nonneg (pr_nonneg h hδ hw Y) (by linarith)
  · exact le_rfl

theorem sum_pr_disjoint (δ : ℝ) (F : I) (w : I → ℝ) :
    ∑ Y, (if Disjoint (P.sup Y) (P.s F) then P.pr δ w Y else 0)
      = 1 - δ * P.R w (P.s F) := by
  have h1 : ∑ Y, P.pr δ w Y
      - ∑ Y, (if Disjoint (P.sup Y) (P.s F) then P.pr δ w Y else 0)
      = δ * P.R w (P.s F) := by
    rw [← sum_sub_distrib, Fintype.sum_option, R, mul_sum]
    have : P.sup none = ∅ := rfl
    rw [this, ite_eq_left (disjoint_empty_left _), sub_self, zero_add]
    refine sum_congr rfl fun y _ => ?_
    split <;> simp [pr]
  rw [sum_pr] at h1
  linarith

theorem sum_q (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (F : I) : ∑ Y, P.q δ F w Y = 1 := by
  have hpos : 0 < 1 - δ * P.R w (P.s F) := by
    have := hδ.δR h hw (P.s F); linarith
  have : ∑ Y, P.q δ F w Y
      = (∑ Y, if Disjoint (P.sup Y) (P.s F) then P.pr δ w Y else 0)
        / (1 - δ * P.R w (P.s F)) := by
    rw [sum_div]
    refine sum_congr rfl fun Y _ => ?_
    unfold q
    split <;> simp
  rw [this, sum_pr_disjoint, div_self hpos.ne']

open scoped Classical in
/-- Survival of `F` for `k` steps in the modified law. -/
noncomputable def Sv (P : Setup I ρ) (δ : ℝ) (F : I) : ℕ → (I → ℝ) → ℝ
  | 0, _ => 1
  | k + 1, w => ∑ Y, P.q δ F w Y *
      (if P.bad (P.upd δ w Y) F then 0 else Sv P δ F k (P.next δ w Y))

open scoped Classical in
/-- The expected discounted time for which `F` stays available in the modified law. -/
noncomputable def Ht (P : Setup I ρ) (δ : ℝ) (F : I) : ℕ → (I → ℝ) → ℝ
  | 0, _ => 0
  | k + 1, w => δ + (1 - δ * P.L) * ∑ Y, P.q δ F w Y *
      (if P.bad (P.upd δ w Y) F then 0 else Ht P δ F k (P.next δ w Y))

/-- The probability that `F` is selected is its weight times the discounted
survival time in the modified law. -/
theorem Ex_mem_eq (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (F : I) (k : ℕ) {w : I → ℝ}
    (hw : P.Good w) :
    P.Ex δ k w (fun C => if F ∈ C then 1 else 0) = w F * P.Ht δ F k w := by
  classical
  induction k generalizing w with
  | zero => simp [Ex, Ht]
  | succ k ih =>
    have hterm : ∀ Y, P.pr δ w Y *
        P.Ex δ k (P.next δ w Y) (fun C => if F ∈ pick Y ∪ C then 1 else 0)
        = (if Y = some (.inl F) then δ * w F else 0)
          + w F * ((1 - δ * P.L) * (P.q δ F w Y *
            (if P.bad (P.upd δ w Y) F then 0 else P.Ht δ F k (P.next δ w Y)))) := by
      intro Y
      by_cases hY : Y = some (.inl F)
      · subst hY
        have hnd : ¬ Disjoint (P.sup (some (.inl F))) (P.s F) := by
          change ¬ Disjoint (P.s F) (P.s F)
          rw [disjoint_self, bot_eq_empty, ← Ne, ← nonempty_iff_ne_empty]
          exact h.ne F
        have h1 : (fun C : Finset I => if F ∈ pick (some (.inl F) : Option (I ⊕ ρ)) ∪ C
            then (1 : ℝ) else 0) = fun _ => 1 := by
          funext C
          simp [pick]
        have hq : P.q δ F w (some (.inl F)) = 0 := ite_eq_right hnd
        rw [h1, Ex_const, hq]
        simp [pr, rate]
      rw [ite_eq_right hY, zero_add]
      by_cases hd : Disjoint (P.sup Y) (P.s F)
      swap
      · have hq : P.q δ F w Y = 0 := ite_eq_right hd
        rw [hq]
        have : P.Ex δ k (P.next δ w Y) (fun C => if F ∈ pick Y ∪ C then 1 else 0)
            = P.Ex δ k (P.next δ w Y) (fun _ => 0) := by
          refine Ex_congr h hδ k (good_next h hδ hw Y) fun C _ hC => ?_
          rw [ite_eq_right]
          intro hmem
          rcases mem_union.1 hmem with hm | hm
          · match Y, hY, hm with
            | some (.inl G), hY, hm =>
              simp only [pick, mem_singleton] at hm
              exact hY (by rw [hm])
          · exact hC F hm (next_eq_zero (Or.inr hd))
        rw [this, Ex_const]
        ring
      have hpick : ∀ C : Finset I, (F ∈ pick Y ∪ C) ↔ F ∈ C := by
        intro C
        rw [mem_union, or_iff_right]
        intro hm
        match Y, hY, hm with
        | some (.inl G), hY, hm =>
          simp only [pick, mem_singleton] at hm
          exact hY (by rw [hm])
      simp only [hpick]
      rw [ih (good_next h hδ hw Y)]
      have hpos : 0 < 1 - δ * P.R w (P.s F) := by
        have := hδ.δR h hw (P.s F); linarith
      have hq : P.q δ F w Y = P.pr δ w Y / (1 - δ * P.R w (P.s F)) := ite_eq_left hd
      rw [hq]
      by_cases hb : P.bad (P.upd δ w Y) F
      · have : P.next δ w Y F = 0 := ite_eq_left hb
        rw [this, ite_eq_left hb]
        ring
      · have : P.next δ w Y F = w F * ((1 - δ * P.L) / (1 - δ * P.R w (P.s F))) := by
          unfold next clean
          rw [ite_eq_right hb]
          exact ite_eq_left hd
        rw [this, ite_eq_right hb]
        ring
    change ∑ Y, P.pr δ w Y * P.Ex δ k (P.next δ w Y)
      (fun C => if F ∈ pick Y ∪ C then 1 else 0) = _
    rw [sum_congr rfl fun Y _ => hterm Y, sum_add_distrib, Fintype.sum_ite_eq' , ← mul_sum,
      ← mul_sum]
    simp only [Ht]
    ring

theorem Sv_nonneg (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (F : I) (k : ℕ) {w : I → ℝ}
    (hw : P.Good w) : 0 ≤ P.Sv δ F k w := by
  induction k generalizing w with
  | zero => exact zero_le_one
  | succ k ih =>
    refine sum_nonneg fun Y _ => mul_nonneg (q_nonneg h hδ hw F Y) ?_
    split
    · exact le_rfl
    · exact ih (good_next h hδ hw Y)

theorem Sv_le_one (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (F : I) (k : ℕ) {w : I → ℝ}
    (hw : P.Good w) : P.Sv δ F k w ≤ 1 := by
  induction k generalizing w with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← sum_q h hδ hw F]
    refine sum_le_sum fun Y _ => mul_le_of_le_one_right (q_nonneg h hδ hw F Y) ?_
    split
    · exact zero_le_one
    · exact ih (good_next h hδ hw Y)

theorem Sv_succ_le (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (F : I) (k : ℕ) {w : I → ℝ}
    (hw : P.Good w) : P.Sv δ F (k + 1) w ≤ P.Sv δ F k w := by
  induction k generalizing w with
  | zero => exact Sv_le_one h hδ F 1 hw
  | succ k ih =>
    refine sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left ?_ (q_nonneg h hδ hw F Y)
    split
    · exact le_rfl
    · exact ih (good_next h hδ hw Y)

theorem Sv_anti (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (F : I) {w : I → ℝ}
    (hw : P.Good w) : Antitone fun k => P.Sv δ F k w :=
  antitone_nat_of_succ_le fun k => Sv_succ_le h hδ F k hw

/-- The discounted time after `k` steps. -/
noncomputable def disc (P : Setup I ρ) (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => δ + (1 - δ * P.L) * disc P δ k

theorem disc_nonneg (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (k : ℕ) : 0 ≤ P.disc δ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have := hδ.δL h
    exact add_nonneg hδ.pos.le (mul_nonneg (by linarith) ih)

theorem L_mul_disc (δ : ℝ) (k : ℕ) : P.L * P.disc δ k = 1 - (1 - δ * P.L) ^ k := by
  induction k with
  | zero => simp [disc]
  | succ k ih =>
    rw [disc, pow_succ]
    linear_combination (1 - δ * P.L) * ih

theorem disc_mul_Sv_le_Ht (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (F : I) (k : ℕ)
    {w : I → ℝ} (hw : P.Good w) : P.disc δ k * P.Sv δ F k w ≤ P.Ht δ F k w := by
  classical
  induction k generalizing w with
  | zero => simp [disc, Ht]
  | succ k ih =>
    have h1 : 0 ≤ 1 - δ * P.L := by have := hδ.δL h; linarith
    have h2 : P.disc δ k * P.Sv δ F (k + 1) w
        ≤ ∑ Y, P.q δ F w Y *
          (if P.bad (P.upd δ w Y) F then 0 else P.Ht δ F k (P.next δ w Y)) := by
      simp only [Sv]
      rw [mul_sum]
      refine sum_le_sum fun Y _ => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (q_nonneg h hδ hw F Y)
      split
      · rw [mul_zero]
      · exact ih (good_next h hδ hw Y)
    have h3 := Sv_le_one h hδ F (k + 1) hw
    have h4 := mul_le_mul_of_nonneg_left h3 hδ.pos.le
    have h5 := mul_le_mul_of_nonneg_left h2 h1
    change (δ + (1 - δ * P.L) * P.disc δ k) * P.Sv δ F (k + 1) w
      ≤ δ + (1 - δ * P.L) * _
    nlinarith

/-- A supermartingale bound for the modified law: a family of potentials that
is at least one when `F` is discarded bounds the discard probability. -/
theorem one_sub_Sv_le (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) (F : I)
    {β : Type*} (t : Finset β) (Φ : β → ℕ → (I → ℝ) → ℝ)
    (hnn : ∀ b ∈ t, ∀ k w, (∀ E, 0 ≤ w E) → 0 ≤ Φ b k w)
    (hmono : ∀ b ∈ t, ∀ k w w', (∀ E, 0 ≤ w E) → (∀ E, w E ≤ w' E) → Φ b k w ≤ Φ b k w')
    (hdrift : ∀ b ∈ t, ∀ k w, P.Good w →
      ∑ Y, P.q δ F w Y * Φ b k (P.upd δ w Y) ≤ Φ b (k + 1) w)
    (hbad : ∀ k w, (∀ E, 0 ≤ w E) → P.bad w F → ∃ b ∈ t, 1 ≤ Φ b k w)
    (k : ℕ) {w : I → ℝ} (hw : P.Good w) : 1 - P.Sv δ F k w ≤ ∑ b ∈ t, Φ b k w := by
  classical
  induction k generalizing w with
  | zero =>
    simp only [Sv, sub_self]
    exact sum_nonneg fun b hb => hnn b hb 0 w hw.nonneg
  | succ k ih =>
    have h1 : 1 - P.Sv δ F (k + 1) w = ∑ Y, P.q δ F w Y *
        (1 - if P.bad (P.upd δ w Y) F then 0 else P.Sv δ F k (P.next δ w Y)) := by
      simp only [Sv, mul_sub, mul_one, sum_sub_distrib, sum_q h hδ hw F]
    rw [h1]
    refine le_trans (sum_le_sum (g := fun Y => ∑ b ∈ t, P.q δ F w Y * Φ b k (P.upd δ w Y))
      fun Y _ => ?_) ?_
    · rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (q_nonneg h hδ hw F Y)
      have hu := upd_nonneg h hδ hw Y
      split
      · rename_i hb
        obtain ⟨b, hbt, hb1⟩ := hbad k _ hu hb
        rw [sub_zero]
        exact hb1.trans (single_le_sum (f := fun b => Φ b k (P.upd δ w Y))
          (fun c hc => hnn c hc k _ hu) hbt)
      · refine (ih (good_next h hδ hw Y)).trans (sum_le_sum fun b hb => ?_)
        exact hmono b hb k _ _ (clean_nonneg hu) (clean_le hu)
    · rw [sum_comm]
      exact sum_le_sum fun b hb => hdrift b hb k w hw

end Setup

end SzymanskiRouting
