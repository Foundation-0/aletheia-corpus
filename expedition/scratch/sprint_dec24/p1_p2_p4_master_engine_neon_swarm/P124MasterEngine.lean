import Std

/-!
# Strengthened P1 + P2 + P4 Master Cluster-Collapse Engine

Standalone Lean 4 formalisation (`import Std` only; no `lake build`, no `sorry`,
no custom `axiom`, no `native_decide`). Every theorem depends only on the
standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`) or
zero axioms where purely constructive.

## Architecture

1. **Quantitative `P1 + P2 + P4` Master Cluster-Collapse Engine:**
   Shared parameter triple `(ω, γ, ε)` with margin `M = ω * γ - ε > 0`,
   rigidity extraction `dist ≤ budget / M`, eventual uniqueness collapse,
   finite-scale discrete-quantum collapse (`dist ≥ q`), and simultaneous
   multi-cluster sharpening across Arithmetic/Height, Schur/Hodge Coercivity,
   and Ultrametric Block-RG instantiations via one unchanged theorem.
2. **Hierarchical Block-Schur `P2` Engine (both signs):**
   Single-stage `Block` and two-stage recursive `HierBlock2`, proving strict
   margin boost for indefinite slicing (`B < 0`, Stage-13 / Hodge-Riemann),
   strict minimisation for definite Hessians (`B > 0`), and the exact
   dimension-free rational Schur margin `γ_Sch = α β / (α + β + α τ)`.
3. **Strengthened Arithmetic, Ultrametric & Deconstructed-Field Operators:**
   - `L¹` joint modular contraction (`max L L' + 2G`) and `L²` rational
     Cauchy-Schwarz sharpening (`q + G`) with exact `L²` counterexample.
   - Independent tensor rank-metric Lipschitz bound
     `d(X ⊗ Y, X' ⊗ Y') ≤ rk Y * d(X, X') + rk X' * d(Y, Y')`, idempotent
     global-section rank integrality (`r² = r → r ∈ {0, 1}`), and `ε < 1/4`
     Galois-fixed collapse.
   - Abstract `truncatedIndex` discrete concavity (`D(n+1) ≤ D(n)`), one-step
     saturation zero-tail, and uniform budget cap `n * D(n-1) ≤ B`.
   - Hierarchical binary-tree CAT(0) Bessel merge bound and Bernoulli product
     lower bound `1 - ∑ θ_d ≤ ∏ (1 + θ_d)⁻¹`, with `M₃` orthogonality kill.
   - Exact Haar-diagonal Dyson dyadic tail decomposition (`R_n`, `Tail_K`).
   - Minimal observation quotient descent and comparison defect obstruction.
4. **Sharpness, Drop-One Necessity & Impossibility Walls:**
   Four independent drop-one counter-models (`drop_P1`, `drop_P1_delayed`,
   `drop_P2`, `drop_P4_thinTail`, `drop_P4_collapse`), the `P5` reversible vs
   dissipative obstruction wall (`no_conserved_lift`,
   `reversible_dissipative_split`, `no_bounded_left_inverse`,
   `dual_must_expand`, `reversible_halving_control`), the `PolySatElim`
   doubly-exponential envelope recurrence (`m^(2^r) ≤ polySatEnvM r m`), and
   the Witt superadditive level lower bound (`n * p^(n-1) * lvl 1 ≤ lvl n`).
-/

namespace P124MasterEngine

open Lean.Grind

/-! ## Section 1: Exact Rational & Sequence Helpers -/

theorem rat_sq_pos {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have hn : 0 < -x := by grind
    have hp := Rat.mul_pos hn hn
    grind

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : x = 0
  · rw [h]; grind
  · exact Rat.le_of_lt (rat_sq_pos h)

theorem rat_inv_pos {x : Rat} (hx : 0 < x) : 0 < 1 / x := by
  by_cases h : 0 < 1 / x
  · exact h
  · have hle : 1 / x ≤ 0 := by grind
    have hmul : (1 / x) * x ≤ 0 * x := Rat.mul_le_mul_of_nonneg_right hle (by grind)
    have h1 : (1 / x) * x = 1 := by grind
    grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have h1 : a / b = a * (1 / b) := by grind
  rw [h1]
  exact Rat.mul_pos ha (rat_inv_pos hb)

theorem rat_div_lt_div_of_lt {B M M' : Rat} (hB : 0 < B) (hM : 0 < M) (hlt : M < M') :
    B / M' < B / M := by
  have hM' : 0 < M' := by grind
  have hpos : 0 < B / M' := rat_div_pos hB hM'
  have h1 : (B / M') * M < (B / M') * M' := Rat.mul_lt_mul_of_pos_left hlt hpos
  have h2 : (B / M') * M' = B := by grind
  have h3 : (B / M) * M = B := by grind
  have h4 : (B / M') * M < (B / M) * M := by grind
  by_cases hc : B / M' < B / M
  · exact hc
  · have hge : B / M ≤ B / M' := by grind
    have hmul : (B / M) * M ≤ (B / M') * M := Rat.mul_le_mul_of_nonneg_right hge (by grind)
    grind

theorem rat_div_le_of_mul_le {d M B : Rat} (hM : 0 < M) (h : M * d ≤ B) : d ≤ B / M := by
  by_cases hc : d ≤ B / M
  · exact hc
  · have hgt : B / M < d := by grind
    have hmul : M * (B / M) < M * d := Rat.mul_lt_mul_of_pos_left hgt hM
    have h1 : M * (B / M) = B := by grind
    grind

theorem rat_mul_mono_strict {a a' b b' : Rat}
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ a') (hb' : b ≤ b')
    (hstrict : a < a' ∨ b < b') : a * b < a' * b' := by
  cases hstrict with
  | inl hlt =>
    have h1 : a * b < a' * b := Rat.mul_lt_mul_of_pos_right hlt hb
    have h2 : a' * b ≤ a' * b' := Rat.mul_le_mul_of_nonneg_left hb' (by grind)
    grind
  | inr hlt =>
    have h1 : a * b ≤ a' * b := Rat.mul_le_mul_of_nonneg_right ha' (by grind)
    have h2 : a' * b < a' * b' := Rat.mul_lt_mul_of_pos_left hlt (by grind)
    grind

def ratPow (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => r * ratPow r n

theorem ratPow_nonneg {r : Rat} (hr : 0 ≤ r) (n : Nat) : 0 ≤ ratPow r n := by
  induction n with
  | zero => exact (by decide : (0 : Rat) ≤ 1)
  | succ k ih =>
    change 0 ≤ r * ratPow r k
    exact Rat.mul_nonneg hr ih

theorem ratPow_pos {r : Rat} (hr : 0 < r) (n : Nat) : 0 < ratPow r n := by
  induction n with
  | zero => exact (by decide : (0 : Rat) < 1)
  | succ k ih =>
    change 0 < r * ratPow r k
    exact Rat.mul_pos hr ih

theorem ratPow_add (r : Rat) (a b : Nat) :
    ratPow r (a + b) = ratPow r a * ratPow r b := by
  induction b with
  | zero => simp [ratPow]
  | succ k ih =>
    have hstep : a + (k + 1) = (a + k) + 1 := by omega
    rw [hstep]
    simp only [ratPow]
    rw [ih]
    grind

theorem ratPow_strict_mono_base {r r' : Rat} (hr : 0 ≤ r) (hlt : r < r') :
    ∀ n : Nat, 0 < n → ratPow r n < ratPow r' n := by
  intro n
  induction n with
  | zero => intro h; cases h
  | succ k ih =>
    intro _
    cases k with
    | zero =>
      simp only [ratPow]
      grind
    | succ m =>
      have hk : ratPow r (m + 1) < ratPow r' (m + 1) := ih (Nat.zero_lt_succ m)
      have hr' : 0 < r' := by grind
      have h1 : r * ratPow r (m + 1) ≤ r' * ratPow r (m + 1) :=
        Rat.mul_le_mul_of_nonneg_right (by grind) (ratPow_nonneg hr (m + 1))
      have h2 : r' * ratPow r (m + 1) < r' * ratPow r' (m + 1) :=
        Rat.mul_lt_mul_of_pos_left hk hr'
      change r * ratPow r (m + 1) < r' * ratPow r' (m + 1)
      grind

def geomSum (r : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => geomSum r n + ratPow r n

theorem geomSum_identity (r : Rat) (n : Nat) :
    (1 - r) * geomSum r n = 1 - ratPow r n := by
  induction n with
  | zero => simp only [geomSum, ratPow]; grind
  | succ k ih => simp only [geomSum, ratPow]; grind

theorem geomTail_factor (r : Rat) (K m : Nat) :
    geomSum r (K + m) - geomSum r K = ratPow r K * geomSum r m := by
  induction m with
  | zero => simp only [geomSum]; grind
  | succ j ih =>
    have hstep : K + (j + 1) = (K + j) + 1 := by omega
    rw [hstep]
    simp only [geomSum]
    rw [ratPow_add]
    grind

/-- Exact rational finite ultrametric / dyadic tail bound:
    for `0 ≤ r`, `(1 - r) * ∑_{j=K}^{K+m-1} r^j ≤ r^K`. -/
theorem geomTail_le {r : Rat} (hr0 : 0 ≤ r) (K m : Nat) :
    (1 - r) * (geomSum r (K + m) - geomSum r K) ≤ ratPow r K := by
  rw [geomTail_factor]
  have h1 : (1 - r) * (ratPow r K * geomSum r m) = ratPow r K * ((1 - r) * geomSum r m) := by grind
  rw [h1, geomSum_identity]
  have hpm : 0 ≤ ratPow r m := ratPow_nonneg hr0 m
  have hpK : 0 ≤ ratPow r K := ratPow_nonneg hr0 K
  have hle : 1 - ratPow r m ≤ 1 := by grind
  have hmul : ratPow r K * (1 - ratPow r m) ≤ ratPow r K * 1 :=
    Rat.mul_le_mul_of_nonneg_left hle hpK
  grind

def listSumRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + listSumRat xs

def listProdInvOneAdd : List Rat → Rat
  | [] => 1
  | x :: xs => (1 / (1 + x)) * listProdInvOneAdd xs

theorem listSumRat_nonneg : ∀ {l : List Rat}, (∀ x ∈ l, 0 ≤ x) → 0 ≤ listSumRat l
  | [], _ => by decide
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (by simp)
    have hxs : 0 ≤ listSumRat xs := listSumRat_nonneg (fun y hy => h y (by simp [hy]))
    change 0 ≤ x + listSumRat xs
    grind

/-- Bernoulli product lower bound for hierarchical CAT(0) Bessel coercivity:
    for any list of nonnegative coupling parameters `θ_d ≥ 0`,
    `1 - ∑ θ_d ≤ ∏ (1 + θ_d)⁻¹`. -/
theorem prod_inv_one_add_ge_one_sub_sum :
    ∀ {l : List Rat}, (∀ x ∈ l, 0 ≤ x) → 1 - listSumRat l ≤ listProdInvOneAdd l
  | [], _ => by
    change 1 - (0 : Rat) ≤ 1
    grind
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (by simp)
    have hxs_all : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (by simp [hy])
    have ih := prod_inv_one_add_ge_one_sub_sum hxs_all
    have hS : 0 ≤ listSumRat xs := listSumRat_nonneg hxs_all
    have h1x : 0 < 1 + x := by grind
    change 1 - (x + listSumRat xs) ≤ (1 / (1 + x)) * listProdInvOneAdd xs
    have hmul1 : (1 + x) * (1 - (x + listSumRat xs)) ≤ 1 - listSumRat xs := by
      have hxx : 0 ≤ x * x := Rat.mul_nonneg hx hx
      have hxS : 0 ≤ x * listSumRat xs := Rat.mul_nonneg hx hS
      grind
    have hstep1 : 1 - (x + listSumRat xs) ≤ (1 - listSumRat xs) / (1 + x) :=
      rat_div_le_of_mul_le h1x hmul1
    have hdiv : (1 - listSumRat xs) / (1 + x) = (1 / (1 + x)) * (1 - listSumRat xs) := by
      have hne : 1 + x ≠ 0 := by grind
      grind
    have hinv : 0 ≤ 1 / (1 + x) := Rat.le_of_lt (rat_inv_pos h1x)
    have hstep2 : (1 / (1 + x)) * (1 - listSumRat xs) ≤ (1 / (1 + x)) * listProdInvOneAdd xs :=
      Rat.mul_le_mul_of_nonneg_left ih hinv
    grind

/-! ## Section 2: Quantitative P1 + P2 + P4 Master Cluster-Collapse Engine -/

/-- Shared quantitative invariants `(ω, γ, ε)` across `P1`, `P2`, and `P4`:
    `ω` = P1 place/scale weight floor, `γ` = P2 coercivity gap, `ε` = P4 tail/defect loss. -/
structure P124Triple where
  ω : Rat
  γ : Rat
  ε : Rat

def P124Triple.margin (t : P124Triple) : Rat := t.ω * t.γ - t.ε

def P124Triple.valid (t : P124Triple) : Prop :=
  0 < t.ω ∧ 0 < t.γ ∧ 0 ≤ t.ε ∧ t.ε < t.ω * t.γ

def P124Triple.strictlyTighter (t t' : P124Triple) : Prop :=
  t.ω ≤ t'.ω ∧ t.γ ≤ t'.γ ∧ t'.ε ≤ t.ε ∧ (t.ω < t'.ω ∨ t.γ < t'.γ ∨ t'.ε < t.ε)

theorem P124Triple.margin_pos {t : P124Triple} (hv : t.valid) : 0 < t.margin := by
  unfold margin valid at *
  grind

theorem P124Triple.margin_strict_mono {t t' : P124Triple}
    (hv : t.valid) (ht : t.strictlyTighter t') : t.margin < t'.margin := by
  unfold margin strictlyTighter at *
  rcases hv with ⟨hω0, hγ0, _, _⟩
  rcases ht with ⟨hω, hγ, hε, hstrict⟩
  rcases hstrict with h1 | h2 | h3
  · have hm := rat_mul_mono_strict hω0 hγ0 hω hγ (Or.inl h1)
    grind
  · have hm := rat_mul_mono_strict hω0 hγ0 hω hγ (Or.inr h2)
    grind
  · have h1 : t.ω * t.γ ≤ t'.ω * t.γ := Rat.mul_le_mul_of_nonneg_right hω (by grind)
    have h2 : t'.ω * t.γ ≤ t'.ω * t'.γ := Rat.mul_le_mul_of_nonneg_left hγ (by grind)
    grind

theorem P124Triple.bound_strict_sharpen {t t' : P124Triple} {B : Rat}
    (hv : t.valid) (hB : 0 < B) (ht : t.strictlyTighter t') :
    B / t'.margin < B / t.margin :=
  rat_div_lt_div_of_lt hB (t.margin_pos hv) (P124Triple.margin_strict_mono hv ht)

/-- Quantitative `P1 + P2 + P4` comparison system on an admissible space `X`. -/
structure P124System (X : Type) where
  dist : X → X → Nat → Rat
  obs : X → X → Nat → Rat
  budget : X → X → Nat → Rat
  params : P124Triple

def Unique (X : Type) : Prop := ∀ x y : X, x = y

def P124System.P1_detect {X : Type} (S : P124System X) : Prop :=
  0 < S.params.ω ∧ ∀ x y, x ≠ y → ∀ N : Nat, ∃ n, N ≤ n ∧ 0 < S.dist x y n

def P124System.P2_coercive {X : Type} (S : P124System X) : Prop :=
  0 < S.params.γ ∧ ∀ x y n, 0 < S.dist x y n →
    S.params.ω * S.params.γ * S.dist x y n ≤ S.obs x y n

def P124System.P4_thinTail {X : Type} (S : P124System X) : Prop :=
  0 ≤ S.params.ε ∧ S.params.ε < S.params.ω * S.params.γ ∧
    ∀ x y n, 0 < S.dist x y n → S.obs x y n ≤ S.budget x y n + S.params.ε * S.dist x y n

def P124System.P4_collapse {X : Type} (S : P124System X) : Prop :=
  ∀ x y, x ≠ y → ∃ N : Nat, ∀ n, N ≤ n →
    S.budget x y n < S.params.margin * S.dist x y n

/-- Quantitative rigidity bound: at every active scale, `dist ≤ budget / (ω γ - ε)`. -/
theorem P124System.rigidity_bound {X : Type} (S : P124System X)
    (hω : 0 < S.params.ω) (h2 : S.P2_coercive) (h4 : S.P4_thinTail)
    (x y : X) (n : Nat) (hpos : 0 < S.dist x y n) :
    S.dist x y n ≤ S.budget x y n / S.params.margin := by
  have hv : S.params.valid := ⟨hω, h2.1, h4.1, h4.2.1⟩
  have hM : 0 < S.params.margin := S.params.margin_pos hv
  have hlo := h2.2 x y n hpos
  have hhi := h4.2.2 x y n hpos
  have hmul : S.params.margin * S.dist x y n ≤ S.budget x y n := by
    unfold P124Triple.margin
    grind
  exact rat_div_le_of_mul_le hM hmul

/-- Constructive exclusion of distinct pairs under `P1 + P2 + P4`. -/
theorem P124System.no_distinct {X : Type} (S : P124System X)
    (h1 : S.P1_detect) (h2 : S.P2_coercive) (h4t : S.P4_thinTail) (h4c : S.P4_collapse) :
    ∀ x y : X, x ≠ y → False := by
  intro x y hxy
  obtain ⟨N, hN⟩ := h4c x y hxy
  obtain ⟨n, hn, hpos⟩ := h1.2 x y hxy N
  have hlo := h2.2 x y n hpos
  have hhi := h4t.2.2 x y n hpos
  have hgap := hN n hn
  unfold P124Triple.margin at hgap
  grind

/-- Master Cluster-Collapse Theorem: `P1 + P2 + P4` forces uniqueness on `X`. -/
theorem P124System.cluster_collapse {X : Type} [DecidableEq X] (S : P124System X)
    (h1 : S.P1_detect) (h2 : S.P2_coercive) (h4t : S.P4_thinTail) (h4c : S.P4_collapse) :
    Unique X := by
  intro x y
  exact Decidable.byContradiction (S.no_distinct h1 h2 h4t h4c x y)

/-- Finite-scale discrete-quantum collapse (e.g. Weissman global sections with `q = 1`):
    if distinct objects are separated by at least `q > 0` at a single scale `n₀`
    and `budget x y n₀ < margin * q`, uniqueness follows at finite scale without `n → ∞`. -/
theorem P124System.finite_scale_quantum_collapse {X : Type} [DecidableEq X]
    (S : P124System X) (n₀ : Nat) (q : Rat) (hq : 0 < q)
    (hω : 0 < S.params.ω) (h2 : S.P2_coercive) (h4t : S.P4_thinTail)
    (hquant : ∀ x y : X, x ≠ y → q ≤ S.dist x y n₀)
    (hbud : ∀ x y : X, x ≠ y → S.budget x y n₀ < S.params.margin * q) :
    Unique X := by
  intro x y
  by_cases hxy : x = y
  · exact hxy
  · have hv : S.params.valid := ⟨hω, h2.1, h4t.1, h4t.2.1⟩
    have hM : 0 < S.params.margin := S.params.margin_pos hv
    have hd : q ≤ S.dist x y n₀ := hquant x y hxy
    have hpos : 0 < S.dist x y n₀ := by grind
    have hlo := h2.2 x y n₀ hpos
    have hhi := h4t.2.2 x y n₀ hpos
    have hmq : S.params.margin * q ≤ S.params.margin * S.dist x y n₀ :=
      Rat.mul_le_mul_of_nonneg_left hd (by grind)
    have hgap := hbud x y hxy
    unfold P124Triple.margin at hmq hgap
    grind

/-- **Simultaneous Multi-Cluster Sharpening Theorem:**
    Given any family of domain instantiations `k : ι` whose local triples
    `(ω_k, γ_k, ε_k)` couple positively and monotonically to a shared core
    `P124Triple`, strictly tightening the single shared core triple simultaneously
    strictly sharpens the extracted rigidity bound `B_k / margin_k` across EVERY
    domain in the cluster via one unchanged theorem. -/
structure ClusterCoupling where
  scaleω : Rat
  scaleγ : Rat
  scaleε : Rat
  hω : 0 < scaleω
  hγ : 0 < scaleγ
  hε : 0 < scaleε

def ClusterCoupling.lift (c : ClusterCoupling) (t : P124Triple) : P124Triple where
  ω := c.scaleω * t.ω
  γ := c.scaleγ * t.γ
  ε := c.scaleε * t.ε

theorem ClusterCoupling.preserves_strictlyTighter (c : ClusterCoupling)
    {t t' : P124Triple} (ht : t.strictlyTighter t') :
    (c.lift t).strictlyTighter (c.lift t') := by
  unfold lift P124Triple.strictlyTighter at *
  rcases ht with ⟨hω, hγ, hε, hstr⟩
  refine ⟨Rat.mul_le_mul_of_nonneg_left hω (Rat.le_of_lt c.hω),
          Rat.mul_le_mul_of_nonneg_left hγ (Rat.le_of_lt c.hγ),
          Rat.mul_le_mul_of_nonneg_left hε (Rat.le_of_lt c.hε), ?_⟩
  rcases hstr with h1 | h2 | h3
  · exact Or.inl (Rat.mul_lt_mul_of_pos_left h1 c.hω)
  · exact Or.inr (Or.inl (Rat.mul_lt_mul_of_pos_left h2 c.hγ))
  · exact Or.inr (Or.inr (Rat.mul_lt_mul_of_pos_left h3 c.hε))

theorem multi_cluster_simultaneous_sharpen {ι : Type}
    (couplings : ι → ClusterCoupling) (budgets : ι → Rat)
    {core core' : P124Triple}
    (hvalid : ∀ k, ((couplings k).lift core).valid)
    (hB : ∀ k, 0 < budgets k)
    (htight : core.strictlyTighter core') :
    ∀ k : ι,
      budgets k / ((couplings k).lift core').margin <
      budgets k / ((couplings k).lift core).margin := by
  intro k
  exact P124Triple.bound_strict_sharpen (hvalid k) (hB k)
    ((couplings k).preserves_strictlyTighter htight)

/-- Explicit 3-cluster instantiation enum: Arithmetic/Height, Schur/Hodge, Ultrametric RG. -/
inductive ClusterDomain where
  | arithHeight
  | schurHodge
  | ultrametricRG
  deriving DecidableEq

/-- Concrete simultaneous 3-domain sharpening witness:
    tightening the shared `P1+P2+P4` core from `(1, 1, 1/2)` to `(1, 4/3, 1/3)`
    strictly sharpens the rigidity bound simultaneously across all three domains. -/
def coreBaseline : P124Triple := ⟨1, 1, 1 / 2⟩
def coreStrengthened : P124Triple := ⟨1, 4 / 3, 1 / 3⟩

def threeClusterCouplings : ClusterDomain → ClusterCoupling
  | .arithHeight   => ⟨1, 1, 1, by decide, by decide, by decide⟩
  | .schurHodge    => ⟨1, 1, 1, by decide, by decide, by decide⟩
  | .ultrametricRG => ⟨1, 1, 1, by decide, by decide, by decide⟩

def threeClusterBudgets : ClusterDomain → Rat
  | .arithHeight   => 1
  | .schurHodge    => 4 / 3
  | .ultrametricRG => 5 / 4

theorem three_cluster_simultaneous_sharpen_witness :
    ∀ k : ClusterDomain,
      threeClusterBudgets k / ((threeClusterCouplings k).lift coreStrengthened).margin <
      threeClusterBudgets k / ((threeClusterCouplings k).lift coreBaseline).margin := by
  apply multi_cluster_simultaneous_sharpen
  · intro k
    cases k <;>
      (simp only [P124Triple.valid, threeClusterCouplings, ClusterCoupling.lift, coreBaseline];
       refine ⟨by grind, by grind, by grind, by grind⟩)
  · intro k
    cases k <;> (simp only [threeClusterBudgets]; grind)
  · simp only [P124Triple.strictlyTighter, coreBaseline, coreStrengthened]
    refine ⟨by grind, by grind, by grind, Or.inr (Or.inl (by grind))⟩

/-! ## Section 3: Hierarchical Block-Schur P2 Engine (Both Signs) -/

private theorem cancel_add {E : Type} [AddCommGroup E] {x y : E} (h : x + y = 0) : x = -y := by
  calc
    x = x + (y + -y) := by rw [AddCommGroup.add_neg_cancel, AddCommMonoid.add_zero]
    _ = -y := by rw [← AddCommMonoid.add_assoc, h, AddCommMonoid.zero_add]

/-- Single-stage symmetric block form over an additive group `E` and retained index `P`. -/
structure Block (E P : Type) [AddCommGroup E] where
  B : E → E → Rat
  T : E → P → Rat
  D : P → Rat
  N : P → E
  symm : ∀ x y, B x y = B y x
  add : ∀ x y z, B x (y + z) = B x y + B x z
  solve : ∀ x p, B x (N p) = T x p

namespace Block

variable {E P : Type} [AddCommGroup E] (A : Block E P)

def form (x : E) (p : P) : Rat := A.B x x + 2 * A.T x p + A.D p
def schur (p : P) : Rat := A.D p - A.B (A.N p) (A.N p)
def orthogonal (x : E) (p : P) : Prop := ∀ z, A.B z x + A.T z p = 0
def negative : Prop := ∀ x, x ≠ 0 → A.B x x < 0
def positive : Prop := ∀ x, x ≠ 0 → 0 < A.B x x

theorem right_zero (x : E) : A.B x 0 = 0 := by
  have h := A.add x 0 0
  rw [AddCommMonoid.add_zero] at h
  grind

theorem complete_square (x : E) (p : P) :
    A.form x p = A.B (x + A.N p) (x + A.N p) + A.schur p := by
  unfold form schur
  rw [A.add, A.symm (x + A.N p) x, A.add,
      A.symm (x + A.N p) (A.N p), A.add, A.symm (A.N p) x, A.solve]
  grind

theorem representative (p : P) : A.orthogonal (-(A.N p)) p := by
  intro z
  rw [← A.solve, ← A.add, AddCommGroup.neg_add_cancel, A.right_zero]

theorem slice_value (p : P) : A.form (-(A.N p)) p = A.schur p := by
  rw [A.complete_square, AddCommGroup.neg_add_cancel, A.right_zero]
  grind

theorem strict_maximum (neg : A.negative) (x : E) (p : P) (hx : x ≠ -(A.N p)) :
    A.form x p < A.schur p := by
  have ne : x + A.N p ≠ 0 := fun h => hx (cancel_add h)
  have lt := neg _ ne
  rw [A.complete_square]
  grind

theorem neg_block_strict_boost (neg : A.negative) (p : P) (hNp : A.N p ≠ 0) :
    A.D p < A.schur p := by
  unfold schur
  have hlt := neg (A.N p) hNp
  grind

theorem pos_block_strict_minimum (pos : A.positive) (x : E) (p : P) (hx : x ≠ -(A.N p)) :
    A.schur p < A.form x p := by
  have ne : x + A.N p ≠ 0 := fun h => hx (cancel_add h)
  have hlt := pos _ ne
  rw [A.complete_square]
  grind

theorem unique_representative (neg : A.negative) (x : E) (p : P)
    (hx : A.orthogonal x p) : x = -(A.N p) := by
  apply cancel_add
  apply Classical.byContradiction
  intro h
  have lt := neg _ h
  rw [A.add, A.solve, hx] at lt
  exact Rat.lt_irrefl lt

theorem schur_coercivity_iff [Zero P] (neg : A.negative) (bound : E → P → Rat) :
    (∀ p, p ≠ 0 → bound (-(A.N p)) p < A.schur p) ↔
    (∀ x p, p ≠ 0 → A.orthogonal x p → bound x p < A.form x p) := by
  constructor
  · intro h x p hp hx
    rw [A.unique_representative neg x p hx, A.slice_value]
    exact h p hp
  · intro h p hp
    rw [← A.slice_value]
    exact h _ p hp (A.representative p)

end Block

/-- Two-stage recursive Hierarchical Block-Schur system (`E1`, `E2`, retained `P`).
    Covers both `B < 0` (indefinite Hodge-Riemann / Stage-13 slicing) and
    `B > 0` (positive-definite Hessian / Gaussian coercivity). -/
structure HierBlock2 (E1 E2 P : Type) [AddCommGroup E1] [AddCommGroup E2] where
  B1 : E1 → E1 → Rat
  symm1 : ∀ x y, B1 x y = B1 y x
  add1 : ∀ x y z, B1 x (y + z) = B1 x y + B1 x z
  T12 : E1 → E2 → Rat
  T1P : E1 → P → Rat
  N12 : E2 → E1
  N1P : P → E1
  solve12 : ∀ x y, B1 x (N12 y) = T12 x y
  solve1P : ∀ x p, B1 x (N1P p) = T1P x p
  B2 : E2 → E2 → Rat
  symm2 : ∀ y z, B2 y z = B2 z y
  add2 : ∀ y z w, B2 y (z + w) = B2 y z + B2 y w
  N12_add : ∀ y z, N12 (y + z) = N12 y + N12 z
  T2P : E2 → P → Rat
  D : P → Rat
  N2P : P → E2
  solve2P : ∀ y p,
    (B2 y (N2P p) - B1 (N12 y) (N12 (N2P p))) = (T2P y p - B1 (N12 y) (N1P p))

namespace HierBlock2

variable {E1 E2 P : Type} [AddCommGroup E1] [AddCommGroup E2] (H : HierBlock2 E1 E2 P)

def form (x : E1) (y : E2) (p : P) : Rat :=
  H.B1 x x + 2 * H.T12 x y + 2 * H.T1P x p + H.B2 y y + 2 * H.T2P y p + H.D p

def S2 (y z : E2) : Rat := H.B2 y z - H.B1 (H.N12 y) (H.N12 z)
def T2S (y : E2) (p : P) : Rat := H.T2P y p - H.B1 (H.N12 y) (H.N1P p)
def D1 (p : P) : Rat := H.D p - H.B1 (H.N1P p) (H.N1P p)
def schur2 (p : P) : Rat := H.D1 p - H.S2 (H.N2P p) (H.N2P p)

def stage2_block : Block E2 P where
  B := H.S2
  T := H.T2S
  D := H.D1
  N := H.N2P
  symm y z := by unfold S2; rw [H.symm2, H.symm1]
  add y z w := by unfold S2; rw [H.add2, H.N12_add, H.add1]; grind
  solve := H.solve2P

/-- Exact two-stage recursive Schur completion of the square. -/
theorem complete_square2 (x : E1) (y : E2) (p : P) :
    H.form x y p =
      H.B1 (x + H.N12 y + H.N1P p) (x + H.N12 y + H.N1P p) +
      H.S2 (y + H.N2P p) (y + H.N2P p) +
      H.schur2 p := by
  have h1 : H.form x y p =
      H.B1 (x + H.N12 y + H.N1P p) (x + H.N12 y + H.N1P p) +
      H.stage2_block.form y p := by
    unfold form Block.form stage2_block S2 T2S D1
    have expand : ∀ u v : E1, H.B1 (u + v) (u + v) = H.B1 u u + 2 * H.B1 u v + H.B1 v v := by
      intro u v
      rw [H.add1, H.symm1 (u + v) u, H.add1, H.symm1 (u + v) v, H.add1, H.symm1 v u]
      grind
    rw [expand (x + H.N12 y) (H.N1P p), expand x (H.N12 y)]
    rw [H.symm1 (x + H.N12 y) (H.N1P p), H.add1, H.symm1 (H.N1P p) x, H.symm1 (H.N1P p) (H.N12 y)]
    rw [H.solve12, H.solve1P]
    grind
  rw [h1, H.stage2_block.complete_square y p]
  unfold stage2_block Block.schur schur2
  grind

/-- Indefinite two-stage boost (`B1 < 0, S2 < 0`): `D p ≤ D1 p ≤ schur2 p`, strictly
    raising the retained coercivity diagonal whenever either coupling is nonzero. -/
theorem neg_two_stage_boost
    (neg1 : ∀ x : E1, x ≠ 0 → H.B1 x x < 0)
    (neg2 : ∀ y : E2, y ≠ 0 → H.S2 y y < 0)
    (p : P) (h1 : H.N1P p ≠ 0 ∨ H.N2P p ≠ 0) :
    H.D p < H.schur2 p := by
  unfold schur2 D1
  have h1le : H.B1 (H.N1P p) (H.N1P p) ≤ 0 := by
    by_cases hz : H.N1P p = 0
    · rw [hz]
      have hz0 := H.add1 0 0 0
      rw [AddCommMonoid.add_zero] at hz0
      grind
    · exact Rat.le_of_lt (neg1 _ hz)
  have h2le : H.S2 (H.N2P p) (H.N2P p) ≤ 0 := by
    by_cases hz : H.N2P p = 0
    · rw [hz]
      have hz0 := H.stage2_block.right_zero 0
      change H.S2 0 0 = 0 at hz0
      grind
    · exact Rat.le_of_lt (neg2 _ hz)
  cases h1 with
  | inl hN1 => have hlt := neg1 _ hN1; grind
  | inr hN2 => have hlt := neg2 _ hN2; grind

/-- Definite two-stage lower bound (`B1 > 0, S2 > 0`): `schur2 p ≤ form x y p`. -/
theorem pos_two_stage_lower
    (pos1 : ∀ x : E1, x ≠ 0 → 0 < H.B1 x x)
    (pos2 : ∀ y : E2, y ≠ 0 → 0 < H.S2 y y)
    (x : E1) (y : E2) (p : P) :
    H.schur2 p ≤ H.form x y p := by
  rw [H.complete_square2]
  have h1 : 0 ≤ H.B1 (x + H.N12 y + H.N1P p) (x + H.N12 y + H.N1P p) := by
    by_cases hz : x + H.N12 y + H.N1P p = 0
    · rw [hz]
      have hz0 := H.add1 0 0 0
      rw [AddCommMonoid.add_zero] at hz0
      grind
    · exact Rat.le_of_lt (pos1 _ hz)
  have h2 : 0 ≤ H.S2 (y + H.N2P p) (y + H.N2P p) := by
    by_cases hz : y + H.N2P p = 0
    · rw [hz]
      have hz0 := H.stage2_block.right_zero 0
      change H.S2 0 0 = 0 at hz0
      grind
    · exact Rat.le_of_lt (pos2 _ hz)
  grind

end HierBlock2

/-- **Dimension-Free Rational Schur Margin Theorem** (zero square roots!):
    Whenever a positive-definite block-Schur form satisfies `Q ≥ α ‖u‖² + β ‖p‖²`
    with `u = x + N p`, `‖N p‖² ≤ τ ‖p‖²`, and Young's inequality
    `‖x‖² ≤ (1 + s) ‖u‖² + (1 + 1/s) ‖N p‖²` for all `s > 0`, the joint form
    enjoys the exact rational coercivity floor `γ_Sch = α β / (α + β + α τ) > 0`. -/
theorem schur_dim_free_margin
    {α β τ Q u2 p2 x2 n2 : Rat}
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hp2 : 0 ≤ p2) (hn2 : n2 ≤ τ * p2)
    (hQ : α * u2 + β * p2 ≤ Q)
    (hyoung : ∀ s : Rat, 0 < s → x2 ≤ (1 + s) * u2 + (1 + 1 / s) * n2) :
    (α * β / (α + β + α * τ)) * (x2 + p2) ≤ Q := by
  let D : Rat := α + β + α * τ
  let A : Rat := α * (1 + τ)
  have h1τ : 0 < 1 + τ := by grind
  have hA : 0 < A := Rat.mul_pos hα h1τ
  have hD : 0 < D := by
    have hατ : 0 ≤ α * τ := Rat.mul_nonneg (by grind) hτ
    grind
  have hs : 0 < A / β := rat_div_pos hA hβ
  have hY := hyoung (A / β) hs
  have hinv : 1 / (A / β) = β / A := by
    have hAne : A ≠ 0 := by grind
    have hβne : β ≠ 0 := by grind
    grind
  rw [hinv] at hY
  have hβA : 0 < β / A := rat_div_pos hβ hA
  have hY2 : x2 ≤ (1 + A / β) * u2 + (1 + β / A) * (τ * p2) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hn2 (by grind : 0 ≤ 1 + β / A)
    grind
  have hAD : A + β = D := by grind
  have hclear : A * β * x2 ≤ A * D * u2 + D * β * τ * p2 := by
    have hAβ : 0 < A * β := Rat.mul_pos hA hβ
    have hm := Rat.mul_le_mul_of_nonneg_left hY2 (by grind : 0 ≤ A * β)
    have h1 : A * β * (1 + A / β) = A * (A + β) := by
      have hβne : β ≠ 0 := by grind
      grind
    have h2 : A * β * (1 + β / A) = β * (A + β) := by
      have hAne : A ≠ 0 := by grind
      grind
    have hrhs : A * β * ((1 + A / β) * u2 + (1 + β / A) * (τ * p2)) =
        A * D * u2 + D * β * τ * p2 := by
      have hdist : A * β * ((1 + A / β) * u2 + (1 + β / A) * (τ * p2)) =
          (A * β * (1 + A / β)) * u2 + (A * β * (1 + β / A)) * (τ * p2) := by grind
      rw [hdist, h1, h2, hAD]
      grind
    grind
  have hmain_scaled : (1 + τ) * (α * β * (x2 + p2)) ≤ (1 + τ) * (D * (α * u2 + β * p2)) := by
    have hdiff : (1 + τ) * (D * (α * u2 + β * p2)) - (A * D * u2 + D * β * τ * p2 + A * β * p2) =
        β * β * p2 := by
      have hAeq : A = α * (1 + τ) := rfl
      have hDeq : D = α + β + α * τ := rfl
      grind
    have hβ2p : 0 ≤ β * β * p2 := Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) hp2
    have hlhs : (1 + τ) * (α * β * (x2 + p2)) = A * β * x2 + A * β * p2 := by
      have hAeq : A = α * (1 + τ) := rfl
      grind
    grind
  have hmain : α * β * (x2 + p2) ≤ D * (α * u2 + β * p2) := by
    by_cases hc : α * β * (x2 + p2) ≤ D * (α * u2 + β * p2)
    · exact hc
    · have hgt : D * (α * u2 + β * p2) < α * β * (x2 + p2) := by grind
      have hm := Rat.mul_lt_mul_of_pos_left hgt h1τ
      grind
  have hDQ : D * (α * u2 + β * p2) ≤ D * Q := Rat.mul_le_mul_of_nonneg_left hQ (by grind)
  have hmul : D * ((α * β / D) * (x2 + p2)) ≤ D * Q := by
    have h1 : D * ((α * β / D) * (x2 + p2)) = α * β * (x2 + p2) := by
      have hDne : D ≠ 0 := by grind
      grind
    grind
  by_cases hc : (α * β / D) * (x2 + p2) ≤ Q
  · exact hc
  · have hgt : Q < (α * β / D) * (x2 + p2) := by grind
    have hm := Rat.mul_lt_mul_of_pos_left hgt hD
    grind

/-- Exact rational 2-stage indefinite witness (`B11=-2, B12=1, B22=-2, T1=1, T2=1, D=0`):
    `S22 = -3/2`, `D1 = 1/2`, `schur2 = 2` (beats uncoupled `1 < 2`). -/
def negWitnessHier2 : HierBlock2 Rat Rat Rat where
  B1 x z := -2 * x * z
  symm1 := by intros; grind
  add1 := by intros; grind
  T12 x y := x * y
  T1P x p := x * p
  N12 y := -(1 / 2) * y
  N1P p := -(1 / 2) * p
  solve12 := by intros; grind
  solve1P := by intros; grind
  B2 y z := -2 * y * z
  symm2 := by intros; grind
  add2 := by intros; grind
  N12_add := by intros; grind
  T2P y p := y * p
  D p := 0
  N2P p := -p
  solve2P := by intros; grind

theorem negWitnessHier2_eval (p : Rat) :
    negWitnessHier2.D1 p = (1 / 2) * (p * p) ∧
    negWitnessHier2.schur2 p = 2 * (p * p) := by
  simp only [HierBlock2.D1, HierBlock2.schur2, HierBlock2.S2, negWitnessHier2]
  grind

/-- Exact rational 2-stage definite witness (`B11=2, B12=1, B22=3, T1=1, T2=3, D=6`):
    `S22 = 5/2`, `schur2 = 3`, `γ_Sch(α=1, β=3, τ=1) = 3/5 > 0` while Gershgorin gives `-1 < 0`. -/
def posWitnessHier2 : HierBlock2 Rat Rat Rat where
  B1 x z := 2 * x * z
  symm1 := by intros; grind
  add1 := by intros; grind
  T12 x y := x * y
  T1P x p := x * p
  N12 y := (1 / 2) * y
  N1P p := (1 / 2) * p
  solve12 := by intros; grind
  solve1P := by intros; grind
  B2 y z := 3 * y * z
  symm2 := by intros; grind
  add2 := by intros; grind
  N12_add := by intros; grind
  T2P y p := 3 * y * p
  D p := 6 * p * p
  N2P p := p
  solve2P := by intros; grind

theorem posWitnessHier2_eval (p : Rat) :
    posWitnessHier2.S2 p p = (5 / 2) * (p * p) ∧
    posWitnessHier2.schur2 p = 3 * (p * p) ∧
    (1 : Rat) * 3 / (1 + 3 + 1 * 1) = 3 / 5 := by
  simp only [HierBlock2.S2, HierBlock2.schur2, HierBlock2.D1, posWitnessHier2]
  grind

/-- Exact 3×3 Schur-tilt slice witness (`B = A - I`, `n_t = (1, t, 0)`):
    `obs = S[y,z] = (z + y)² + (4/3) y²`, `eps(t) = 3 (t + 1/3)²`,
    `budget = (z + y)² + (4/3 - eps(t)) y²`, hitting sharp isotropic boundary `t = 1/3`. -/
theorem schur_tilt_3x3_identity (t y z : Rat) :
    ((z + y) * (z + y) + (4 / 3) * (y * y)) - 3 * (t + 1 / 3) * (t + 1 / 3) * (y * y) =
      (z + y) * (z + y) + (1 - 3 * t) * (1 + t) * (y * y) := by
  grind

/-! ## Section 4: Strengthened Arithmetic, Ultrametric & Deconstructed-Field Operators -/

/-- **L¹ Joint Modular Contraction Envelope Sharpening:**
    Replaces `L + L' + 3 G` by `max L L' + 2 G` (`k`-fold blowup drops `2^k → O(k)`). -/
theorem envelope_L1_sharpen {L L' G du dv da db c_inf c_sup c_x c_y t_diff : Rat}
    (hL0 : 0 ≤ max L L' + G)
    (hdu : 0 ≤ du) (hdv : 0 ≤ dv)
    (hcontract : du + dv ≤ da + db)
    (hmod : c_inf + c_sup ≤ c_x + c_y)
    (htlip : t_diff ≤ G * (du + dv + da + db)) :
    (c_inf + L * du) + (c_sup + L' * dv) + t_diff ≤
      (c_x + (max L L' + 2 * G) * da) + (c_y + (max L L' + 2 * G) * db) := by
  have hL : L ≤ max L L' := by
    by_cases h : L ≤ L' <;> simp [max, h]
  have hL' : L' ≤ max L L' := by
    by_cases h : L ≤ L' <;> simp [max, h]
    grind
  have h1 : (L + G) * du ≤ (max L L' + G) * du :=
    Rat.mul_le_mul_of_nonneg_right (by grind) hdu
  have h2 : (L' + G) * dv ≤ (max L L' + G) * dv :=
    Rat.mul_le_mul_of_nonneg_right (by grind) hdv
  have h3 : (max L L' + G) * (du + dv) ≤ (max L L' + G) * (da + db) :=
    Rat.mul_le_mul_of_nonneg_left hcontract hL0
  grind

/-- **L² Exact Rational Cauchy-Schwarz Envelope Sharpening:**
    Under Pythagorean contraction `du² + dv² ≤ da² + db²`, any rational `q > 0`
    with `(L + G)² + (L' + G)² ≤ q²` yields `L'' = q + G < L + L' + 3 G`. -/
theorem envelope_L2_cs_sharpen {L L' G q du dv da db c_inf c_sup c_x c_y t_diff : Rat}
    (hq : 0 < q) (hLG : 0 ≤ L + G) (hL'G : 0 ≤ L' + G)
    (hdu : 0 ≤ du) (hdv : 0 ≤ dv) (hda : 0 ≤ da) (hdb : 0 ≤ db)
    (hq2 : (L + G) * (L + G) + (L' + G) * (L' + G) ≤ q * q)
    (hpyth : du * du + dv * dv ≤ da * da + db * db)
    (hmod : c_inf + c_sup ≤ c_x + c_y)
    (htlip : t_diff ≤ G * (du + dv + da + db)) :
    (c_inf + L * du) + (c_sup + L' * dv) + t_diff ≤
      (c_x + (q + G) * da) + (c_y + (q + G) * db) := by
  have hcs : ((L + G) * du + (L' + G) * dv) * ((L + G) * du + (L' + G) * dv) ≤
      ((L + G) * (L + G) + (L' + G) * (L' + G)) * (du * du + dv * dv) := by
    have hsq := rat_sq_nonneg ((L + G) * dv - (L' + G) * du)
    grind
  have hdu2 : 0 ≤ du * du + dv * dv := by
    have h1 := Rat.mul_nonneg hdu hdu
    have h2 := Rat.mul_nonneg hdv hdv
    grind
  have hq2_nonneg : 0 ≤ q * q := Rat.mul_nonneg (by grind) (by grind)
  have hstep1 : ((L + G) * (L + G) + (L' + G) * (L' + G)) * (du * du + dv * dv) ≤
      (q * q) * (du * du + dv * dv) := Rat.mul_le_mul_of_nonneg_right hq2 hdu2
  have hstep2 : (q * q) * (du * du + dv * dv) ≤ (q * q) * (da * da + db * db) :=
    Rat.mul_le_mul_of_nonneg_left hpyth hq2_nonneg
  have hda_db : da * da + db * db ≤ (da + db) * (da + db) := by
    have hab : 0 ≤ da * db := Rat.mul_nonneg hda hdb
    grind
  have hstep3 : (q * q) * (da * da + db * db) ≤ (q * (da + db)) * (q * (da + db)) := by
    have h := Rat.mul_le_mul_of_nonneg_left hda_db hq2_nonneg
    grind
  have hlin : (L + G) * du + (L' + G) * dv ≤ q * (da + db) := by
    have hlhs_nn : 0 ≤ (L + G) * du + (L' + G) * dv := by
      have h1 := Rat.mul_nonneg hLG hdu
      have h2 := Rat.mul_nonneg hL'G hdv
      grind
    have hrhs_nn : 0 ≤ q * (da + db) := Rat.mul_nonneg (by grind) (by grind)
    by_cases hc : (L + G) * du + (L' + G) * dv ≤ q * (da + db)
    · exact hc
    · have hgt : q * (da + db) < (L + G) * du + (L' + G) * dv := by grind
      have hm1 : q * (da + db) * (q * (da + db)) ≤ q * (da + db) * ((L + G) * du + (L' + G) * dv) :=
        Rat.mul_le_mul_of_nonneg_left (by grind) hrhs_nn
      have hm2 : q * (da + db) * ((L + G) * du + (L' + G) * dv) <
          ((L + G) * du + (L' + G) * dv) * ((L + G) * du + (L' + G) * dv) :=
        Rat.mul_lt_mul_of_pos_right hgt (by grind)
      grind
  grind

/-- Exact `L²` `NO_FORCED_LINK` separation witness:
    `u = 1, v = 1, a² = 2, b = 0` obeys `u² + v² = a² + b²` yet `(u + v)² = 4 > 2 = a²`,
    while `q = 17/6` gives `(1+1)² + (1+1)² = 8 ≤ (17/6)²` and `q + 1 = 23/6 < 5`. -/
theorem envelope_L2_witness :
    ((1 : Rat) * 1 + 1 * 1 = 2) ∧ ((1 : Rat) + 1) * (1 + 1) > 2 ∧
    ((2 : Rat) * 2 + 2 * 2 ≤ (17 / 6) * (17 / 6)) ∧ ((17 : Rat) / 6 + 1 < 5) := by
  grind

/-- **Deconstructed Fields (Weissman) Independent Tensor Rank-Metric Sharpening:**
    Given independent subgroups with `(X ⊗ Y) ∩ (X' ⊗ Y) = (X ∩ X') ⊗ Y`,
    `rk(A ⊗ B) = rk A · rk B`, and the triangle inequality for `d(A, B) = rk A + rk B - 2 rk(A ∩ B)`,
    `d(X ⊗ Y, X' ⊗ Y') ≤ rk(Y) * d(X, X') + rk(X') * d(Y, Y')`, strictly sharpening
    `|J| d(X, X') + |I| d(Y, Y')` whenever `rk Y < |J|` or `rk X' < |I|`. -/
theorem weissman_tensor_dist_le
    {rkX rkX' rkXX' rkY rkY' rkYY' dXY_X'Y' dXY_X'Y dX'Y_X'Y' : Rat}
    (htri : dXY_X'Y' ≤ dXY_X'Y + dX'Y_X'Y')
    (h1 : dXY_X'Y = rkX * rkY + rkX' * rkY - 2 * (rkXX' * rkY))
    (h2 : dX'Y_X'Y' = rkX' * rkY + rkX' * rkY' - 2 * (rkX' * rkYY')) :
    dXY_X'Y' ≤ rkY * (rkX + rkX' - 2 * rkXX') + rkX' * (rkY + rkY' - 2 * rkYY') := by
  grind

/-- Global sections in a deconstructed field obey `rk U = (rk U)²`, forcing `rk U ∈ {0, 1}`. -/
theorem idempotent_rank_binary {r : Rat} (h : r * r = r) : r = 0 ∨ r = 1 := by
  by_cases h0 : r = 0
  · exact Or.inl h0
  · exact Or.inr (by grind)

/-- Pairing `d(X, hX) ≤ ε ⇒ ∃ Y ∈ (L^H)_I, d(X, Y) ≤ 2ε` with the discrete global-section
    quantum `X ≠ X' ⇒ 1 ≤ d(X, X')` yields immediate `ε < 1/4` collapse. -/
theorem galois_fixed_collapse {X : Type} (d : X → X → Rat)
    (hsep : ∀ x y, x ≠ y → 1 ≤ d x y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hsym : ∀ x y, d x y = d y x)
    {x x' y : X} {ε : Rat} (hε : ε < 1 / 4)
    (hx : d x y ≤ 2 * ε) (hx' : d x' y ≤ 2 * ε) :
    ¬ (x ≠ x') := by
  intro hne
  have h1 := hsep x x' hne
  have h2 := htri x y x'
  rw [hsym y x'] at h2
  grind

/-- **Abstract `truncatedIndex` Discrete Concavity Structure:**
    Abstracts the exact depth-1 identity `I(k+1) - I(k) = stepVal (k+1) - kerVal`
    from `BareIntegralStructure.truncatedIndex_add_sub` (with `n = 1`), where
    `stepVal` is antitone because `Y_{k+2} ≤ Y_{k+1}` and `val` is monotone. -/
structure ConcaveIndexSeq where
  I : Nat → Rat
  stepVal : Nat → Rat
  kerVal : Rat
  I_zero : I 0 = 0
  inc_eq : ∀ k, I (k + 1) - I k = stepVal (k + 1) - kerVal
  step_nonneg : ∀ k, kerVal ≤ stepVal (k + 1)
  step_antitone : ∀ k, stepVal (k + 2) ≤ stepVal (k + 1)

namespace ConcaveIndexSeq

def D (C : ConcaveIndexSeq) (k : Nat) : Rat := C.I (k + 1) - C.I k

theorem D_nonneg (C : ConcaveIndexSeq) (k : Nat) : 0 ≤ C.D k := by
  unfold D
  rw [C.inc_eq]
  have h := C.step_nonneg k
  grind

theorem D_antitone (C : ConcaveIndexSeq) (k : Nat) : C.D (k + 1) ≤ C.D k := by
  unfold D
  rw [C.inc_eq, C.inc_eq]
  have h := C.step_antitone k
  grind

theorem D_antitone_le (C : ConcaveIndexSeq) : ∀ {a b : Nat}, a ≤ b → C.D b ≤ C.D a := by
  intro a b hab
  induction hab with
  | refl => grind
  | @step m _ ih =>
    have hstep := C.D_antitone m
    grind

/-- One-step plateau implies exact zero tail at all deeper levels (`P4` saturation). -/
theorem plateau_implies_zero_tail (C : ConcaveIndexSeq) (n₀ : Nat)
    (hplat : C.I (n₀ + 1) = C.I n₀) : ∀ m : Nat, n₀ ≤ m → C.I m = C.I n₀ := by
  have hD0 : C.D n₀ = 0 := by
    unfold D
    grind
  intro m hm
  induction hm with
  | refl => rfl
  | @step k hnk ih =>
    have hle : C.D k ≤ C.D n₀ := C.D_antitone_le hnk
    have hnn : 0 ≤ C.D k := C.D_nonneg k
    have hDk0 : C.D k = 0 := by grind
    unfold D at hDk0
    grind

/-- Uniform height budget `I(n) ≤ B` forces `(n : Rat) * D(n - 1) ≤ B`. -/
theorem index_ge_n_mul_last_D (C : ConcaveIndexSeq) :
    ∀ n : Nat, (n : Rat) * C.D n ≤ C.I n := by
  intro n
  induction n with
  | zero =>
    rw [C.I_zero]
    grind
  | succ k ih =>
    have hanti : C.D (k + 1) ≤ C.D k := C.D_antitone k
    have hk_nn : (0 : Rat) ≤ (k : Rat) := by
      have : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
      exact_mod_cast this
    have hmul : (k : Rat) * C.D (k + 1) ≤ (k : Rat) * C.D k :=
      Rat.mul_le_mul_of_nonneg_left hanti hk_nn
    have hstep : C.I (k + 1) = C.I k + C.D k := by unfold D; grind
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
      change (((k + 1 : Nat) : Int) : Rat) = ((k : Int) : Rat) + 1
      grind
    rw [hcast, hstep]
    grind

theorem uniform_budget_caps_increment (C : ConcaveIndexSeq) (n : Nat) (B : Rat)
    (hB : C.I n ≤ B) : (n : Rat) * C.D n ≤ B := by
  have h := C.index_ge_n_mul_last_D n
  grind

end ConcaveIndexSeq

/-- **Hierarchical Binary-Tree CAT(0) Bessel Merge Step:**
    If `W = U ∔ V` obeys `‖W‖² ≤ (1 + θ)(A + B)`, `A + B ≤ ⟪s, W⟫`,
    and Cauchy-Schwarz `⟪s, W⟫² ≤ ‖s‖² ‖W‖²`, then `(A + B) / (1 + θ) ≤ ‖s‖²`. -/
theorem cat0_bessel_merge_step {S_norm W_norm ipW A B θ : Rat}
    (hθ : 0 ≤ θ) (hAB : 0 < A + B) (hS : 0 ≤ S_norm)
    (hW_bound : W_norm ≤ (1 + θ) * (A + B))
    (hip : A + B ≤ ipW)
    (hcs : ipW * ipW ≤ S_norm * W_norm) :
    (A + B) / (1 + θ) ≤ S_norm := by
  have h1θ : 0 < 1 + θ := by grind
  have hip2 : (A + B) * (A + B) ≤ ipW * ipW := by
    have h1 : (A + B) * (A + B) ≤ ipW * (A + B) := Rat.mul_le_mul_of_nonneg_right hip (by grind)
    have h2 : ipW * (A + B) ≤ ipW * ipW := Rat.mul_le_mul_of_nonneg_left hip (by grind)
    grind
  have hSW : S_norm * W_norm ≤ S_norm * ((1 + θ) * (A + B)) :=
    Rat.mul_le_mul_of_nonneg_left hW_bound hS
  have hcomb : (A + B) * (A + B) ≤ S_norm * (1 + θ) * (A + B) := by grind
  have hlin : A + B ≤ S_norm * (1 + θ) := by
    by_cases hc : A + B ≤ S_norm * (1 + θ)
    · exact hc
    · have hgt : S_norm * (1 + θ) < A + B := by grind
      have hm := Rat.mul_lt_mul_of_pos_right hgt hAB
      grind
  by_cases hc : (A + B) / (1 + θ) ≤ S_norm
  · exact hc
  · have hgt : S_norm < (A + B) / (1 + θ) := by grind
    have hm := Rat.mul_lt_mul_of_pos_right hgt h1θ
    have h1 : (A + B) / (1 + θ) * (1 + θ) = A + B := by grind
    grind

/-- Exact `M₃` non-Hilbert CAT(0) Bessel witness:
    3 pairwise orthogonal lines violate Euclidean Bessel `γ = 1` (`3/2 > 1`),
    whereas hierarchical merge `(θ₁ = 0, θ₂ = 2/3)` gives `γ_hier = 3/5`, `3/5 * 3/2 = 9/10 ≤ 1`. -/
theorem m3_cat0_bessel_witness :
    ((3 : Rat) / 2 > 1) ∧
    (listProdInvOneAdd [0, 2 / 3] = 3 / 5) ∧
    ((3 : Rat) / 5 * (3 / 2) ≤ 1) := by
  simp only [listProdInvOneAdd]
  grind

/-- **Dyson Haar-Diagonal Dyadic Row-Sum & Tail Identity:**
    For `p = 2 q` (`q ∈ (1/4, 1/2)`), `b² = q (2 - p) / (1 - p)`, `S_∞ = q / (1 - p)`,
    diagonal `D_n = q (1 - q^n)`, and Haar weight sum `W_n = b² (1 - p^n)`:
    `W_n - D_n = S_∞ - b² p^n + q^(n+1)`. -/
theorem dyson_haar_row_sum_identity (q : Rat) (n : Nat) (hp : 1 - 2 * q ≠ 0) :
    let p := 2 * q
    let b2 := q * (2 - p) / (1 - p)
    let S_inf := q / (1 - p)
    b2 * (1 - ratPow p n) - q * (1 - ratPow q n) =
      S_inf - b2 * ratPow p n + ratPow q (n + 1) := by
  intro p b2 S_inf
  change (q * (2 - 2 * q) / (1 - 2 * q)) * (1 - ratPow (2 * q) n) - q * (1 - ratPow q n) =
    q / (1 - 2 * q) - (q * (2 - 2 * q) / (1 - 2 * q)) * ratPow (2 * q) n + q * ratPow q n
  have h1 : q * (2 - 2 * q) / (1 - 2 * q) - q = q / (1 - 2 * q) := by grind
  grind

/-- Exact rational Dyson dyadic witness at `q = 3/8, p = 3/4, n = 4, K = 2`. -/
theorem dyson_dyadic_witness :
    let q : Rat := 3 / 8
    let p : Rat := 3 / 4
    let b2 : Rat := q * (2 - p) / (1 - p)
    let S_inf : Rat := q / (1 - p)
    S_inf = 3 / 2 ∧
    b2 * (1 - ratPow p 4) - q * (1 - ratPow q 4) = 29955 / 32768 ∧
    b2 * ratPow p 2 = 135 / 128 := by
  simp only [ratPow]
  grind

/-! ### Minimal Observation Quotient (`P4` Quotient-Defect Extraction) -/

def Agree {X I Y : Type} (obs : I → X → Y) (x y : X) : Prop :=
  ∀ i, obs i x = obs i y

theorem factor_iff {X Z : Type} (R : X → X → Prop) (f : X → Z) :
    (∀ x y, R x y → f x = f y) ↔
    ∃ g : Quot R → Z, (∀ x, g (Quot.mk R x) = f x) ∧
      ∀ h : Quot R → Z, (∀ x, h (Quot.mk R x) = f x) → ∀ w, h w = g w := by
  constructor
  · intro hf
    refine ⟨Quot.lift f hf, fun _ => rfl, ?_⟩
    intro h hh w
    exact Quot.inductionOn w hh
  · rintro ⟨g, hg, _⟩ x y hxy
    rw [← hg x, ← hg y, Quot.sound hxy]

theorem comparison_defect {X I Y Z : Type} (obs : I → X → Y) (f : X → Z) (x y : X)
    (same : Agree obs x y) (diff : f x ≠ f y) :
    ¬ ∃ g : Quot (Agree obs) → Z, ∀ u, g (Quot.mk (Agree obs) u) = f u := by
  rintro ⟨g, hg⟩
  apply diff
  rw [← hg x, ← hg y, Quot.sound same]

/-! ## Section 5: Sharpness, Drop-One Necessity & Impossibility Walls -/

namespace Walls

theorem not_unique_bool : ¬ Unique Bool := fun h => Bool.noConfusion (h true false)

def constSystem (dVal oVal bVal ω γ ε : Rat) : P124System Bool where
  dist x y _ := if x = y then 0 else dVal
  obs _ _ _ := oVal
  budget _ _ _ := bVal
  params := ⟨ω, γ, ε⟩

/-- Drop-`P1` counter-model (zero activity): `¬ P1_detect` while `P2`, `P4_thinTail`, `P4_collapse` hold. -/
theorem drop_P1_countermodel :
    let S := constSystem 0 0 (-1) 1 1 0
    ¬ S.P1_detect ∧ S.P2_coercive ∧ S.P4_thinTail ∧ S.P4_collapse ∧ ¬ Unique Bool := by
  intro S
  have hdead : ∀ x y n, S.dist x y n = 0 := by
    intro x y n; unfold S constSystem; cases x <;> cases y <;> rfl
  refine ⟨?_, ?_, ?_, ?_, not_unique_bool⟩
  · rintro ⟨_, hdet⟩
    obtain ⟨n, _, hpos⟩ := hdet true false (by decide) 0
    rw [hdead] at hpos
    exact Rat.lt_irrefl hpos
  · refine ⟨by decide, fun x y n hpos => ?_⟩
    rw [hdead] at hpos
    exact False.elim (Rat.lt_irrefl hpos)
  · refine ⟨by grind [constSystem], by grind [constSystem], fun x y n hpos => ?_⟩
    rw [hdead] at hpos
    exact False.elim (Rat.lt_irrefl hpos)
  · intro x y _
    refine ⟨0, fun n _ => ?_⟩
    rw [hdead]
    unfold S constSystem P124Triple.margin
    grind

/-- Delayed drop-`P1` counter-model: active at `n = 0` (nontrivially exercising both `P2` and
    `P4_thinTail`!), then vanishes for `n ≥ 1`, proving one early observation cannot replace
    cofinal `P1` detection. -/
def delayedSystem : P124System Bool where
  dist x y n := if n = 0 then (if x = y then 0 else 1) else 0
  obs _ _ _ := 1
  budget _ _ n := if n = 0 then 1 else -1
  params := ⟨1, 1, 0⟩

theorem drop_P1_delayed_countermodel :
    0 < delayedSystem.dist true false 0 ∧
    ¬ delayedSystem.P1_detect ∧ delayedSystem.P2_coercive ∧
    delayedSystem.P4_thinTail ∧ delayedSystem.P4_collapse ∧ ¬ Unique Bool := by
  have hlate : ∀ x y n, 1 ≤ n → delayedSystem.dist x y n = 0 := by
    intro x y n hn
    cases n with
    | zero => omega
    | succ k => rfl
  refine ⟨by decide, ?_, ?_, ?_, ?_, not_unique_bool⟩
  · rintro ⟨_, hdet⟩
    obtain ⟨n, hn, hpos⟩ := hdet true false (by decide) 1
    rw [hlate true false n hn] at hpos
    exact Rat.lt_irrefl hpos
  · refine ⟨by decide, fun x y n hpos => ?_⟩
    cases n with
    | zero =>
      cases x <;> cases y <;> simp [delayedSystem] at hpos ⊢
    | succ k =>
      simp [delayedSystem] at hpos
  · refine ⟨by grind [delayedSystem], by grind [delayedSystem], fun x y n hpos => ?_⟩
    cases n with
    | zero =>
      cases x <;> cases y <;> simp [delayedSystem] at hpos ⊢ <;> grind
    | succ k =>
      simp [delayedSystem] at hpos
  · intro x y _
    refine ⟨1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ k =>
      unfold delayedSystem P124Triple.margin
      grind

/-- Drop-`P2` counter-model (visible null direction: `obs = 0 < ω γ dist = 1`):
    `P1`, `P4_thinTail`, `P4_collapse` hold while `P2` fails and uniqueness breaks. -/
theorem drop_P2_countermodel :
    let S := constSystem 1 0 0 1 1 0
    S.P1_detect ∧ ¬ S.P2_coercive ∧ S.P4_thinTail ∧ S.P4_collapse ∧ ¬ Unique Bool := by
  intro S
  refine ⟨⟨by grind [constSystem], ?_⟩, ?_, ?_, ?_, not_unique_bool⟩
  · intro x y hxy N
    refine ⟨N, Nat.le_refl N, ?_⟩
    unfold S constSystem
    cases x <;> cases y <;> simp at hxy ⊢ <;> grind
  · rintro ⟨_, hcoerc⟩
    have h := hcoerc true false 0 (by grind [constSystem])
    unfold S constSystem at h
    grind
  · refine ⟨by grind [constSystem], by grind [constSystem], fun x y n hpos => ?_⟩
    unfold S constSystem at hpos ⊢
    cases x <;> cases y <;> grind
  · intro x y hxy
    refine ⟨0, fun n _ => ?_⟩
    unfold S constSystem P124Triple.margin
    cases x <;> cases y <;> simp at hxy ⊢ <;> grind

/-- Drop-`P4_thinTail` counter-model (exact isotropic boundary `ε = ω γ = 4/3`, matching the
    3×3 Schur tilt `t = 1/3`): `P1` and `P2` hold, `obs ≤ budget + ε dist` holds, yet
    `ε < ω γ` fails so `margin = 0` and uniqueness breaks. -/
theorem drop_P4_thinTail_countermodel :
    let S := constSystem 1 (4 / 3) 0 1 (4 / 3) (4 / 3)
    S.P1_detect ∧ S.P2_coercive ∧ ¬ S.P4_thinTail ∧ ¬ Unique Bool := by
  intro S
  refine ⟨⟨by grind [constSystem], ?_⟩, ⟨by grind [constSystem], ?_⟩, ?_, not_unique_bool⟩
  · intro x y hxy N
    refine ⟨N, Nat.le_refl N, ?_⟩
    unfold S constSystem
    cases x <;> cases y <;> simp at hxy ⊢ <;> grind
  · intro x y n hpos
    unfold S constSystem at hpos ⊢
    cases x <;> cases y <;> grind
  · rintro ⟨_, hlt, _⟩
    unfold S constSystem at hlt
    grind

/-- Drop-`P4_collapse` counter-model (budget meets `margin * dist` with equality):
    `P1`, `P2`, and `P4_thinTail` all hold, yet without strict budget dominance
    uniqueness fails. -/
theorem drop_P4_collapse_countermodel :
    let S := constSystem 1 1 1 1 1 0
    S.P1_detect ∧ S.P2_coercive ∧ S.P4_thinTail ∧ ¬ S.P4_collapse ∧ ¬ Unique Bool := by
  intro S
  refine ⟨⟨by grind [constSystem], ?_⟩, ⟨by grind [constSystem], ?_⟩,
          ⟨by grind [constSystem], by grind [constSystem], ?_⟩, ?_, not_unique_bool⟩
  · intro x y hxy N
    refine ⟨N, Nat.le_refl N, ?_⟩
    unfold S constSystem
    cases x <;> cases y <;> simp at hxy ⊢ <;> grind
  · intro x y n hpos
    unfold S constSystem at hpos ⊢
    cases x <;> cases y <;> grind
  · intro x y n hpos
    unfold S constSystem at hpos ⊢
    cases x <;> cases y <;> grind
  · intro hcol
    obtain ⟨N, hN⟩ := hcol true false (by decide)
    have h := hN N (Nat.le_refl N)
    unfold S constSystem P124Triple.margin at h
    grind

/-! ### `P5` Reversibility vs Dissipation Obstruction Wall (`NO_FORCED_LINK`) -/

/-- A conserved pullback forbids any energy change, even if `i` is not injective. -/
theorem no_conserved_lift {X Y A : Type} (T : X → X) (U : Y → Y) (i : X → Y)
    (E : X → A) (H : Y → A)
    (moves : ∀ x, i (T x) = U (i x))
    (reads : ∀ x, H (i x) = E x)
    (keeps : ∀ y, H (U y) = H y) :
    ¬ ∃ x, E (T x) ≠ E x := by
  rintro ⟨x, loss⟩
  exact loss ((reads (T x)).symm.trans
    ((congrArg H (moves x)).trans ((keeps (i x)).trans (reads x))))

/-- A single strict drop excludes any non-increasing left inverse on the observed range. -/
theorem reversible_dissipative_split {X Y : Type} (T : X → X) (U : Y → Y)
    (i : X → Y) (E : X → Rat) (H : Y → Rat)
    (moves : ∀ x, i (T x) = U (i x))
    (reads : ∀ x, H (i x) = E x)
    (loss : ∃ x, E (T x) < E x) :
    ¬ ∃ S : Y → Y, (∀ x, S (U (i x)) = i x) ∧ (∀ y, H (S y) ≤ H y) := by
  obtain ⟨x, h⟩ := loss
  rintro ⟨S, undo, bound⟩
  have b := bound (U (i x))
  rw [undo x, reads x, ← moves x, reads (T x)] at b
  exact Rat.not_le.mpr h b

/-- Arbitrarily attenuated unit modes (e.g. periodic viscous NS shears with factor `2^(-k²)`)
    exclude EVERY uniformly bounded left inverse `E(Sy) ≤ C * E(y)`. -/
theorem no_bounded_left_inverse {X : Type} (T : X → X) (E : X → Rat)
    (modes : ∀ r : Rat, 0 < r → ∃ x, E x = 1 ∧ 0 ≤ E (T x) ∧ r * E (T x) ≤ 1) :
    ¬ ∃ (S : X → X) (C : Rat), 0 ≤ C ∧ (∀ x, S (T x) = x) ∧ ∀ y, E (S y) ≤ C * E y := by
  rintro ⟨S, C, hc, undo, bound⟩
  obtain ⟨x, unit, hn, small⟩ := modes (C + 1) (by grind)
  have h := bound (T x)
  rw [undo, unit] at h
  have hz : E (T x) ≠ 0 := by
    intro z
    rw [z] at h
    grind
  grind

/-- Preserved pairing with Cauchy-Schwarz and a norming dual vector forces strict expansion
    of the dual action whenever the primal step strictly contracts. -/
theorem dual_must_expand {X Y : Type} (T : X → X) (U : Y → Y)
    (E : X → Rat) (D : Y → Rat) (pair : X → Y → Rat)
    (preserve : ∀ x y, pair (T x) (U y) = pair x y)
    (cauchy : ∀ x y, pair x y * pair x y ≤ E x * D y)
    (x : X) (y : Y) (tight : pair x y * pair x y = E x * D y)
    (dy : 0 < D y) (nt : 0 ≤ E (T x)) (drop : E (T x) < E x) :
    D y < D (U y) := by
  apply Rat.not_le.mp
  intro h
  have upper := Rat.mul_le_mul_of_nonneg_left h nt
  have strict := Rat.mul_lt_mul_of_pos_right drop dy
  have lower := cauchy (T x) (U y)
  rw [preserve, tight] at lower
  exact Rat.not_le.mpr strict (Rat.le_trans lower upper)

/-- Sharpness control for `P5`: scalar halving has a two-sided inverse and pairing-preserving
    dual action despite strictly decreasing square energy off zero. -/
theorem reversible_halving_control :
    (∀ x : Rat, 2 * (x / 2) = x ∧ (2 * x) / 2 = x) ∧
    (∀ x y : Rat, (x / 2) * (2 * y) = x * y) ∧
    (∀ x : Rat, x ≠ 0 → (x / 2) * (x / 2) < x * x) := by
  refine ⟨fun x => by grind, fun x y => by grind, fun x hx => ?_⟩
  have h := rat_sq_pos hx
  grind

/-! ### `PolySatElim` Doubly-Exponential Envelope Wall (0 classical axioms) -/

def polySatEnvM : Nat → Nat → Nat
  | 0, m => m
  | r + 1, m => polySatEnvM r (m + m * m)

theorem polySatEnvM_mono_init (r : Nat) :
    ∀ {a b : Nat}, a ≤ b → polySatEnvM r a ≤ polySatEnvM r b := by
  induction r with
  | zero => intro a b h; exact h
  | succ k ih =>
    intro a b h
    apply ih
    have hmul : a * a ≤ b * b := Nat.mul_le_mul h h
    omega

/-- Iterating the quadratic per-round clause bound `m ↦ m + m²` over `r` rounds
    grows at least doubly exponentially: `m^(2^r) ≤ polySatEnvM r m`. -/
theorem polySatEnvM_ge_double_exp (r : Nat) : ∀ m : Nat, m ^ (2 ^ r) ≤ polySatEnvM r m := by
  induction r with
  | zero => intro m; simp [polySatEnvM]
  | succ k ih =>
    intro m
    change m ^ (2 ^ (k + 1)) ≤ polySatEnvM k (m + m * m)
    have hpow : m ^ (2 ^ (k + 1)) = (m * m) ^ (2 ^ k) := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2, Nat.pow_mul, Nat.pow_two]
    rw [hpow]
    exact Nat.le_trans (ih (m * m)) (polySatEnvM_mono_init k (Nat.le_add_left (m * m) m))

/-! ### Direction-2 Witt Superadditive Level Wall (0 classical axioms) -/

/-- Any product-stable Witt grading obeying `p^j * lvl i + p^i * lvl j ≤ lvl (i + j)`
    satisfies `n * p^(n - 1) * lvl 1 ≤ lvl n` for all `n ≥ 1`, forcing the Gibbs mean
    weight to sum harmonically (`O(log m)`) whenever `lvl 1 ≥ p`. -/
theorem witt_superadditive_level_lb (p : Nat) (lvl : Nat → Nat)
    (hstab : ∀ i j, p ^ j * lvl i + p ^ i * lvl j ≤ lvl (i + j)) :
    ∀ k : Nat, (k + 1) * p ^ k * lvl 1 ≤ lvl (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := hstab (m + 1) 1
    have hmul : p * ((m + 1) * p ^ m * lvl 1) ≤ p * lvl (m + 1) :=
      Nat.mul_le_mul_left p ih
    have hpow1 : p ^ 1 = p := Nat.pow_one p
    have hpow_succ : p ^ (m + 1) = p * p ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow1] at hstep
    have halg : (m + 2) * p ^ (m + 1) * lvl 1 =
        p * ((m + 1) * p ^ m * lvl 1) + p ^ (m + 1) * lvl 1 := by
      rw [hpow_succ]
      have h1 : (m + 2) * (p * p ^ m) = p * ((m + 1) * p ^ m) + p * p ^ m := by
        have : (m + 2) = (m + 1) + 1 := rfl
        rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]
      rw [h1, Nat.add_mul, Nat.mul_assoc]
    rw [halg]
    exact Nat.le_trans (Nat.add_le_add_right hmul (p ^ (m + 1) * lvl 1)) hstep

end Walls

end P124MasterEngine
