import Ising.PaperII.Automata.Carries.Affine
import Ising.PaperII.Automata.TransitionSystems.SysOps

/-!
# Finite carry recognition of affine relations

Stage AM, part 2: `manuscript/cubic_ising_ams.tex`, Lemma `mod:lem-affine-automata`
(tex 2605-2674). Every affine relation has a deterministic finite-state recognition rule on
simultaneous binary digits read from least to most significant; it recognizes each integer
tuple once, independently of the number of appended zero digits.

For an affine form `L = c + ∑ a_i x_i` put `S = ∑ |a_i|` (`cubAM_coefAbsSum`) and
`C = max(|c|, S + 1)` (`cubAM_carryBound`); carries live in `[-C, C]` (`cubAM_Carry C`).
With `cubAM_partial L t x = ∑ a_i (x_i mod 2^t)`:

* equality (`cubAM_eqSys`): signed carry `q_0 = c`, `q_{t+1} = (q_t + ∑ a_i ε_i)/2` if the
  numerator is even, otherwise a permanent rejecting state (`none`); accept when the final carry is
  zero. Invariant (`cubAM_eqSys_run_some`): `2^t q_t = c + ∑ a_i (x_i mod 2^t)` along a
  nonrejecting path, and rejection exactly when `2^t` does not divide the right-hand side;
* inequality (`cubAM_geSys`): `q_{t+1} = ⌊(q_t + ∑ a_i ε_i)/2⌋`; invariant
  `q_t = ⌊(c + ∑ a_i (x_i mod 2^t))/2^t⌋` (`cubAM_geSys_run`); accept when `q_t ≥ 0`;
* congruence modulo `m` (`cubAM_modSys`): residues `(u_t, r_t) = (2^t, c + ∑ a_i (x_i mod 2^t))`
  modulo `m` (`cubAM_modSys_run`), `m^2` states; accept when `r_t = 0`.

A Boolean combination (`cubAM_relSys`) is the Cartesian product of the atomic systems, with the
prescribed Boolean formula evaluated on the terminal truth values; its state set
`cubAM_RelState φ` has exactly `cubAM_relCard φ` elements. `cubAM_relSys_gen`: the system
produces the truth value of `φ` for every word length containing the binary expansions;
`cubAM_relSys_padInv`: appending zero digit vectors preserves the output.

Unique encoding (`cubAM_word_bijOn`, `cubAM_run_eq_runWord`): at a fixed word length `ℓ`, each
tuple of `{0, …, 2^ℓ - 1}^d` has exactly one word of `ℓ` digit vectors, and the run is the run on
that word.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Carries -/

/-- `S = ∑_i |a_i|` for an affine form `c + ∑ a_i x_i`. -/
def cubAM_coefAbsSum {d : ℕ} (L : cubAM_AffForm d) : ℕ :=
  ∑ i, (L.coef i).natAbs

/-- The carry bound `C = max(|c|, S + 1)` with `S = ∑_i |a_i|` (paper, tex 2630-2632). -/
def cubAM_carryBound {d : ℕ} (L : cubAM_AffForm d) : ℕ :=
  max L.const.natAbs (cubAM_coefAbsSum L + 1)

/-- The carry interval `[-C, C] ⊂ ℤ`, as a type. -/
abbrev cubAM_Carry (C : ℕ) : Type :=
  Set.Icc (-(C : ℤ)) (C : ℤ)

/-- The digit sum `∑_i a_i ε_i` of an affine form at a digit vector `ε ∈ {0,1}^d`. -/
def cubAM_digitSum {d : ℕ} (L : cubAM_AffForm d) (ε : Fin d → Fin 2) : ℤ :=
  ∑ i, L.coef i * ((ε i : ℕ) : ℤ)

/-- The partial value `∑_i a_i (x_i mod 2^t)` read from the first `t` digits. -/
def cubAM_partial {d : ℕ} (L : cubAM_AffForm d) (t : ℕ) (x : Fin d → ℕ) : ℤ :=
  ∑ i, L.coef i * ((x i % 2 ^ t : ℕ) : ℤ)

/-- `|∑ a_i ε_i| ≤ S` for every digit vector `ε`. -/
theorem cubAM_abs_digitSum_le {d : ℕ} (L : cubAM_AffForm d) (ε : Fin d → Fin 2) :
    |cubAM_digitSum L ε| ≤ (cubAM_coefAbsSum L : ℤ) := by
  unfold cubAM_digitSum cubAM_coefAbsSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  push_cast
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  have h0 : (0 : ℤ) ≤ ((ε i : ℕ) : ℤ) := by positivity
  have h1 : ((ε i : ℕ) : ℤ) ≤ 1 := by
    have := (ε i).isLt
    omega
  rw [abs_of_nonneg h0]
  nlinarith [abs_nonneg (L.coef i)]

/-- `S + 1 ≤ C`. -/
theorem cubAM_coefAbsSum_lt_carryBound {d : ℕ} (L : cubAM_AffForm d) :
    (cubAM_coefAbsSum L : ℤ) + 1 ≤ (cubAM_carryBound L : ℤ) := by
  have := le_max_right L.const.natAbs (cubAM_coefAbsSum L + 1)
  unfold cubAM_carryBound
  omega

/-- `|c| ≤ C`. -/
theorem cubAM_const_mem_carry {d : ℕ} (L : cubAM_AffForm d) :
    L.const ∈ Set.Icc (-(cubAM_carryBound L : ℤ)) (cubAM_carryBound L : ℤ) := by
  have h := le_max_left L.const.natAbs (cubAM_coefAbsSum L + 1)
  have h2 : (L.const.natAbs : ℤ) ≤ (cubAM_carryBound L : ℤ) := by
    unfold cubAM_carryBound
    exact_mod_cast h
  rw [Int.natCast_natAbs] at h2
  exact ⟨by linarith [neg_abs_le L.const], (le_abs_self L.const).trans h2⟩

/-- The carry interval is stable under `q ↦ ⌊(q + ∑ a_i ε_i)/2⌋`, since
`|⌊(q + u)/2⌋| ≤ (C + S + 1)/2 ≤ C` (paper, tex 2632, 2646-2647). -/
theorem cubAM_carry_half_mem {d : ℕ} (L : cubAM_AffForm d) (ε : Fin d → Fin 2) (q : ℤ)
    (hq : q ∈ Set.Icc (-(cubAM_carryBound L : ℤ)) (cubAM_carryBound L : ℤ)) :
    (q + cubAM_digitSum L ε) / 2 ∈
      Set.Icc (-(cubAM_carryBound L : ℤ)) (cubAM_carryBound L : ℤ) := by
  have h1 := abs_le.1 (cubAM_abs_digitSum_le L ε)
  have h2 := cubAM_coefAbsSum_lt_carryBound L
  obtain ⟨hq1, hq2⟩ := hq
  constructor <;> omega

/-- The carry update `q ↦ ⌊(q + ∑ a_i ε_i)/2⌋` on the carry interval. -/
def cubAM_carryStep {d : ℕ} (L : cubAM_AffForm d) (ε : Fin d → Fin 2)
    (q : cubAM_Carry (cubAM_carryBound L)) : cubAM_Carry (cubAM_carryBound L) :=
  ⟨(q.1 + cubAM_digitSum L ε) / 2, cubAM_carry_half_mem L ε q.1 q.2⟩

/-- The initial carry `q_0 = c`. -/
def cubAM_carryInit {d : ℕ} (L : cubAM_AffForm d) : cubAM_Carry (cubAM_carryBound L) :=
  ⟨L.const, cubAM_const_mem_carry L⟩

/-- Reading one more digit: `∑ a_i (x_i mod 2^{t+1}) = ∑ a_i ε_i + 2 ∑ a_i (⌊x_i/2⌋ mod 2^t)`
with `ε` the least significant digit vector of `x`. -/
theorem cubAM_partial_succ {d : ℕ} (L : cubAM_AffForm d) (t : ℕ) (x : Fin d → ℕ) :
    cubAM_partial L (t + 1) x =
      cubAM_digitSum L (cubAL_digit x) + 2 * cubAM_partial L t (cubAL_half x) := by
  unfold cubAM_partial cubAM_digitSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : x i % 2 ^ (t + 1) = x i % 2 + 2 * (x i / 2 % 2 ^ t) := by
    rw [pow_succ', Nat.mod_mul]
  simp only [cubAL_digit, cubAL_half, h]
  push_cast
  ring

/-- No digit has been read: the partial value is `0`. -/
theorem cubAM_partial_zero {d : ℕ} (L : cubAM_AffForm d) (x : Fin d → ℕ) :
    cubAM_partial L 0 x = 0 := by
  simp [cubAM_partial]

/-- When all digits of `x` have been read, `c + ∑ a_i (x_i mod 2^ℓ)` is the value of the form. -/
theorem cubAM_partial_of_lt {d : ℕ} (L : cubAM_AffForm d) (ℓ : ℕ) (x : Fin d → ℕ)
    (hx : ∀ i, x i < 2 ^ ℓ) : L.const + cubAM_partial L ℓ x = cubAM_formEval L x := by
  unfold cubAM_partial cubAM_formEval
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.mod_eq_of_lt (hx i)]

/-- The zero digit vector has digit sum `0`. -/
@[simp] theorem cubAM_digitSum_zero {d : ℕ} (L : cubAM_AffForm d) : cubAM_digitSum L 0 = 0 := by
  simp [cubAM_digitSum]

/-! ### Equality -/

/-- The equality recognizer for `c + ∑ a_i x_i = 0` (paper, tex 2614-2632): states are signed
carries in `[-C, C]` and a permanent rejecting state `none`; on the digit vector `ε`, the carry `q`
passes to `(q + ∑ a_i ε_i)/2` if the numerator is even and to `none` otherwise; the output is
`true` exactly at the carry `0`. -/
def cubAM_eqSys {d : ℕ} (L : cubAM_AffForm d) :
    cubAL_StateSys d (Option (cubAM_Carry (cubAM_carryBound L))) Bool where
  trans ε s := s.bind fun q ↦
    if 2 ∣ q.1 + cubAM_digitSum L ε then some (cubAM_carryStep L ε q) else none
  out s := decide (s.map Subtype.val = some 0)

/-- The rejecting state is permanent. -/
theorem cubAM_eqSys_run_none {d : ℕ} (L : cubAM_AffForm d) (t : ℕ) (x : Fin d → ℕ) :
    cubAL_run (cubAM_eqSys L).trans t x none = none := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih _

/-- The equality invariant (paper, tex 2622-2624): from the carry `q`, after `t` digits the
system is in the carry `(q + ∑ a_i (x_i mod 2^t))/2^t` if `2^t` divides the numerator, and
rejecting otherwise. -/
theorem cubAM_eqSys_run_some {d : ℕ} (L : cubAM_AffForm d) (t : ℕ) (x : Fin d → ℕ)
    (q : cubAM_Carry (cubAM_carryBound L)) :
    (cubAL_run (cubAM_eqSys L).trans t x (some q)).map Subtype.val =
      if (2 : ℤ) ^ t ∣ q.1 + cubAM_partial L t x then
        some ((q.1 + cubAM_partial L t x) / 2 ^ t) else none := by
  induction t generalizing x q with
  | zero => simp [cubAL_run, cubAM_partial_zero]
  | succ t ih =>
    rw [cubAL_run, cubAM_partial_succ]
    by_cases h2 : (2 : ℤ) ∣ q.1 + cubAM_digitSum L (cubAL_digit x)
    · have htr : (cubAM_eqSys L).trans (cubAL_digit x) (some q) =
          some (cubAM_carryStep L (cubAL_digit x) q) := by
        simp [cubAM_eqSys, h2]
      rw [htr, ih]
      obtain ⟨k, hk⟩ := h2
      have hstep : (cubAM_carryStep L (cubAL_digit x) q).1 = k := by
        simp only [cubAM_carryStep]
        rw [hk]
        omega
      rw [hstep]
      generalize cubAM_partial L t (cubAL_half x) = P
      have hrw : q.1 + (cubAM_digitSum L (cubAL_digit x) + 2 * P) = 2 * (k + P) := by
        rw [← add_assoc, hk]
        ring
      have hiff : (2 : ℤ) ^ (t + 1) ∣ 2 * (k + P) ↔ (2 : ℤ) ^ t ∣ k + P := by
        rw [pow_succ', mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)]
      have hdiv : 2 * (k + P) / (2 : ℤ) ^ (t + 1) = (k + P) / 2 ^ t := by
        rw [pow_succ', Int.mul_ediv_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 2)]
      simp only [hrw, hiff, hdiv]
    · have htr : (cubAM_eqSys L).trans (cubAL_digit x) (some q) = none := by
        simp [cubAM_eqSys, h2]
      rw [htr, cubAM_eqSys_run_none]
      generalize cubAM_partial L t (cubAL_half x) = P
      have hnd : ¬ (2 : ℤ) ^ (t + 1) ∣ q.1 + (cubAM_digitSum L (cubAL_digit x) + 2 * P) := by
        intro h
        apply h2
        have h' : (2 : ℤ) ∣ q.1 + (cubAM_digitSum L (cubAL_digit x) + 2 * P) :=
          (dvd_pow_self 2 (Nat.succ_ne_zero t)).trans h
        have h'' : q.1 + cubAM_digitSum L (cubAL_digit x) =
            q.1 + (cubAM_digitSum L (cubAL_digit x) + 2 * P) - 2 * P := by ring
        rw [h'']
        exact dvd_sub h' (dvd_mul_right 2 P)
      simp [hnd]

/-- The equality recognizer started at the carry `c` produces the truth value of
`c + ∑ a_i x_i = 0` for every word length containing the binary expansions (paper,
tex 2624-2629). -/
theorem cubAM_eqSys_gen {d : ℕ} (L : cubAM_AffForm d) :
    cubAL_Gen (cubAM_eqSys L) (some (cubAM_carryInit L))
      (fun x ↦ decide (cubAM_formEval L x = 0)) := by
  intro ℓ x hx
  have h := cubAM_eqSys_run_some L ℓ x (cubAM_carryInit L)
  have hv : (cubAM_carryInit L).1 + cubAM_partial L ℓ x = cubAM_formEval L x :=
    cubAM_partial_of_lt L ℓ x hx
  simp only [hv] at h
  change decide ((cubAL_run (cubAM_eqSys L).trans ℓ x (some (cubAM_carryInit L))).map
    Subtype.val = some 0) = _
  rw [h]
  by_cases hd : (2 : ℤ) ^ ℓ ∣ cubAM_formEval L x
  · obtain ⟨k, hk⟩ := hd
    have hpos : (0 : ℤ) < 2 ^ ℓ := by positivity
    rw [hk, Int.mul_ediv_cancel_left _ hpos.ne']
    simp only [decide_eq_decide]
    rw [hk]
    simp [hpos.ne']
  · have hne : cubAM_formEval L x ≠ 0 := by
      rintro h0
      exact hd (h0 ▸ dvd_zero _)
    simp [hd, hne]

/-- Appending a zero digit vector does not change the output of the equality recognizer: the
final carry is zero exactly in the accepting case (paper, tex 2662-2664). -/
theorem cubAM_eqSys_padInv {d : ℕ} (L : cubAM_AffForm d) : cubAL_PadInv (cubAM_eqSys L) := by
  intro s
  cases s with
  | none => rfl
  | some q =>
    by_cases h2 : (2 : ℤ) ∣ q.1
    · obtain ⟨k, hk⟩ := h2
      have htr : (cubAM_eqSys L).trans 0 (some q) = some (cubAM_carryStep L 0 q) := by
        simp [cubAM_eqSys, hk]
      rw [htr]
      simp only [cubAM_eqSys, cubAM_carryStep, cubAM_digitSum_zero, add_zero, Option.map_some,
        Option.some.injEq, hk]
      simp
    · have htr : (cubAM_eqSys L).trans 0 (some q) = none := by
        simp [cubAM_eqSys, h2]
      rw [htr]
      have hq : q.1 ≠ 0 := by
        rintro h0
        exact h2 (h0 ▸ dvd_zero _)
      simp [cubAM_eqSys, hq]

/-! ### Inequality -/

/-- The inequality recognizer for `c + ∑ a_i x_i ≥ 0` (paper, tex 2634-2647): signed carries in
`[-C, C]`, transition `q ↦ ⌊(q + ∑ a_i ε_i)/2⌋`, output `q ≥ 0`. -/
def cubAM_geSys {d : ℕ} (L : cubAM_AffForm d) :
    cubAL_StateSys d (cubAM_Carry (cubAM_carryBound L)) Bool where
  trans ε q := cubAM_carryStep L ε q
  out q := decide (0 ≤ q.1)

/-- The inequality invariant (paper, tex 2639-2643): from the carry `q`, after `t` digits the
carry is `⌊(q + ∑ a_i (x_i mod 2^t))/2^t⌋`. -/
theorem cubAM_geSys_run {d : ℕ} (L : cubAM_AffForm d) (t : ℕ) (x : Fin d → ℕ)
    (q : cubAM_Carry (cubAM_carryBound L)) :
    (cubAL_run (cubAM_geSys L).trans t x q).1 = (q.1 + cubAM_partial L t x) / 2 ^ t := by
  induction t generalizing x q with
  | zero => simp [cubAL_run, cubAM_partial_zero]
  | succ t ih =>
    rw [cubAL_run, ih, cubAM_partial_succ]
    change ((q.1 + cubAM_digitSum L (cubAL_digit x)) / 2 + cubAM_partial L t (cubAL_half x)) /
      2 ^ t = _
    rw [pow_succ', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    congr 1
    rw [← Int.add_mul_ediv_right _ _ (by norm_num : (2 : ℤ) ≠ 0)]
    congr 1
    ring

/-- The inequality recognizer started at the carry `c` produces the truth value of
`c + ∑ a_i x_i ≥ 0` for every word length containing the binary expansions (paper,
tex 2644-2645). -/
theorem cubAM_geSys_gen {d : ℕ} (L : cubAM_AffForm d) :
    cubAL_Gen (cubAM_geSys L) (cubAM_carryInit L) (fun x ↦ decide (0 ≤ cubAM_formEval L x)) := by
  intro ℓ x hx
  change decide (0 ≤ (cubAL_run (cubAM_geSys L).trans ℓ x (cubAM_carryInit L)).1) = _
  have hv : (cubAM_carryInit L).1 + cubAM_partial L ℓ x = cubAM_formEval L x :=
    cubAM_partial_of_lt L ℓ x hx
  rw [cubAM_geSys_run]
  simp only [hv, Int.ediv_nonneg_iff_of_pos (by positivity : (0 : ℤ) < 2 ^ ℓ)]

/-- Appending a zero digit vector does not change the output of the inequality recognizer: the
sign of a carry under repeated halving with floor does not change (paper, tex 2664-2666). -/
theorem cubAM_geSys_padInv {d : ℕ} (L : cubAM_AffForm d) : cubAL_PadInv (cubAM_geSys L) := by
  intro q
  simp only [cubAM_geSys, cubAM_carryStep, cubAM_digitSum_zero, add_zero]
  exact decide_eq_decide.2 (Int.ediv_nonneg_iff_of_pos (by norm_num))

/-! ### Congruence -/

/-- The congruence recognizer for `c + ∑ a_i x_i ≡ 0 (mod m)` (paper, tex 2649-2659): states are
pairs of residues `(u, r)` modulo `m`, the digit vector `ε` acts by
`(u, r) ↦ (2u, r + u ∑ a_i ε_i)`, and the output is `r = 0`. -/
def cubAM_modSys {d : ℕ} (L : cubAM_AffForm d) (m : ℕ) :
    cubAL_StateSys d (ZMod m × ZMod m) Bool where
  trans ε s := (2 * s.1, s.2 + s.1 * (cubAM_digitSum L ε : ZMod m))
  out s := decide (s.2 = 0)

/-- The congruence invariant (paper, tex 2650-2655): from `(u, r)`, after `t` digits the state is
`(u 2^t, r + u ∑ a_i (x_i mod 2^t))` modulo `m`. -/
theorem cubAM_modSys_run {d : ℕ} (L : cubAM_AffForm d) (m t : ℕ) (x : Fin d → ℕ)
    (s : ZMod m × ZMod m) :
    cubAL_run (cubAM_modSys L m).trans t x s =
      (s.1 * 2 ^ t, s.2 + s.1 * (cubAM_partial L t x : ZMod m)) := by
  induction t generalizing x s with
  | zero => simp [cubAL_run, cubAM_partial_zero]
  | succ t ih =>
    rw [cubAL_run, ih, cubAM_partial_succ]
    simp only [cubAM_modSys]
    push_cast
    ext <;> ring

/-- The congruence recognizer started at `(1, c)` produces the truth value of
`c + ∑ a_i x_i ≡ 0 (mod m)` for every word length containing the binary expansions. -/
theorem cubAM_modSys_gen {d : ℕ} (L : cubAM_AffForm d) (m : ℕ) :
    cubAL_Gen (cubAM_modSys L m) ((1 : ZMod m), (L.const : ZMod m))
      (fun x ↦ decide ((m : ℤ) ∣ cubAM_formEval L x)) := by
  intro ℓ x hx
  change decide ((cubAL_run (cubAM_modSys L m).trans ℓ x _).2 = 0) = _
  rw [cubAM_modSys_run]
  refine decide_eq_decide.2 ?_
  rw [← cubAM_partial_of_lt L ℓ x hx, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [one_mul, Int.cast_add]

/-- Appending a zero digit vector does not change the residue `r` (paper, tex 2666-2667). -/
theorem cubAM_modSys_padInv {d : ℕ} (L : cubAM_AffForm d) (m : ℕ) :
    cubAL_PadInv (cubAM_modSys L m) := by
  intro s
  simp [cubAM_modSys]

/-! ### Boolean combinations -/

/-- The state set of the recognizer of an affine relation: carries (with a rejecting state) for
equalities, carries for inequalities, residue pairs for congruences, and Cartesian products for
Boolean combinations (paper, tex 2667-2670). -/
def cubAM_RelState {d : ℕ} : cubAM_AffRel d → Type
  | .eqZero L => Option (cubAM_Carry (cubAM_carryBound L))
  | .nonneg L => cubAM_Carry (cubAM_carryBound L)
  | .modZero _ m _ => ZMod m × ZMod m
  | .compl φ => cubAM_RelState φ
  | .inter φ ψ => cubAM_RelState φ × cubAM_RelState ψ
  | .union φ ψ => cubAM_RelState φ × cubAM_RelState ψ

/-- The recognizer state sets are finite. -/
instance cubAM_relState_fintype {d : ℕ} : (φ : cubAM_AffRel d) → Fintype (cubAM_RelState φ)
  | .eqZero L => inferInstanceAs (Fintype (Option (cubAM_Carry (cubAM_carryBound L))))
  | .nonneg L => inferInstanceAs (Fintype (cubAM_Carry (cubAM_carryBound L)))
  | .modZero _ m hm =>
      haveI : NeZero m := ⟨hm.ne'⟩
      inferInstanceAs (Fintype (ZMod m × ZMod m))
  | .compl φ => cubAM_relState_fintype φ
  | .inter φ ψ =>
      letI := cubAM_relState_fintype φ
      letI := cubAM_relState_fintype ψ
      inferInstanceAs (Fintype (cubAM_RelState φ × cubAM_RelState ψ))
  | .union φ ψ =>
      letI := cubAM_relState_fintype φ
      letI := cubAM_relState_fintype ψ
      inferInstanceAs (Fintype (cubAM_RelState φ × cubAM_RelState ψ))

/-- The recognizer state sets have decidable equality. -/
instance cubAM_relState_decEq {d : ℕ} : (φ : cubAM_AffRel d) → DecidableEq (cubAM_RelState φ)
  | .eqZero L => inferInstanceAs (DecidableEq (Option (cubAM_Carry (cubAM_carryBound L))))
  | .nonneg L => inferInstanceAs (DecidableEq (cubAM_Carry (cubAM_carryBound L)))
  | .modZero _ m _ => inferInstanceAs (DecidableEq (ZMod m × ZMod m))
  | .compl φ => cubAM_relState_decEq φ
  | .inter φ ψ =>
      letI := cubAM_relState_decEq φ
      letI := cubAM_relState_decEq ψ
      inferInstanceAs (DecidableEq (cubAM_RelState φ × cubAM_RelState ψ))
  | .union φ ψ =>
      letI := cubAM_relState_decEq φ
      letI := cubAM_relState_decEq ψ
      inferInstanceAs (DecidableEq (cubAM_RelState φ × cubAM_RelState ψ))

/-- The recognizer of an affine relation (paper, Lemma `mod:lem-affine-automata`, tex 2612-2674):
the atomic recognizers, and for a Boolean combination the Cartesian product acting on every
component by the same digit vector, with the Boolean formula evaluated on the component truth
values. -/
def cubAM_relSys {d : ℕ} : (φ : cubAM_AffRel d) → cubAL_StateSys d (cubAM_RelState φ) Bool
  | .eqZero L => cubAM_eqSys L
  | .nonneg L => cubAM_geSys L
  | .modZero L m _ => cubAM_modSys L m
  | .compl φ => cubAL_mapSys (fun b ↦ !b) (cubAM_relSys φ)
  | .inter φ ψ => cubAL_pairSys (cubAM_relSys φ) (cubAM_relSys ψ) fun b c ↦ b && c
  | .union φ ψ => cubAL_pairSys (cubAM_relSys φ) (cubAM_relSys ψ) fun b c ↦ b || c

/-- The initial state of the recognizer: carry `c` for (in)equalities, `(1, c)` for congruences,
componentwise for Boolean combinations. -/
def cubAM_relInit {d : ℕ} : (φ : cubAM_AffRel d) → cubAM_RelState φ
  | .eqZero L => some (cubAM_carryInit L)
  | .nonneg L => cubAM_carryInit L
  | .modZero L m _ => ((1 : ZMod m), (L.const : ZMod m))
  | .compl φ => cubAM_relInit φ
  | .inter φ ψ => (cubAM_relInit φ, cubAM_relInit ψ)
  | .union φ ψ => (cubAM_relInit φ, cubAM_relInit ψ)

/-- The number of recognizer states: `2C + 2` for an equality, `2C + 1` for an inequality, `m^2`
for a congruence, products for Boolean combinations. -/
def cubAM_relCard {d : ℕ} : cubAM_AffRel d → ℕ
  | .eqZero L => 2 * cubAM_carryBound L + 2
  | .nonneg L => 2 * cubAM_carryBound L + 1
  | .modZero _ m _ => m ^ 2
  | .compl φ => cubAM_relCard φ
  | .inter φ ψ => cubAM_relCard φ * cubAM_relCard ψ
  | .union φ ψ => cubAM_relCard φ * cubAM_relCard ψ

/-- The carry interval `[-C, C]` has `2C + 1` elements. -/
theorem cubAM_card_carry (C : ℕ) : Fintype.card (cubAM_Carry C) = 2 * C + 1 := by
  rw [Fintype.card_Icc, Int.card_Icc]
  omega

/-- The recognizer of `φ` has exactly `cubAM_relCard φ` states. -/
theorem cubAM_card_relState {d : ℕ} (φ : cubAM_AffRel d) :
    Fintype.card (cubAM_RelState φ) = cubAM_relCard φ := by
  induction φ with
  | eqZero L =>
    change Fintype.card (Option (cubAM_Carry (cubAM_carryBound L))) = _
    rw [Fintype.card_option, cubAM_card_carry]
    rfl
  | nonneg L => exact cubAM_card_carry _
  | modZero L m hm =>
    have : NeZero m := ⟨hm.ne'⟩
    change Fintype.card (ZMod m × ZMod m) = m ^ 2
    rw [Fintype.card_prod, ZMod.card, sq]
  | compl φ ih => exact ih
  | inter φ ψ ih₁ ih₂ =>
    change Fintype.card (cubAM_RelState φ × cubAM_RelState ψ) = _
    rw [Fintype.card_prod, ih₁, ih₂]
    rfl
  | union φ ψ ih₁ ih₂ =>
    change Fintype.card (cubAM_RelState φ × cubAM_RelState ψ) = _
    rw [Fintype.card_prod, ih₁, ih₂]
    rfl

/-- Recognition: the recognizer of `φ`, started at its initial state, produces the truth value of
`φ` at `x` for every word length `ℓ` with all `x_i < 2^ℓ`, i.e. independently of the number of
appended zero digits (paper, Lemma `mod:lem-affine-automata`). -/
theorem cubAM_relSys_gen {d : ℕ} (φ : cubAM_AffRel d) :
    cubAL_Gen (cubAM_relSys φ) (cubAM_relInit φ) (fun x ↦ decide (cubAM_Holds φ x)) := by
  induction φ with
  | eqZero L => exact cubAM_eqSys_gen L
  | nonneg L => exact cubAM_geSys_gen L
  | modZero L m hm => exact cubAM_modSys_gen L m
  | compl φ ih =>
    intro ℓ x hx
    have h := cubAL_mapSys_gen (fun b ↦ !b) (cubAM_relSys φ) (cubAM_relInit φ) ih ℓ x hx
    refine h.trans ?_
    beta_reduce
    rw [← decide_not]
    exact decide_eq_decide.2 Iff.rfl
  | inter φ ψ ih₁ ih₂ =>
    intro ℓ x hx
    have h := cubAL_pairSys_gen (cubAM_relSys φ) (cubAM_relSys ψ) (fun b c ↦ b && c)
      (cubAM_relInit φ) (cubAM_relInit ψ) ih₁ ih₂ ℓ x hx
    refine h.trans ?_
    beta_reduce
    rw [← Bool.decide_and]
    exact decide_eq_decide.2 Iff.rfl
  | union φ ψ ih₁ ih₂ =>
    intro ℓ x hx
    have h := cubAL_pairSys_gen (cubAM_relSys φ) (cubAM_relSys ψ) (fun b c ↦ b || c)
      (cubAM_relInit φ) (cubAM_relInit ψ) ih₁ ih₂ ℓ x hx
    refine h.trans ?_
    beta_reduce
    rw [← Bool.decide_or]
    exact decide_eq_decide.2 Iff.rfl

/-- Zero-digit padding invariance of the recognizer of every affine relation (paper,
tex 2661-2667). -/
theorem cubAM_relSys_padInv {d : ℕ} (φ : cubAM_AffRel d) : cubAL_PadInv (cubAM_relSys φ) := by
  induction φ with
  | eqZero L => exact cubAM_eqSys_padInv L
  | nonneg L => exact cubAM_geSys_padInv L
  | modZero L m hm => exact cubAM_modSys_padInv L m
  | compl φ ih => exact cubAL_mapSys_padInv _ _ ih
  | inter φ ψ ih₁ ih₂ => exact cubAL_pairSys_padInv _ _ _ ih₁ ih₂
  | union φ ψ ih₁ ih₂ => exact cubAL_pairSys_padInv _ _ _ ih₁ ih₂

/-! ### Unique encoding of tuples by words -/

/-- The word of length `ℓ` of `x ∈ ℕ^d`: its `ℓ` least significant simultaneous binary digit
vectors, least significant first. -/
def cubAM_word {d : ℕ} (ℓ : ℕ) (x : Fin d → ℕ) : Fin ℓ → Fin d → Fin 2 :=
  fun t ↦ cubAL_digit fun i ↦ x i / 2 ^ (t : ℕ)

/-- Reading a word of digit vectors, first letter first, with the transitions `δ`. -/
def cubAM_runWord {d : ℕ} {S : Type*} (δ : (Fin d → Fin 2) → S → S) :
    {ℓ : ℕ} → (Fin ℓ → Fin d → Fin 2) → S → S
  | 0, _, s => s
  | _ + 1, w, s => cubAM_runWord δ (fun t ↦ w t.succ) (δ (w 0) s)

/-- The first letter of the word of `x` is its least significant digit vector. -/
theorem cubAM_word_succ_zero {d : ℕ} (ℓ : ℕ) (x : Fin d → ℕ) :
    cubAM_word (ℓ + 1) x 0 = cubAL_digit x := by
  simp [cubAM_word]

/-- The remaining letters of the word of `x` form the word of `⌊x/2⌋`. -/
theorem cubAM_word_succ_succ {d : ℕ} (ℓ : ℕ) (x : Fin d → ℕ) (t : Fin ℓ) :
    cubAM_word (ℓ + 1) x t.succ = cubAM_word ℓ (cubAL_half x) t := by
  simp only [cubAM_word, cubAL_half, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]

/-- Reading `ℓ` digits of `x` is reading the word of length `ℓ` of `x`. -/
theorem cubAM_run_eq_runWord {d : ℕ} {S : Type*} (δ : (Fin d → Fin 2) → S → S) (ℓ : ℕ)
    (x : Fin d → ℕ) (s : S) : cubAL_run δ ℓ x s = cubAM_runWord δ (cubAM_word ℓ x) s := by
  induction ℓ generalizing x s with
  | zero => rfl
  | succ ℓ ih =>
    rw [cubAL_run, ih, cubAM_runWord, cubAM_word_succ_zero]
    congr 1
    funext t
    rw [cubAM_word_succ_succ]

/-- Unique encoding: at the word length `ℓ`, the tuples of `{0, …, 2^ℓ - 1}^d` correspond
bijectively to the words of `ℓ` digit vectors (each tuple has exactly one binary encoding). -/
theorem cubAM_word_bijOn {d : ℕ} (ℓ : ℕ) :
    Set.BijOn (cubAM_word (d := d) ℓ) {x | ∀ i, x i < 2 ^ ℓ} Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · induction ℓ with
    | zero =>
      intro x hx y hy _
      funext i
      have h1 := hx i
      have h2 := hy i
      simp only [pow_zero] at h1 h2
      omega
    | succ ℓ ih =>
      intro x hx y hy hxy
      have h0 : cubAL_digit x = cubAL_digit y := by
        rw [← cubAM_word_succ_zero, ← cubAM_word_succ_zero, hxy]
      have hh : cubAL_half x = cubAL_half y := by
        refine ih (fun i ↦ ?_) (fun i ↦ ?_) ?_
        · have := hx i
          simp only [cubAL_half]
          rw [pow_succ] at this
          omega
        · have := hy i
          simp only [cubAL_half]
          rw [pow_succ] at this
          omega
        · funext t
          rw [← cubAM_word_succ_succ, ← cubAM_word_succ_succ, hxy]
      rw [← cubAL_two_mul_half_add_digit x, ← cubAL_two_mul_half_add_digit y, h0, hh]
  · induction ℓ with
    | zero =>
      intro w _
      refine ⟨fun _ ↦ 0, fun i ↦ by simp, ?_⟩
      funext t
      exact t.elim0
    | succ ℓ ih =>
      intro w _
      obtain ⟨y, hy, hyw⟩ := ih (Set.mem_univ fun t ↦ w t.succ)
      refine ⟨fun i ↦ 2 * y i + (w 0 i : ℕ), fun i ↦ ?_, ?_⟩
      · have h1 := (hy : ∀ i, y i < 2 ^ ℓ) i
        have h2 := (w 0 i).isLt
        show 2 * y i + (w 0 i : ℕ) < 2 ^ (ℓ + 1)
        rw [pow_succ]
        omega
      · funext t
        refine Fin.cases ?_ (fun t ↦ ?_) t
        · rw [cubAM_word_succ_zero, cubAL_digit_two_mul_add]
        · rw [cubAM_word_succ_succ, cubAL_half_two_mul_add, hyw]

end Ising3D
