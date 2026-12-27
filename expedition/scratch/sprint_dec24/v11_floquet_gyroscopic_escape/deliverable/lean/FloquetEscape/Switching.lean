import FloquetEscape.Planar
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
/-! ## 2. Switching between planar maps: what forbids escape and what pays for it -/

section Switching
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Switching escapes when neither map passes the test but their product does. -/
def Escape (A B : M2 K) : Prop := ¬ A.Jury ∧ ¬ B.Jury ∧ (M2.mul B A).Jury

/-- The orbit that applies `A` at even times and `B` at odd times. -/
def alt (A B : M2 K) (v : V2 K) : Nat → V2 K
  | 0 => v
  | n + 1 => if n % 2 = 0 then A.app (alt A B v n) else B.app (alt A B v n)

theorem alt_even (A B : M2 K) (v : V2 K) : ∀ n, alt A B v (2 * n) = (M2.pow (M2.mul B A) n).app v
  | 0 => (M2.app_one v).symm
  | n + 1 => by
    rw [M2.pow_app_succ, M2.app_mul, ← alt_even A B v n]
    show (if (2 * n + 1) % 2 = 0 then _ else B.app (if (2 * n) % 2 = 0 then A.app _ else _)) = _
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rfl

theorem alt_odd (A B : M2 K) (v : V2 K) (n : Nat) : alt A B v (2 * n + 1) = A.app (alt A B v (2 * n)) := by
  show (if (2 * n) % 2 = 0 then _ else _) = _
  rw [ite_eq_left (by omega)]

theorem app_nsq_le (A : M2 K) (v : V2 K) :
    (A.app v).nsq ≤ (A.a * A.a + A.b * A.b + A.c * A.c + A.d * A.d) * v.nsq := by
  have a := sq_nonneg (A.a * v.y - A.b * v.x)
  have b := sq_nonneg (A.c * v.y - A.d * v.x)
  simp only [M2.app, V2.nsq]; grind

/-- The whole alternating orbit, not only every second point, tends to zero iff the product passes. -/
theorem alt_vanishes_iff (Ar : Arch K) (A B : M2 K) :
    (∀ v, Vanishes fun n => (alt A B v n).nsq) ↔ (M2.mul B A).Jury := by
  rw [M2.jury_iff_vanishes Ar]
  constructor
  · intro h v e he
    obtain ⟨N, hN⟩ := h v e he
    refine ⟨N, fun n hn => ?_⟩
    have : (alt A B v (2 * n)).nsq < e := hN (2 * n) (by omega)
    rw [alt_even] at this; exact this
  · intro h v e he
    let c := A.a * A.a + A.b * A.b + A.c * A.c + A.d * A.d
    have hc : 0 ≤ c := by
      have := sq_nonneg A.a; have := sq_nonneg A.b; have := sq_nonneg A.c; have := sq_nonneg A.d
      grind
    have hk : 0 < c + 1 := by grind
    obtain ⟨N, hN⟩ := h v (e / (c + 1)) (div_pos he hk)
    refine ⟨2 * N + 1, fun n hn => ?_⟩
    have ev : ∀ m, N ≤ m → (c + 1) * (alt A B v (2 * m)).nsq < e := fun m hm => by
      rw [alt_even]; have := (lt_div_iff hk).1 (hN m hm); grind
    rcases Nat.mod_two_eq_zero_or_one n with k | k
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have a := ev m (by omega)
      have b := mul_nonneg hc (V2.nsq_nonneg (alt A B v (2 * m)))
      show (alt A B v (2 * m)).nsq < e
      grind
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have a := ev m (by omega)
      have b := app_nsq_le A (alt A B v (2 * m))
      have d := V2.nsq_nonneg (alt A B v (2 * m))
      show (alt A B v (2 * m + 1)).nsq < e
      rw [alt_odd]
      have b' : (A.app (alt A B v (2 * m))).nsq ≤ c * (alt A B v (2 * m)).nsq := b
      grind

/-! ### Obstructions -/

/-- Contraction of area is needed: maps that do not contract area give no contracting product. -/
theorem area_obstruction {A B : M2 K} (ha : 1 ≤ A.det) (hb : 1 ≤ B.det) : ¬ (M2.mul B A).Jury := by
  intro h
  have := h.1
  rw [M2.det_mul] at this
  have := mul_nonneg (show 0 ≤ B.det - 1 by grind) (show 0 ≤ A.det by grind)
  grind

/-- A map with a fixed direction that is not shrunk never passes the test. -/
theorem not_jury_of_eigen {A : M2 K} {v : V2 K} {l : K} (hv : v ≠ ⟨0, 0⟩)
    (h : A.app v = ⟨l * v.x, l * v.y⟩) (hl : 1 ≤ l * l) : ¬ A.Jury := by
  intro j
  obtain ⟨hp, hs⟩ := j.lyap
  have a := hs.pos hv
  rw [Q2.val_sub, Q2.val_pull, h] at a
  have b := mul_nonneg (show 0 ≤ l * l - 1 by grind) (Std.le_of_lt (hp.pos hv))
  simp only [Q2.val] at a b
  grind

/-- Product of a finite schedule, the head acting last. -/
def word : List (M2 K) → M2 K
  | [] => M2.one
  | A :: w => M2.mul A (word w)

theorem word_append (u w : List (M2 K)) : word (u ++ w) = M2.mul (word u) (word w) := by
  induction u with
  | nil => exact (M2.one_mul _).symm
  | cons A u ih => show M2.mul A (word (u ++ w)) = M2.mul (M2.mul A (word u)) (word w); rw [ih, M2.mul_assoc]

/-- `v` is a direction that `A` maps to itself without shrinking it. -/
def Expands (A : M2 K) (v : V2 K) : Prop := ∃ l : K, 1 ≤ l * l ∧ A.app v = ⟨l * v.x, l * v.y⟩

/-- **Shared direction obstruction.** If all modes keep one common direction and none shrinks it, no
schedule of any length or order is contracting. -/
theorem shared_direction_no_escape {v : V2 K} (hv : v ≠ ⟨0, 0⟩) {w : List (M2 K)}
    (h : ∀ A, A ∈ w → Expands A v) : ¬ (word w).Jury := by
  suffices Expands (word w) v by
    obtain ⟨l, hl, e⟩ := this
    exact not_jury_of_eigen hv e hl
  induction w with
  | nil => exact ⟨1, by grind, by cases v; simp only [word, M2.app_one, V2.mk.injEq]; grind⟩
  | cons A w ih =>
    obtain ⟨l, hl, e⟩ := h A (List.mem_cons_self ..)
    obtain ⟨m, hm, f⟩ := ih fun B hB => h B (List.mem_cons_of_mem _ hB)
    refine ⟨l * m, ?_, ?_⟩
    · have := mul_nonneg (show 0 ≤ l * l - 1 by grind) (show 0 ≤ m * m by grind); grind
    · show (M2.mul A (word w)).app v = _
      rw [M2.app_mul, f]
      simp only [M2.app, V2.mk.injEq] at e ⊢
      grind

/-- **Order gain needs a commutator.** For commuting modes a schedule depends only on how often each
mode is used, so no reordering or refinement of the switching changes the period map. -/
theorem commuting_order_irrelevant {w w' : List (M2 K)} (p : w.Perm w')
    (h : ∀ A, A ∈ w → ∀ B, B ∈ w → M2.mul A B = M2.mul B A) : word w = word w' := by
  induction p with
  | nil => rfl
  | cons A _ ih =>
    show M2.mul A _ = M2.mul A _
    rw [ih fun B hB C hC => h B (List.mem_cons_of_mem _ hB) C (List.mem_cons_of_mem _ hC)]
  | swap A B l =>
    show M2.mul B (M2.mul A _) = M2.mul A (M2.mul B _)
    rw [← M2.mul_assoc, ← M2.mul_assoc, h B (List.mem_cons_self ..) A (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
  | trans p _ ih1 ih2 =>
    rw [ih1 h, ih2 fun A hA B hB => h A (p.mem_iff.2 hA) B (p.mem_iff.2 hB)]

/-- **Commutator identity.** An exact relation between the commutator and the discriminants of `A`
and of the product. It needs no hypothesis at all. -/
theorem commutator_identity (A B : M2 K) :
    -(4 * (A.det * (M2.comm A B).det))
      = (2 * (A.det * B.tr) - A.tr * (M2.mul A B).tr) * (2 * (A.det * B.tr) - A.tr * (M2.mul A B).tr)
        - A.disc * (M2.mul A B).disc := by
  simp only [M2.disc, M2.comm, M2.mul, M2.det, M2.tr]; grind

theorem comm_det_of_commute {A B : M2 K} (h : M2.mul A B = M2.mul B A) : (M2.comm A B).det = 0 := by
  simp only [M2.comm, M2.det]; rw [h]; grind

/-- A commuting partner, or any partner with singular commutator, cannot turn a map with real
distinct multipliers into a rotation-type product. -/
theorem singular_commutator_no_rotation {A B : M2 K} (h : (M2.comm A B).det = 0) (hA : 0 < A.disc) :
    0 ≤ (M2.mul A B).disc := by
  have i := commutator_identity A B
  rw [h] at i
  have s := sq_nonneg (2 * (A.det * B.tr) - A.tr * (M2.mul A B).tr)
  exact nonneg_of_mul_nonneg hA (by grind)

/-- **Commuting no-escape for area preserving maps**, the setting of Paul traps and alternating
gradient focusing: a hyperbolic map times a commuting partner is never elliptic. -/
theorem area_preserving_no_escape {A B : M2 K} (hA : A.det = 1) (hB : B.det = 1)
    (h : M2.mul A B = M2.mul B A) (ht : 4 < A.tr * A.tr) : 4 ≤ (M2.mul B A).tr * (M2.mul B A).tr := by
  have d := singular_commutator_no_rotation (comm_det_of_commute h) (by simp only [M2.disc, hA]; grind)
  have e := M2.det_mul A B
  rw [M2.disc, e, hA, hB, h] at d
  grind

/-- **Price of escape.** For area preserving maps the commutator is bounded below by the product of
the instability removed and the stability margin gained, with equality exactly on a known surface. -/
theorem commutator_floor {A B : M2 K} (hA : A.det = 1) (hB : B.det = 1) :
    (A.tr * A.tr - 4) * (4 - (M2.mul A B).tr * (M2.mul A B).tr) ≤ -(4 * (M2.comm A B).det)
      ∧ ((A.tr * A.tr - 4) * (4 - (M2.mul A B).tr * (M2.mul A B).tr) = -(4 * (M2.comm A B).det)
          ↔ 2 * B.tr = A.tr * (M2.mul A B).tr) := by
  have i := commutator_identity A B
  have e := M2.det_mul A B
  rw [M2.disc, M2.disc, e, hA, hB] at i
  have s := sq_nonneg (2 * B.tr - A.tr * (M2.mul A B).tr)
  refine ⟨by grind, fun h => ?_, fun h => by grind⟩
  have : (2 * B.tr - A.tr * (M2.mul A B).tr) * (2 * B.tr - A.tr * (M2.mul A B).tr) = 0 := by grind
  grind

theorem escape_needs_commutator {A B : M2 K} (hA : A.det = 1) (hB : B.det = 1) (ht : 4 < A.tr * A.tr)
    (he : (M2.mul A B).tr * (M2.mul A B).tr < 4) : (M2.comm A B).det < 0 ∧ M2.mul A B ≠ M2.mul B A := by
  have p := mul_pos (show 0 < A.tr * A.tr - 4 by grind) (show 0 < 4 - (M2.mul A B).tr * (M2.mul A B).tr by grind)
  have f := (commutator_floor hA hB).1
  refine ⟨by grind, fun h => ?_⟩
  have := comm_det_of_commute h
  grind

/-- A map with nonpositive discriminant fails the test only by not contracting area. -/
theorem det_of_rotation_type {A : M2 K} (hd : A.disc ≤ 0) (h : ¬ A.Jury) : 1 ≤ A.det := by
  rcases lt_or_le A.det 1 with k | k
  · refine absurd ⟨k, ?_⟩ h
    have s := sq_nonneg A.tr
    have q := sq_pos (show 1 - A.det ≠ 0 by grind)
    simp only [M2.disc] at hd
    have := abs_lt_of_sq_lt (x := A.tr) (c := 1 + A.det) (by grind) (by grind)
    grind
  · exact k

/-- A commuting pair in which one map is of rotation type cannot escape, with any damping. -/
theorem commuting_rotation_no_escape {A B : M2 K} (h : M2.mul A B = M2.mul B A) (hd : A.disc < 0) :
    ¬ Escape A B := by
  rintro ⟨a, b, c⟩
  have k : A.disc * B.disc = (2 * (M2.mul A B).tr - A.tr * B.tr) * (2 * (M2.mul A B).tr - A.tr * B.tr)
      + 4 * (M2.comm A B).det := by simp only [M2.disc, M2.comm, M2.mul, M2.det, M2.tr]; grind
  rw [comm_det_of_commute h] at k
  have s := sq_nonneg (2 * (M2.mul A B).tr - A.tr * B.tr)
  have hb : 0 ≤ -A.disc * -B.disc := by grind
  have hb := nonneg_of_mul_nonneg (show 0 < -A.disc by grind) hb
  exact area_obstruction (det_of_rotation_type (by grind) a) (det_of_rotation_type (by grind) b) c

/-- No frozen mixture of two maps with trace at least two passes the test. -/
theorem blend_never_jury {A B : M2 K} (hA : 2 ≤ A.tr) (hB : 2 ≤ B.tr) {t : K} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ¬ (M2.blend t A B).Jury := by
  rintro ⟨h2, -, h3⟩
  have a := mul_nonneg h0 (show 0 ≤ B.tr - 2 by grind)
  have b := mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ A.tr - 2 by grind)
  have : (M2.blend t A B).tr = (1 - t) * A.tr + t * B.tr := by simp only [M2.blend, M2.tr]; grind
  grind

/-! ### Escapes -/

/-- First map: stretches one direction by `3/2`. -/
def mapA : M2 K := ⟨3 / 2, 1, 0, 1 / 2⟩
/-- Second map: stretches another direction by `3/2`. -/
def mapB : M2 K := ⟨1 / 2, 0, -1, 3 / 2⟩

theorem mapA_expands : Expands (mapA : M2 K) ⟨1, 0⟩ :=
  ⟨3 / 2, by grind, by simp only [mapA, M2.app, V2.mk.injEq]; grind⟩
theorem mapB_expands : Expands (mapB : M2 K) ⟨0, 1⟩ :=
  ⟨3 / 2, by grind, by simp only [mapB, M2.app, V2.mk.injEq]; grind⟩

/-- **Escape with a commutator.** Two maps, each unstable, whose product is contracting although no
frozen mixture of them is. -/
theorem noncommuting_escape : Escape (mapA : M2 K) mapB
    ∧ (∀ t : K, 0 ≤ t → t ≤ 1 → ¬ (M2.blend t (mapA : M2 K) mapB).Jury)
    ∧ (M2.comm (mapA : M2 K) mapB).det = -2 := by
  refine ⟨⟨?_, ?_, ?_⟩, fun t => blend_never_jury ?_ ?_, ?_⟩
  all_goals simp only [mapA, mapB, M2.Jury, M2.mul, M2.tr, M2.det, M2.comm]
  all_goals grind

/-- An integer certificate for the product: `V = 3 x^2 + 2 x y + y^2` is multiplied by exactly `9/16`
in every period. -/
theorem noncommuting_certificate : Lyap (M2.mul (mapB : M2 K) mapA) ⟨3, 1, 1⟩
    ∧ ∀ v, Q2.val ⟨3, 1, 1⟩ ((M2.mul (mapB : M2 K) mapA).app v) = 9 / 16 * Q2.val ⟨3, 1, 1⟩ v := by
  constructor
  · simp only [Lyap, Q2.PD, Q2.sub, Q2.pull, mapA, mapB, M2.mul]; grind
  · intro v; simp only [Q2.val, mapA, mapB, M2.mul, M2.app]; grind

/-- **Boundary.** Commuting maps can escape too, when each stretches a direction that the other
shrinks harder. So "the maps do not commute" is not a necessary condition in general. -/
theorem commuting_can_escape : ∃ A B : M2 K, M2.mul A B = M2.mul B A ∧ Escape A B := by
  refine ⟨⟨2, 0, 0, 1 / 4⟩, ⟨1 / 4, 0, 0, 2⟩, ?_, ?_⟩
  · simp only [M2.mul, M2.mk.injEq]; grind
  · simp only [Escape, M2.Jury, M2.mul, M2.tr, M2.det]; grind

/-! ### Alternating gradient focusing with damping: the exact window

One period drifts, kicks with strength `k`, drifts and kicks with strength `-k`. A kick that focuses in
`x` defocuses in `y`, so each polarity held fixed is unstable in one plane. -/

/-- Drift, then kick of strength `s`, then damping `r` of both coordinates. -/
def cell (r s : K) : M2 K := ⟨r, r, r * s, r * (1 + s)⟩

theorem cell_det (r s : K) : (cell r s).det = r * r := by simp only [cell, M2.det]; grind

/-- One polarity held fixed. -/
theorem static_polarity {r k : K} (h0 : 0 < r) (h1 : r < 1) (hk : 0 < k) :
    (cell r k).Jury ↔ r * k < (1 - r) * (1 - r) := by
  have a := mul_pos h0 hk
  have b := mul_pos (show 0 < 1 - r by grind) (show 0 < 1 + r by grind)
  have t : (cell r k).tr = r * (2 + k) := by simp only [cell, M2.tr]; grind
  simp only [M2.Jury, cell_det, t]; grind

/-- The two polarities in alternation: same condition in both planes. -/
theorem alternating_polarity {r k : K} (h0 : 0 < r) (h1 : r < 1) (hk : 0 < k) :
    ((M2.mul (cell r (-k)) (cell r k)).Jury ↔ r * k < 1 + r * r)
      ∧ ((M2.mul (cell r k) (cell r (-k))).Jury ↔ r * k < 1 + r * r) := by
  have a := mul_pos h0 hk
  have rr := mul_pos h0 h0
  have b := mul_pos (show 0 < 1 - r * r by have := mul_pos h0 (show 0 < 1 - r by grind); grind)
    (show 0 < 1 + r * r by grind)
  have t : ∀ s : K, (M2.mul (cell r (-s)) (cell r s)).tr = r * r * (2 - s * s) := fun s => by
    simp only [cell, M2.mul, M2.tr]; grind
  have key : ∀ s : K, s * s = k * k → ((M2.mul (cell r (-s)) (cell r s)).Jury ↔ r * k < 1 + r * r) := by
    intro s hs
    have p := sq_nonneg (r * k)
    have q := sq_nonneg (1 - r * r)
    simp only [M2.Jury, M2.det_mul, cell_det, t, hs]
    constructor
    · intro h
      exact (abs_lt_of_sq_lt (x := r * k) (c := 1 + r * r) (by grind) (by grind)).2
    · intro h
      have aa := mul_pos a a
      have := mul_pos (show 0 < 1 + r * r - r * k by grind) (show 0 < 1 + r * r + r * k by grind)
      grind
  have k2 := key (-k) (by grind)
  have nn : - -k = k := by grind
  rw [nn] at k2
  exact ⟨key k rfl, k2⟩

/-- **Exact escape window.** Both frozen polarities are unstable in some plane and the alternation is
contracting in both planes iff `(1 - r)^2 ≤ r k < 1 + r^2`. In units of `k` the window has length `2`
for every damping `r`. -/
theorem focusing_window {r k : K} (h0 : 0 < r) (h1 : r < 1) (hk : 0 < k) :
    (¬ (cell r k).Jury ∧ (M2.mul (cell r (-k)) (cell r k)).Jury ∧ (M2.mul (cell r k) (cell r (-k))).Jury)
      ↔ (1 - r) * (1 - r) ≤ r * k ∧ r * k < 1 + r * r := by
  rw [static_polarity h0 h1 hk, (alternating_polarity h0 h1 hk).1, (alternating_polarity h0 h1 hk).2]
  grind

theorem focusing_window_length (r : K) (h0 : 0 < r) : (1 + r * r) / r - (1 - r) * (1 - r) / r = 2 := by
  grind
end Switching

/-! ### A certificate shared by all modes, in any state space -/

section Shared
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
  {X I : Type}

/-- Run a schedule, first entry first. -/
def run (step : I → X → X) : List I → X → X
  | [], x => x
  | i :: w, x => run step w (step i x)

/-- Product of the rates of a schedule. -/
def rates (r : I → K) : List I → K
  | [] => 1
  | i :: w => r i * rates r w

/-- One function `V` that each mode multiplies by at least `lo i` and at most `hi i` bounds every schedule. -/
theorem shared_certificate (V : X → K) (step : I → X → X) (lo hi : I → K) (hlo : ∀ i, 0 ≤ lo i)
    (hhi : ∀ i, 0 ≤ hi i) (h : ∀ i x, lo i * V x ≤ V (step i x) ∧ V (step i x) ≤ hi i * V x) :
    ∀ w x, rates lo w * V x ≤ V (run step w x) ∧ V (run step w x) ≤ rates hi w * V x
  | [], x => by show 1 * V x ≤ V x ∧ V x ≤ 1 * V x; grind
  | i :: w, x => by
    have a := shared_certificate V step lo hi hlo hhi h w (step i x)
    have rl : ∀ w, 0 ≤ rates lo w := fun w => by
      induction w with
      | nil => show (0 : K) ≤ 1; grind
      | cons i w ih => exact mul_nonneg (hlo i) ih
    have rh : ∀ w, 0 ≤ rates hi w := fun w => by
      induction w with
      | nil => show (0 : K) ≤ 1; grind
      | cons i w ih => exact mul_nonneg (hhi i) ih
    have b := mul_le_mul_left (rl w) (h i x).1
    have c := mul_le_mul_left (rh w) (h i x).2
    show lo i * rates lo w * V x ≤ V (run step w (step i x)) ∧ V (run step w (step i x)) ≤ hi i * rates hi w * V x
    grind

theorem rates_ge {r : I → K} {b : K} (hb : 0 ≤ b) (h : ∀ i, b ≤ r i) : ∀ w, pw b w.length ≤ rates r w
  | [] => by show (1 : K) ≤ 1; grind
  | i :: w => by
    have a := rates_ge hb h w
    have c := mul_le_mul_left hb a
    have d := mul_nonneg (show 0 ≤ r i - b by have := h i; grind)
      (show 0 ≤ rates r w by have := pw_nonneg hb w.length; grind)
    show b * pw b w.length ≤ r i * rates r w
    grind

/-- **Shared certificate no-escape, sharp.** If every mode keeps at least the fraction `b` of `V`, then so
does every schedule, step for step; a mode that keeps exactly `b` is therefore the best schedule. -/
theorem best_static_is_optimal (V : X → K) (step : I → X → X) {b : K} (hb : 0 ≤ b)
    (h : ∀ i x, b * V x ≤ V (step i x)) (j : I) (hj : ∀ x, V (step j x) = b * V x) (w : List I) (x : X) :
    V (run step (List.replicate w.length j) x) ≤ V (run step w x) := by
  have low : ∀ (w : List I) x, pw b w.length * V x ≤ V (run step w x) := by
    intro w
    induction w with
    | nil => intro x; show 1 * V x ≤ V x; grind
    | cons i w ih =>
      intro x
      have a := ih (step i x)
      have c := mul_le_mul_left (pw_nonneg hb w.length) (h i x)
      show b * pw b w.length * V x ≤ V (run step w (step i x))
      grind
  have eq : ∀ n x, V (run step (List.replicate n j) x) = pw b n * V x := by
    intro n
    induction n with
    | zero => intro x; show V x = 1 * V x; grind
    | succ n ih =>
      intro x
      show V (run step (List.replicate n j) (step j x)) = b * pw b n * V x
      rw [ih, hj]; grind
  rw [eq]; exact low w x
end Shared
end FloquetEscape
