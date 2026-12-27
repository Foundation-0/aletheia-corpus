import FloquetEscape.Gyroscopic
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
section Damping
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-! ### Damping: obstruction and repair -/

/-- **Energy trap.** With any gyroscopic coupling and any nonnegative damping, an orbit that starts at negative
energy keeps at most that energy forever, so it never settles at the equilibrium. One unstable direction is
enough, and no smallness is assumed. -/
theorem energy_trap {S : Sys K} {q : K} (hq : 0 < q) (hn : S.n = 0) (hd : 0 ≤ S.d) (he : 0 ≤ S.e)
    {z : Nat → Z4 K} (o : Orbit S q z) (h0 : (energy S.a S.b).val (z 0) < 0) :
    (∀ n, (energy S.a S.b).val (z n) ≤ (energy S.a S.b).val (z 0)) ∧ ¬ Vanishes fun n => (z n).nsq := by
  have mono : ∀ n, (energy S.a S.b).val (z n) ≤ (energy S.a S.b).val (z 0) := by
    intro n
    induction n with
    | zero => exact Std.le_refl _
    | succ n ih =>
      obtain ⟨m, e1, e2⟩ := o n
      have a := step_val (energy S.a S.b) q m (S.flow m)
      rw [← e1, ← e2, energy_drift S m hn] at a
      have h1 := mul_nonneg hd (sq_nonneg m.u)
      have h2 := mul_nonneg he (sq_nonneg m.v)
      have h3 := mul_nonneg (show 0 ≤ 4 * q by grind) (show 0 ≤ S.d * (m.u * m.u) + S.e * (m.v * m.v) by grind)
      grind
  refine ⟨mono, fun h => ?_⟩
  -- minus the energy is bounded by a multiple of the squared length
  let M : Q4 K := ⟨S.a, S.b, -1, -1, 0, 0, 0, 0, 0, 0⟩
  have e : ∀ z, M.val z = -(energy S.a S.b).val z := fun z => by simp only [M, energy, Q4.val, Q4.pol]; grind
  obtain ⟨N, hN⟩ := h _ (div_pos (show 0 < -(energy S.a S.b).val (z 0) by grind) M.size_pos)
  have a := (lt_div_iff M.size_pos).1 (hN N (Nat.le_refl N))
  have b := M.val_le (z N)
  rw [e] at b
  have c := mono N
  grind

/-- **Damping destroys gyroscopic stabilization.** Two unstable directions, any coupling `g`, any positive
damping however weak: there is an explicit growth certificate, positive at every state of rest except the origin. -/
theorem damping_certificate {a b d e : K} (g : K) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    ∃ s c : K, 0 < s ∧ 0 < c ∧
      (∀ m, c * m.nsq ≤ Q4.pol ⟨a, b, -1, -1, 0, s, 0, 0, s, 0⟩ m (Sys.flow ⟨a, b, g, d, e, 0⟩ m)) := by
  have ia := inv_pos ha; have ib := inv_pos hb
  have aa : a * a⁻¹ = 1 := by grind
  have bb : b * b⁻¹ = 1 := by grind
  obtain ⟨A, hA⟩ : ∃ A, A = a⁻¹ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b⁻¹ := ⟨_, rfl⟩
  rw [← hA] at ia aa; rw [← hB] at ib bb
  obtain ⟨K1, hK1⟩ : ∃ K1, K1 = A * (d * d) + B * (g * g) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = B * (e * e) + A * (g * g) := ⟨_, rfl⟩
  have k1 : 0 ≤ K1 := by
    have := mul_nonneg (Std.le_of_lt ia) (sq_nonneg d); have := mul_nonneg (Std.le_of_lt ib) (sq_nonneg g); grind
  have k2 : 0 ≤ K2 := by
    have := mul_nonneg (Std.le_of_lt ib) (sq_nonneg e); have := mul_nonneg (Std.le_of_lt ia) (sq_nonneg g); grind
  have p1 : 0 < 2 * (K1 + 1) := by grind
  have p2 : 0 < 2 * (K2 + 1) := by grind
  obtain ⟨s, s0, s1, s2⟩ := below _ _ (div_pos hd p1) (div_pos he p2)
  have s1 := (le_div_iff p1).1 s1
  have s2 := (le_div_iff p2).1 s2
  have sa := mul_pos s0 ha; have sb := mul_pos s0 hb
  obtain ⟨c1, c10, c11, c12⟩ := below d e hd he
  obtain ⟨c2, c20, c21, c22⟩ := below _ _ sa sb
  obtain ⟨c, c0, c3, c4⟩ := below c1 c2 c10 c20
  refine ⟨s, c / 2, s0, by grind, fun m => ?_⟩
  have hx := sq_nonneg m.x; have hy := sq_nonneg m.y; have hu := sq_nonneg m.u; have hv := sq_nonneg m.v
  have q1 := mul_nonneg (mul_nonneg (Std.le_of_lt s0) (Std.le_of_lt ia)) (sq_nonneg (a * m.x - 2 * (d * m.u)))
  have q2 := mul_nonneg (mul_nonneg (Std.le_of_lt s0) (Std.le_of_lt ia)) (sq_nonneg (a * m.x + 2 * (g * m.v)))
  have q3 := mul_nonneg (mul_nonneg (Std.le_of_lt s0) (Std.le_of_lt ib)) (sq_nonneg (b * m.y - 2 * (g * m.u)))
  have q4 := mul_nonneg (mul_nonneg (Std.le_of_lt s0) (Std.le_of_lt ib)) (sq_nonneg (b * m.y - 2 * (e * m.v)))
  -- each square, multiplied out with a * A = 1 and b * B = 1
  have r1 : s * A * ((a * m.x - 2 * (d * m.u)) * (a * m.x - 2 * (d * m.u)))
      = s * (a * (m.x * m.x) - 4 * (d * (m.x * m.u)) + 4 * (A * (d * d) * (m.u * m.u))) := by
    have : s * A * ((a * m.x - 2 * (d * m.u)) * (a * m.x - 2 * (d * m.u)))
        = s * ((a * A) * (a * (m.x * m.x)) - 4 * ((a * A) * (d * (m.x * m.u))) + 4 * (A * (d * d) * (m.u * m.u))) := by grind
    rw [this, aa]; grind
  have r2 : s * A * ((a * m.x + 2 * (g * m.v)) * (a * m.x + 2 * (g * m.v)))
      = s * (a * (m.x * m.x) + 4 * (g * (m.x * m.v)) + 4 * (A * (g * g) * (m.v * m.v))) := by
    have : s * A * ((a * m.x + 2 * (g * m.v)) * (a * m.x + 2 * (g * m.v)))
        = s * ((a * A) * (a * (m.x * m.x)) + 4 * ((a * A) * (g * (m.x * m.v))) + 4 * (A * (g * g) * (m.v * m.v))) := by grind
    rw [this, aa]; grind
  have r3 : s * B * ((b * m.y - 2 * (g * m.u)) * (b * m.y - 2 * (g * m.u)))
      = s * (b * (m.y * m.y) - 4 * (g * (m.y * m.u)) + 4 * (B * (g * g) * (m.u * m.u))) := by
    have : s * B * ((b * m.y - 2 * (g * m.u)) * (b * m.y - 2 * (g * m.u)))
        = s * ((b * B) * (b * (m.y * m.y)) - 4 * ((b * B) * (g * (m.y * m.u))) + 4 * (B * (g * g) * (m.u * m.u))) := by grind
    rw [this, bb]; grind
  have r4 : s * B * ((b * m.y - 2 * (e * m.v)) * (b * m.y - 2 * (e * m.v)))
      = s * (b * (m.y * m.y) - 4 * (e * (m.y * m.v)) + 4 * (B * (e * e) * (m.v * m.v))) := by
    have : s * B * ((b * m.y - 2 * (e * m.v)) * (b * m.y - 2 * (e * m.v)))
        = s * ((b * B) * (b * (m.y * m.y)) - 4 * ((b * B) * (e * (m.y * m.v))) + 4 * (B * (e * e) * (m.v * m.v))) := by grind
    rw [this, bb]; grind
  rw [r1] at q1; rw [r2] at q2; rw [r3] at q3; rw [r4] at q4
  have tu := mul_nonneg (show 0 ≤ d - s * (2 * (K1 + 1)) by grind) hu
  have tv := mul_nonneg (show 0 ≤ e - s * (2 * (K2 + 1)) by grind) hv
  have wx := mul_nonneg (show 0 ≤ s * a - c by grind) hx
  have wy := mul_nonneg (show 0 ≤ s * b - c by grind) hy
  have wu := mul_nonneg (show 0 ≤ d - c by grind) hu
  have wv := mul_nonneg (show 0 ≤ e - c by grind) hv
  have su := mul_nonneg (Std.le_of_lt s0) hu
  have sv := mul_nonneg (Std.le_of_lt s0) hv
  rw [hK1] at tu; rw [hK2] at tv
  simp only [Q4.pol, Sys.flow, Z4.nsq]
  grind

/-- **Dissipation-induced destabilization.** In the exact range where coupling alone keeps every orbit bounded,
adding any positive damping makes every orbit released from rest away from the origin leave every ball for good. The
conclusion holds for every step length `q > 0`, and such orbits exist when `q^2 a < 1` and `q^2 b < 1`. -/
theorem dissipation_destroys (Ar : Arch K) {a b g : K} (ha : 0 < a) (hb : 0 < b) (hq : 0 < spread a b g)
    (hd : 4 * (a * b) < spread a b g * spread a b g) :
    (∃ C : K, ∀ (q : K) (z : Nat → Z4 K), Orbit (gyro a b g) q z → ∀ n, (z n).nsq ≤ C * (z 0).nsq)
    ∧ ∀ d e : K, 0 < d → 0 < e → ∀ q : K, 0 < q → ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) →
        (∀ z, Orbit ⟨a, b, g, d, e, 0⟩ q z → z 0 = ⟨x, y, 0, 0⟩ → Diverges fun n => (z n).nsq)
        ∧ (q * q * a < 1 → q * q * b < 1 → ∃ z, z 0 = ⟨x, y, 0, 0⟩ ∧ Orbit ⟨a, b, g, d, e, 0⟩ q z) := by
  refine ⟨gyro_stabilizes ha hb hq hd, fun d e hd he q hq x y hx => ⟨fun z o h0 => ?_, fun h1 h2 => ?_⟩⟩
  · obtain ⟨s, c, s0, c0, h⟩ := damping_certificate g ha hb hd he
    refine growth Ar hq c0 h o ?_
    rw [h0]
    have h1 := mul_nonneg (Std.le_of_lt ha) (sq_nonneg x)
    have h2 := mul_nonneg (Std.le_of_lt hb) (sq_nonneg y)
    have h3 : 0 < a * (x * x) + b * (y * y) := by
      rcases hx with hx | hx
      · have := mul_pos ha (sq_pos hx); grind
      · have := mul_pos hb (sq_pos hx); grind
    simp only [Q4.val, Q4.pol]; grind
  · exact orbit_exists hq h1 h2 (Std.le_of_lt hd) (Std.le_of_lt he) _

/-- **Merkin's theorem, isotropic case.** A circulatory force `n ≠ 0` on two equal stiffnesses destabilizes
them, however stiff the springs are (`a` may be any negative number). -/
theorem merkin_circulatory (Ar : Arch K) (a : K) {n : K} (hn : n ≠ 0) {q : K} (hq : 0 < q) {x : K} (hx : x ≠ 0) :
    (∀ z, Orbit ⟨a, a, 0, 0, 0, n⟩ q z → z 0 = ⟨x, 0, 0, n * x⟩ → Diverges fun k => (z k).nsq)
      ∧ (q * q * a < 1 → ∃ z, z 0 = ⟨x, 0, 0, n * x⟩ ∧ Orbit ⟨a, a, 0, 0, 0, n⟩ q z) := by
  have nn := sq_pos hn
  have p : 0 < 2 * (a * a + 1) := by have := sq_nonneg a; grind
  refine ⟨fun z o h0 => ?_, fun h => orbit_exists hq h h (Std.le_refl 0) (Std.le_refl 0) _⟩
  have s0 := div_pos nn p
  have sm := mul_div_self (b := n * n) p
  generalize n * n / (2 * (a * a + 1)) = s at s0 sm
  obtain ⟨c, c0, c1, c2⟩ := below (n * n / 2) s (by grind) s0
  refine growth Ar hq c0 (V := ⟨0, 0, 0, 0, 0, s, n, -n, s, 0⟩) (fun m => ?_) o ?_
  · have hx := sq_nonneg m.x; have hy := sq_nonneg m.y; have hu := sq_nonneg m.u; have hv := sq_nonneg m.v
    -- s a is at least -(n^2)/2
    have h1 := mul_nonneg (Std.le_of_lt s0) (show 0 ≤ a * a + 1 + a by have := sq_nonneg (a + 1); have := sq_nonneg a; grind)
    have h2 := mul_nonneg (show 0 ≤ n * n / 2 + s * a by grind) (show 0 ≤ m.x * m.x + m.y * m.y by grind)
    have h3 := mul_nonneg (show 0 ≤ n * n / 2 - c by grind) (show 0 ≤ m.x * m.x + m.y * m.y by grind)
    have h4 := mul_nonneg (show 0 ≤ s - c by grind) (show 0 ≤ m.u * m.u + m.v * m.v by grind)
    simp only [Q4.pol, Sys.flow, Z4.nsq]; grind
  · rw [h0]
    have := mul_pos nn (sq_pos hx)
    simp only [Q4.val, Q4.pol]; grind

/-! ### A damper that turns

The damper acts on the velocity relative to a frame turning at rate `om`. For `om = 0` it is ordinary damping. -/

/-- Isotropic system with stiffness `-k`, coupling `g`, damper `d` turning at rate `om`. -/
def turning (k g d om : K) : Sys K := ⟨k, k, g, d, d, d * om⟩

/-- Stiffness felt in the frame of the damper, with sign: positive means unstable there. -/
def felt (k g om : K) : K := k + g * om + om * om

/-- Squares used to absorb the cross terms, for an effective stiffness `N > 0`. -/
theorem absorb {N G d : K} (hN : 0 < N) (x y p r : K) :
    G * (x * r - y * p) - d * (x * p + y * r)
      ≤ N / 2 * (x * x + y * y) + (G * G + d * d) / N * (p * p + r * r)
    ∧ -(G * (x * r - y * p) - d * (x * p + y * r))
      ≤ N / 2 * (x * x + y * y) + (G * G + d * d) / N * (p * p + r * r) := by
  have D := mul_div_self (b := G * G + d * d) hN
  generalize (G * G + d * d) / N = Q at D
  have key : ∀ s : K, s * s = 1 → 0 ≤ 4 * N * (N / 2 * (x * x + y * y) + Q * (p * p + r * r)
      - s * (G * (x * r - y * p) - d * (x * p + y * r))) := by
    intro s hs
    have h1 := sq_nonneg (N * x - 2 * (s * (G * r))); have h2 := sq_nonneg (N * y + 2 * (s * (G * p)))
    have h3 := sq_nonneg (N * x + 2 * (s * (d * p))); have h4 := sq_nonneg (N * y + 2 * (s * (d * r)))
    have e : 4 * N * (N / 2 * (x * x + y * y) + Q * (p * p + r * r) - s * (G * (x * r - y * p) - d * (x * p + y * r)))
        = 2 * (N * N * (x * x + y * y)) + 4 * ((N * Q) * (p * p + r * r))
          - 4 * N * (s * (G * (x * r - y * p) - d * (x * p + y * r))) := by grind
    have f : (N * x - 2 * (s * (G * r))) * (N * x - 2 * (s * (G * r))) + (N * y + 2 * (s * (G * p))) * (N * y + 2 * (s * (G * p)))
        + ((N * x + 2 * (s * (d * p))) * (N * x + 2 * (s * (d * p))) + (N * y + 2 * (s * (d * r))) * (N * y + 2 * (s * (d * r))))
        = 2 * (N * N * (x * x + y * y)) + 4 * ((s * s) * ((G * G + d * d) * (p * p + r * r)))
          - 4 * N * (s * (G * (x * r - y * p) - d * (x * p + y * r))) := by grind
    rw [hs] at f
    rw [e, D]; grind
  have p4 : 0 < 4 * N := by grind
  have a := nonneg_of_mul_nonneg p4 (key 1 (by grind))
  have b := nonneg_of_mul_nonneg p4 (key (-1) (by grind))
  constructor <;> grind

/-- Velocity relative to the damper frame controls the velocity. -/
theorem frame_nsq (om : K) (m : Z4 K) : m.nsq ≤ (1 + 2 * (om * om)) * (m.x * m.x + m.y * m.y)
    + 2 * ((m.u + om * m.y) * (m.u + om * m.y) + (m.v - om * m.x) * (m.v - om * m.x)) := by
  have h1 := sq_nonneg (m.u + 2 * (om * m.y)); have h2 := sq_nonneg (m.v - 2 * (om * m.x))
  simp only [Z4.nsq]; grind

/-- **Repair.** If the felt stiffness is negative, every orbit tends to zero, for every step length. -/
theorem turning_damper_stabilizes (Ar : Arch K) {k g d om : K} (hd : 0 < d) (hf : felt k g om < 0) {q : K}
    (hq : 0 < q) {z : Nat → Z4 K} (o : Orbit (turning k g d om) q z) : Vanishes fun n => (z n).nsq := by
  obtain ⟨N, hN⟩ : ∃ N, N = -felt k g om := ⟨_, rfl⟩
  have N0 : 0 < N := by grind
  have hk : k = -N - g * om - om * om := by simp only [felt] at hN; grind
  have Q0 : 0 ≤ ((2 * om + g) * (2 * om + g) + d * d) / N :=
    div_nonneg (by have := sq_nonneg (2 * om + g); have := sq_nonneg d; grind) N0
  have ab := fun x y p r => absorb (G := 2 * om + g) (d := d) N0 x y p r
  generalize ((2 * om + g) * (2 * om + g) + d * d) / N = Q at Q0 ab
  have p1 : 0 < 2 * (Q + 1) := by grind
  obtain ⟨s1, s10, s11, s12⟩ := below _ _ (div_pos hd p1) (show 0 < N / 4 by grind)
  obtain ⟨s, s0, t1, t2⟩ := below s1 1 s10 (by grind)
  have u1 := (le_div_iff p1).1 (show s ≤ d / (2 * (Q + 1)) by grind)
  have oo := sq_nonneg om
  have p2 : 0 < 2 * (1 + 2 * (om * om)) := by grind
  have sN := mul_pos s0 N0
  obtain ⟨c, c0, c1, c2⟩ := below _ _ (div_pos sN p2) (show 0 < d / 4 by grind)
  have c1 := (le_div_iff p2).1 c1
  obtain ⟨l, l0, l1, l2⟩ := below _ _ (div_pos N0 p2) (show (0 : K) < 1 / 4 by grind)
  have l1 := (le_div_iff p2).1 l1
  refine decay Ar hq c0 l0 (V := ⟨om * om + N, om * om + N, 1, 1, 0, s, -om, om, s, 0⟩) (fun z => ?_) (fun m => ?_) o
  · have fr := frame_nsq om z
    have hx := sq_nonneg z.x; have hy := sq_nonneg z.y
    have e : Q4.val ⟨om * om + N, om * om + N, 1, 1, 0, s, -om, om, s, 0⟩ z
        = ((z.u + om * z.y) * (z.u + om * z.y) + (z.v - om * z.x) * (z.v - om * z.x)) + N * (z.x * z.x + z.y * z.y)
          + 2 * (s * (z.x * (z.u + om * z.y) + z.y * (z.v - om * z.x))) := by
      simp only [Q4.val, Q4.pol]; grind
    rw [e]
    generalize z.u + om * z.y = p at *
    generalize z.v - om * z.x = r at *
    have hp := sq_nonneg p; have hr := sq_nonneg r
    have h1 := sq_nonneg (p + 2 * (s * z.x)); have h2 := sq_nonneg (r + 2 * (s * z.y))
    have ss : s * s ≤ N / 4 := by have := mul_nonneg (Std.le_of_lt s0) (show 0 ≤ 1 - s by grind); grind
    have h3 := mul_nonneg (show 0 ≤ N / 4 - s * s by grind) (show 0 ≤ z.x * z.x + z.y * z.y by grind)
    have h4 := mul_nonneg (show 0 ≤ N - l * (2 * (1 + 2 * (om * om))) by grind) (show 0 ≤ z.x * z.x + z.y * z.y by grind)
    have h5 := mul_nonneg (show 0 ≤ 1 / 4 - l by grind) (show 0 ≤ p * p + r * r by grind)
    have h6 := mul_le_mul_left (Std.le_of_lt l0) fr
    grind
  · have fr := frame_nsq om m
    have hx := sq_nonneg m.x; have hy := sq_nonneg m.y
    have e : Q4.pol ⟨om * om + N, om * om + N, 1, 1, 0, s, -om, om, s, 0⟩ m ((turning k g d om).flow m)
        = -(d * ((m.u + om * m.y) * (m.u + om * m.y) + (m.v - om * m.x) * (m.v - om * m.x)))
          + s * (((m.u + om * m.y) * (m.u + om * m.y) + (m.v - om * m.x) * (m.v - om * m.x)) - N * (m.x * m.x + m.y * m.y)
            + ((2 * om + g) * (m.x * (m.v - om * m.x) - m.y * (m.u + om * m.y))
              - d * (m.x * (m.u + om * m.y) + m.y * (m.v - om * m.x)))) := by
      simp only [Q4.pol, turning, Sys.flow]; rw [hk]; grind
    rw [e]
    have w := mul_le_mul_left (Std.le_of_lt s0) (ab m.x m.y (m.u + om * m.y) (m.v - om * m.x)).1
    generalize m.u + om * m.y = p at *
    generalize m.v - om * m.x = r at *
    generalize (2 * om + g) * (m.x * r - m.y * p) - d * (m.x * p + m.y * r) = W at *
    have hp := sq_nonneg p; have hr := sq_nonneg r
    have h1 := mul_nonneg (show 0 ≤ d - s * (2 * (Q + 1)) by grind) (show 0 ≤ p * p + r * r by grind)
    have h4 := mul_nonneg (show 0 ≤ s * N - c * (2 * (1 + 2 * (om * om))) by grind) (show 0 ≤ m.x * m.x + m.y * m.y by grind)
    have h5 := mul_nonneg (show 0 ≤ d / 4 - c by grind) (show 0 ≤ p * p + r * r by grind)
    have h6 := mul_le_mul_left (Std.le_of_lt c0) fr
    generalize p * p + r * r = PP at *
    generalize m.x * m.x + m.y * m.y = XX at *
    grind

/-- If the felt stiffness is positive, every orbit that starts on the `x` axis at rest in the damper frame, away
from the origin, leaves every ball for good. With `om = 0` this is ordinary damping, and no coupling `g` helps. -/
theorem turning_damper_destabilizes (Ar : Arch K) {k g d om : K} (hd : 0 < d) (hf : 0 < felt k g om) {q : K}
    (hq : 0 < q) {x : K} (hx : x ≠ 0) {z : Nat → Z4 K} (o : Orbit (turning k g d om) q z)
    (h0 : z 0 = ⟨x, 0, 0, om * x⟩) : Diverges fun n => (z n).nsq := by
  obtain ⟨N, hN⟩ : ∃ N, N = felt k g om := ⟨_, rfl⟩
  have N0 : 0 < N := by grind
  have hk : k = N - g * om - om * om := by simp only [felt] at hN; grind
  have Q0 : 0 ≤ ((2 * om + g) * (2 * om + g) + d * d) / N :=
    div_nonneg (by have := sq_nonneg (2 * om + g); have := sq_nonneg d; grind) N0
  have ab := fun x y p r => absorb (G := 2 * om + g) (d := d) N0 x y p r
  generalize ((2 * om + g) * (2 * om + g) + d * d) / N = Q at Q0 ab
  have p1 : 0 < 2 * (Q + 1) := by grind
  have s0 := div_pos hd p1
  have u1 := (le_div_iff p1).1 (Std.le_refl (d / (2 * (Q + 1))))
  generalize d / (2 * (Q + 1)) = s at s0 u1
  have oo := sq_nonneg om
  have p2 : 0 < 2 * (1 + 2 * (om * om)) := by grind
  have sN := mul_pos s0 N0
  obtain ⟨c, c0, c1, c2⟩ := below _ _ (div_pos sN p2) (show 0 < d / 4 by grind)
  have c1 := (le_div_iff p2).1 c1
  refine growth Ar hq c0 (V := ⟨N - om * om, N - om * om, -1, -1, 0, s, om, -om, s, 0⟩) (fun m => ?_) o ?_
  · have fr := frame_nsq om m
    have hx := sq_nonneg m.x; have hy := sq_nonneg m.y
    have e : Q4.pol ⟨N - om * om, N - om * om, -1, -1, 0, s, om, -om, s, 0⟩ m ((turning k g d om).flow m)
        = d * ((m.u + om * m.y) * (m.u + om * m.y) + (m.v - om * m.x) * (m.v - om * m.x))
          + s * (((m.u + om * m.y) * (m.u + om * m.y) + (m.v - om * m.x) * (m.v - om * m.x)) + N * (m.x * m.x + m.y * m.y)
            + ((2 * om + g) * (m.x * (m.v - om * m.x) - m.y * (m.u + om * m.y))
              - d * (m.x * (m.u + om * m.y) + m.y * (m.v - om * m.x)))) := by
      simp only [Q4.pol, turning, Sys.flow]; rw [hk]; grind
    rw [e]
    have w := mul_le_mul_left (Std.le_of_lt s0) (ab m.x m.y (m.u + om * m.y) (m.v - om * m.x)).2
    generalize m.u + om * m.y = p at *
    generalize m.v - om * m.x = r at *
    generalize (2 * om + g) * (m.x * r - m.y * p) - d * (m.x * p + m.y * r) = W at *
    have hp := sq_nonneg p; have hr := sq_nonneg r
    have h1 := mul_nonneg (show 0 ≤ d - s * (2 * (Q + 1)) by grind) (show 0 ≤ p * p + r * r by grind)
    have h4 := mul_nonneg (show 0 ≤ s * N - c * (2 * (1 + 2 * (om * om))) by grind) (show 0 ≤ m.x * m.x + m.y * m.y by grind)
    have h5 := mul_nonneg (show 0 ≤ d / 4 - c by grind) (show 0 ≤ p * p + r * r by grind)
    have h6 := mul_le_mul_left (Std.le_of_lt c0) fr
    have h7 := mul_nonneg (Std.le_of_lt s0) (show 0 ≤ p * p + r * r by grind)
    generalize p * p + r * r = PP at *
    generalize m.x * m.x + m.y * m.y = XX at *
    grind
  · rw [h0]
    have := mul_pos N0 (sq_pos hx)
    simp only [Q4.val, Q4.pol]; grind

/-- At zero felt stiffness there is an orbit that circles forever at constant distance. -/
theorem turning_damper_neutral {k g d om : K} (hf : felt k g om = 0) (q : K) :
    ∃ z, z 0 = ⟨1, 0, 0, om⟩ ∧ Orbit (turning k g d om) q z ∧ ∀ n, (z n).x * (z n).x + (z n).y * (z n).y = 1 := by
  have hk : k = -(g * om) - om * om := by simp only [felt] at hf; grind
  have D : 0 < 1 + q * om * (q * om) := by have := sq_nonneg (q * om); grind
  have st : ∀ s : {z : Z4 K // z.u = -(om * z.y) ∧ z.v = om * z.x ∧ z.x * z.x + z.y * z.y = 1},
      ∃ w : {z : Z4 K // z.u = -(om * z.y) ∧ z.v = om * z.x ∧ z.x * z.x + z.y * z.y = 1},
        Step (turning k g d om) q s.1 w.1 := by
    rintro ⟨z, h1, h2, h3⟩
    have e1 := mul_div_self (b := z.x - q * om * z.y) D
    have e2 := mul_div_self (b := z.y + q * om * z.x) D
    generalize (z.x - q * om * z.y) / _ = X at e1
    generalize (z.y + q * om * z.x) / _ = Y at e2
    have k1 : X + q * om * Y = z.x := by
      have : (1 + q * om * (q * om)) * (X + q * om * Y - z.x) = 0 := by
        have : (1 + q * om * (q * om)) * (X + q * om * Y - z.x) = (1 + q * om * (q * om)) * X
          + q * om * ((1 + q * om * (q * om)) * Y) - (1 + q * om * (q * om)) * z.x := by grind
        rw [this, e1, e2]; grind
      have := eq_zero_of_mul D this
      grind
    have k2 : Y - q * om * X = z.y := by
      have : (1 + q * om * (q * om)) * (Y - q * om * X - z.y) = 0 := by
        have : (1 + q * om * (q * om)) * (Y - q * om * X - z.y) = (1 + q * om * (q * om)) * Y
          - q * om * ((1 + q * om * (q * om)) * X) - (1 + q * om * (q * om)) * z.y := by grind
        rw [this, e1, e2]; grind
      have := eq_zero_of_mul D this
      grind
    refine ⟨⟨Z4.along ⟨X, Y, -(om * Y), om * X⟩ q ((turning k g d om).flow ⟨X, Y, -(om * Y), om * X⟩), ?_, ?_, ?_⟩,
      ⟨X, Y, -(om * Y), om * X⟩, ?_, rfl⟩
    · simp only [Z4.along, Sys.flow, turning]; rw [hk]; grind
    · simp only [Z4.along, Sys.flow, turning]; rw [hk]; grind
    · rw [← k1, ← k2] at h3
      simp only [Z4.along, Sys.flow, turning]; grind
    · refine Z4.ext ?_ ?_ ?_ ?_
      all_goals simp only [Z4.along, Sys.flow, turning]
      · grind
      · grind
      · rw [h1, ← k2, hk]; grind
      · rw [h2, ← k1, hk]; grind
  let f := fun s => Classical.choose (st s)
  let z : Nat → {z : Z4 K // z.u = -(om * z.y) ∧ z.v = om * z.x ∧ z.x * z.x + z.y * z.y = 1} :=
    fun n => Nat.rec ⟨⟨1, 0, 0, om⟩, by grind, by grind, by grind⟩ (fun _ y => f y) n
  exact ⟨fun n => (z n).1, rfl, fun n => Classical.choose_spec (st (z n)), fun n => (z n).2.2.2⟩

/-- **Complete classification of the turning damper.** For positive damping and a step with `q^2 k < 1`, all
orbits tend to zero iff `k + g om + om^2 < 0`. -/
theorem turning_damper_iff (Ar : Arch K) {k g d om q : K} (hd : 0 < d) (hq : 0 < q) (hk : q * q * k < 1) :
    (∀ z, Orbit (turning k g d om) q z → Vanishes fun n => (z n).nsq) ↔ felt k g om < 0 := by
  constructor
  · intro h
    rcases lt_or_le (felt k g om) 0 with c | c
    · exact c
    · exfalso
      by_cases e : felt k g om = 0
      · obtain ⟨z, -, o, r⟩ := turning_damper_neutral (d := d) e q
        obtain ⟨N, hN⟩ := h z o 1 (by grind)
        have a : (z N).nsq < 1 := hN N (Nat.le_refl N)
        have b := r N
        have := sq_nonneg (z N).u; have := sq_nonneg (z N).v
        simp only [Z4.nsq] at a; grind
      · obtain ⟨z, z0, o⟩ := orbit_exists (S := turning k g d om) hq hk hk (Std.le_of_lt hd) (Std.le_of_lt hd)
          ⟨1, 0, 0, om * 1⟩
        obtain ⟨N, hN⟩ := h z o 1 (by grind)
        obtain ⟨M, hM⟩ := turning_damper_destabilizes Ar hd (show 0 < felt k g om by grind) hq (show (1 : K) ≠ 0 by grind) o z0 1
        have a : (z (N + M)).nsq < 1 := hN _ (by omega)
        have b : 1 < (z (N + M)).nsq := hM _ (by omega)
        grind
  · intro h z o; exact turning_damper_stabilizes Ar hd h hq o

/-- A turning rate that works exists exactly when coupling alone could stabilize: `g^2 > 4 k`. -/
theorem turning_window (k g : K) : (∃ om, felt k g om < 0) ↔ 4 * k < g * g := by
  constructor
  · rintro ⟨om, h⟩
    have := sq_nonneg (g + 2 * om)
    simp only [felt] at h; grind
  · intro h
    exact ⟨-(g / 2), by simp only [felt]; grind⟩
end Damping
end FloquetEscape
