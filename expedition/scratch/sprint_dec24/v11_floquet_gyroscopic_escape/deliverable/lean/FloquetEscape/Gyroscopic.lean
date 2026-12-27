import FloquetEscape.Reversible
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
section Gyro
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-! ### Gyroscopic stabilization: the exact condition -/

/-- Twice the mechanical energy, `u^2 + v^2 - a x^2 - b y^2`. -/
def energy (a b : K) : Q4 K := ⟨-a, -b, 1, 1, 0, 0, 0, 0, 0, 0⟩

/-- **Energy ledger.** The gyroscopic force does no work; damping only removes energy. -/
theorem energy_drift (S : Sys K) (m : Z4 K) (hn : S.n = 0) :
    (energy S.a S.b).pol m (S.flow m) = -(S.d * (m.u * m.u) + S.e * (m.v * m.v)) := by
  simp only [energy, Q4.pol, Sys.flow, hn]; grind

/-- An unstable direction makes the energy indefinite, so the energy alone certifies nothing. -/
theorem energy_indefinite {a : K} (b : K) (ha : 0 < a) :
    (energy a b).val ⟨1, 0, 0, 0⟩ < 0 ∧ 0 < (energy a b).val ⟨0, 0, 1, 0⟩ := by
  simp only [energy, Q4.val, Q4.pol]; grind

/-- The undamped system. -/
def gyro (a b g : K) : Sys K := ⟨a, b, g, 0, 0, 0⟩

/-- `q = g^2 - a - b`. The characteristic polynomial of the undamped system is `s^4 + q s^2 + a b`. -/
def spread (a b g : K) : K := g * g - a - b

/-- The second conserved form (the energy of the velocity field) minus `c` times the energy. -/
def pencil (a b g c : K) : Q4 K :=
  ⟨a * (a + c), b * (b + c), g * g - a - c, g * g - b - c, 0, 0, g * a, -(g * b), 0, 0⟩

theorem pencil_conserved (a b g c : K) (m : Z4 K) : (pencil a b g c).pol m ((gyro a b g).flow m) = 0 := by
  simp only [pencil, Q4.pol, Sys.flow, gyro]; grind

theorem pencil_blocks (a b g c : K) (z : Z4 K) : (pencil a b g c).val z
    = Q2.val ⟨a * (a + c), g * a, g * g - b - c⟩ ⟨z.x, z.v⟩
      + Q2.val ⟨b * (b + c), -(g * b), g * g - a - c⟩ ⟨z.y, z.u⟩ := by
  simp only [pencil, Q4.val, Q4.pol, Q2.val]; grind

/-- Two positive definite plane blocks bound a four-dimensional form below. -/
theorem blocks_lower {P R : Q2 K} (hP : P.PD) (hR : R.PD) :
    ∃ l : K, 0 < l ∧ ∀ x y u v : K, l * (x * x + y * y + u * u + v * v) ≤ P.val ⟨x, v⟩ + R.val ⟨y, u⟩ := by
  have p := show 0 < P.p + P.s by have := hP.1; have := hP.s_pos; grind
  have r := show 0 < R.p + R.s by have := hR.1; have := hR.s_pos; grind
  obtain ⟨l, h0, h1, h2⟩ := below _ _ (div_pos hP.2 p) (div_pos hR.2 r)
  have a := (le_div_iff p).1 h1
  have b := (le_div_iff r).1 h2
  refine ⟨l, h0, fun x y u v => ?_⟩
  have one : ∀ {Q : Q2 K}, 0 < Q.p + Q.s → l * (Q.p + Q.s) ≤ Q.p * Q.s - Q.r * Q.r → ∀ s t : K,
      l * (s * s + t * t) ≤ Q.val ⟨s, t⟩ := by
    intro Q q0 q1 s t
    have c := Q2.lower Q ⟨s, t⟩
    have d := mul_nonneg (show 0 ≤ Q.p * Q.s - Q.r * Q.r - l * (Q.p + Q.s) by grind) (V2.nsq_nonneg ⟨s, t⟩)
    have : 0 ≤ (Q.p + Q.s) * (Q.val ⟨s, t⟩ - l * (s * s + t * t)) := by simp only [V2.nsq] at c d; grind
    have := nonneg_of_mul_nonneg q0 this
    grind
  have h1 := one p a x v
  have h2 := one r b y u
  grind

/-- The exact condition: with both directions unstable, some member of the pencil is positive definite as soon
as `g^2 > a + b` and `(g^2 - a - b)^2 > 4 a b`, that is `|g| > sqrt a + sqrt b`. -/
theorem pencil_positive {a b g : K} (ha : 0 < a) (hb : 0 < b) (hq : 0 < spread a b g)
    (hd : 4 * (a * b) < spread a b g * spread a b g) :
    ∃ l : K, 0 < l ∧ ∀ z, l * z.nsq ≤ (pencil a b g (spread a b g / 2)).val z := by
  obtain ⟨c, hc⟩ : ∃ c, c = spread a b g / 2 := ⟨_, rfl⟩
  have q2 : spread a b g = 2 * c := by grind
  have gg : g * g = 2 * c + a + b := by simp only [spread] at q2; grind
  rw [← hc]
  rw [q2] at hd hq
  have c0 : 0 < c := by grind
  have cc : a * b < c * c := by grind
  have ab := mul_pos ha hb
  have P : Q2.PD (⟨a * (a + c), g * a, g * g - b - c⟩ : Q2 K) := by
    refine ⟨mul_pos ha (by grind), ?_⟩
    have := mul_pos ha (show 0 < c * c - a * b by grind)
    rw [show a * (a + c) * (g * g - b - c) - g * a * (g * a) = a * (a + c) * (g * g - b - c) - a * a * (g * g) by grind, gg]
    grind
  have R : Q2.PD (⟨b * (b + c), -(g * b), g * g - a - c⟩ : Q2 K) := by
    refine ⟨mul_pos hb (by grind), ?_⟩
    have := mul_pos hb (show 0 < c * c - a * b by grind)
    dsimp only
    rw [show b * (b + c) * (g * g - a - c) - -(g * b) * -(g * b) = b * (b + c) * (g * g - a - c) - b * b * (g * g) by grind, gg]
    grind
  obtain ⟨l, l0, hl⟩ := blocks_lower P R
  exact ⟨l, l0, fun z => by rw [pencil_blocks]; exact hl z.x z.y z.u z.v⟩

/-- **Gyroscopic stabilization.** Two unstable directions, no damping, strong enough coupling: every orbit
is bounded by a fixed multiple of its start, for every step length. -/
theorem gyro_stabilizes {a b g : K} (ha : 0 < a) (hb : 0 < b) (hq : 0 < spread a b g)
    (hd : 4 * (a * b) < spread a b g * spread a b g) :
    ∃ C : K, ∀ (q : K) (z : Nat → Z4 K), Orbit (gyro a b g) q z → ∀ n, (z n).nsq ≤ C * (z 0).nsq := by
  obtain ⟨l, l0, hl⟩ := pencil_positive ha hb hq hd
  exact ⟨_, fun q z o n => bounded l0 hl (pencil_conserved a b g _) o n⟩

/-- Two positive definite plane forms have a positive mixed discriminant. -/
theorem Q2.PD.mixed {P R : Q2 K} (hP : P.PD) (hR : R.PD) : 0 < P.p * R.s + P.s * R.p - 2 * (P.r * R.r) := by
  have a := hR.pos (v := ⟨-P.r, P.p⟩) (by intro h; have := congrArg V2.y h; simp only at this; have := hP.1; grind)
  have b := mul_pos hP.2 hR.1
  exact pos_of_mul_pos hP.1 (by simp only [Q2.val] at a; grind)

/-- Linear equations satisfied by a conserved form. -/
theorem conserved_pol {S : Sys K} {P : Q4 K} (h : ∀ z, P.pol z (S.flow z) = 0) (z w : Z4 K) :
    P.pol z (S.flow w) = -P.pol w (S.flow z) := by
  have a := h ⟨z.x + w.x, z.y + w.y, z.u + w.u, z.v + w.v⟩
  have b := h z
  have c := h w
  simp only [Q4.pol, Sys.flow] at *
  grind

/-- The obstruction in one plane. Coordinates `(s, t)` of the invariant plane carry the square of the flow
with trace `-q` and determinant `a b`; a conserved positive form makes that square negative definite. -/
theorem plane_obstruction {P : Q2 K} (hP : P.PD) {a b g : K} (hg : g ≠ 0)
    (sy : P.p * g + P.r * (b - g * g) = P.r * a - P.s * (g * a))
    (neg : Q2.PD (⟨-(P.p * a - P.r * (g * a)), -(P.r * a - P.s * (g * a)), -(P.r * g + P.s * (b - g * g))⟩ : Q2 K)) :
    0 < a * b ∧ 0 < spread a b g ∧ 4 * (a * b) < spread a b g * spread a b g := by
  refine ⟨?_, ?_, ?_⟩
  · refine pos_of_mul_pos hP.2 ?_
    have := neg.2
    have e : (P.p * P.s - P.r * P.r) * (a * b)
        = (P.p * a - P.r * (g * a)) * (P.r * g + P.s * (b - g * g))
          - (P.r * a - P.s * (g * a)) * (P.p * g + P.r * (b - g * g)) := by grind
    rw [e, sy]; dsimp only at this; grind
  · refine pos_of_mul_pos hP.2 ?_
    have m := hP.mixed neg
    have e : (P.p * P.s - P.r * P.r) * spread a b g
        = -(P.p * (P.r * g + P.s * (b - g * g)) + P.s * (P.p * a - P.r * (g * a))
          - P.r * (P.r * a - P.s * (g * a)) - P.r * (P.p * g + P.r * (b - g * g))) := by
      simp only [spread]; grind
    rw [e, sy]; dsimp only at m; grind
  · have a1 := hP.pos (v := ⟨2 * g, -(a - b + g * g)⟩) (by
      intro h; have := congrArg V2.x h; simp only at this; grind)
    have e : P.s * (spread a b g * spread a b g - 4 * (a * b)) = Q2.val P ⟨2 * g, -(a - b + g * g)⟩ := by
      have k : P.s * (g * a) = P.r * a - P.p * g - P.r * (b - g * g) := by grind
      have : P.s * (spread a b g * spread a b g - 4 * (a * b))
          = P.s * ((a - b + g * g) * (a - b + g * g)) - 4 * (g * (P.s * (g * a))) := by simp only [spread]; grind
      rw [this, k]; simp only [Q2.val]; grind
    have := pos_of_mul_pos hP.s_pos (show 0 < P.s * (spread a b g * spread a b g - 4 * (a * b)) by rw [e]; exact a1)
    grind

/-- **Exact scope of conserved quadratic certificates.** With coupling `g ≠ 0` and any signs of `a`, `b`, a
positive definite conserved quadratic form exists iff `a b > 0`, `g^2 > a + b` and `(g^2 - a - b)^2 > 4 a b`, or
both static forces vanish. In particular one unstable direction can never be repaired by coupling alone. -/
theorem conserved_form_iff {a b g : K} (hg : g ≠ 0) :
    (∃ P : Q4 K, (∀ z, z ≠ Z4.zero → 0 < P.val z) ∧ ∀ z, P.pol z ((gyro a b g).flow z) = 0)
      ↔ (0 < a * b ∧ 0 < spread a b g ∧ 4 * (a * b) < spread a b g * spread a b g) ∨ (a = 0 ∧ b = 0) := by
  constructor
  · rintro ⟨P, pos, con⟩
    have sk := conserved_pol con
    have ne : ∀ {x y u v : K}, (x ≠ 0 ∨ y ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0) → (⟨x, y, u, v⟩ : Z4 K) ≠ Z4.zero := by
      intro x y u v h e
      simp only [Z4.zero, Z4.mk.injEq] at e; grind
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · exact Or.inr ⟨ha, hb⟩
      · -- plane (y, u), with the roles of a and b exchanged and g reversed
        left
        have sy : P.yy * -g + P.yu * (a - -g * -g) = P.yu * b - P.uu * (-g * b) := by
          have h1 := sk ⟨0, 1, 0, 0⟩ ((gyro a b g).flow ⟨0, 0, 1, 0⟩)
          have h2 := sk ⟨0, 0, 1, 0⟩ ((gyro a b g).flow ⟨0, 1, 0, 0⟩)
          have h3 := sk ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
          simp only [Q4.pol, Sys.flow, gyro] at h1 h2 h3; grind
        have r := plane_obstruction (P := ⟨P.yy, P.yu, P.uu⟩) (a := b) (b := a) (g := -g)
          (.of_pos fun v hv => by
            have := pos ⟨0, v.x, v.y, 0⟩ (by
              refine ne ?_
              by_cases h1 : v.x = 0
              · by_cases h2 : v.y = 0
                · exact absurd (V2.ext h1 h2) hv
                · exact Or.inr (Or.inr (Or.inl h2))
              · exact Or.inr (Or.inl h1))
            simp only [Q4.val, Q4.pol] at this; simp only [Q2.val]; grind)
          (by grind)
          sy
          (.of_pos fun v hv => by
            have p := pos ((gyro a b g).flow ⟨0, v.x, v.y, 0⟩) (by
              simp only [Sys.flow, gyro]
              refine ne ?_
              by_cases h1 : v.y = 0
              · refine Or.inr (Or.inr (Or.inr ?_))
                have h2 : v.x ≠ 0 := fun h2 => hv (V2.ext h2 h1)
                rw [h1]; intro z
                have : b * v.x = 0 := by grind
                grind
              · exact Or.inl h1)
            have s := sk ((gyro a b g).flow ⟨0, v.x, v.y, 0⟩) ⟨0, v.x, v.y, 0⟩
            have e : P.val ((gyro a b g).flow ⟨0, v.x, v.y, 0⟩)
                = P.pol ((gyro a b g).flow ⟨0, v.x, v.y, 0⟩) ((gyro a b g).flow ⟨0, v.x, v.y, 0⟩) := rfl
            rw [e, s] at p
            have t := congrArg (fun k => k * (v.x * v.y)) sy
            simp only [Q4.pol, Sys.flow, gyro] at p t; simp only [Q2.val]; grind)
        have sw : spread b a (-g) = spread a b g := by simp only [spread]; grind
        rw [sw] at r
        refine ⟨by have := r.1; grind, r.2.1, by have := r.2.2; grind⟩
    · left
      have sy : P.xx * g + P.xv * (b - g * g) = P.xv * a - P.vv * (g * a) := by
        have h1 := sk ⟨1, 0, 0, 0⟩ ((gyro a b g).flow ⟨0, 0, 0, 1⟩)
        have h2 := sk ⟨0, 0, 0, 1⟩ ((gyro a b g).flow ⟨1, 0, 0, 0⟩)
        have h3 := sk ⟨1, 0, 0, 0⟩ ⟨0, 0, 0, 1⟩
        simp only [Q4.pol, Sys.flow, gyro] at h1 h2 h3; grind
      exact plane_obstruction (P := ⟨P.xx, P.xv, P.vv⟩) (a := a) (b := b) (g := g)
          (.of_pos fun v hv => by
            have := pos ⟨v.x, 0, 0, v.y⟩ (by
              refine ne ?_
              by_cases h1 : v.x = 0
              · by_cases h2 : v.y = 0
                · exact absurd (V2.ext h1 h2) hv
                · exact Or.inr (Or.inr (Or.inr h2))
              · exact Or.inl h1)
            simp only [Q4.val, Q4.pol] at this; simp only [Q2.val]; grind)
          hg
          sy
          (.of_pos fun v hv => by
            have p := pos ((gyro a b g).flow ⟨v.x, 0, 0, v.y⟩) (by
              simp only [Sys.flow, gyro]
              refine ne ?_
              by_cases h1 : v.y = 0
              · refine Or.inr (Or.inr (Or.inl ?_))
                have h2 : v.x ≠ 0 := fun h2 => hv (V2.ext h2 h1)
                rw [h1]; intro z
                have : a * v.x = 0 := by grind
                grind
              · exact Or.inr (Or.inl h1))
            have s := sk ((gyro a b g).flow ⟨v.x, 0, 0, v.y⟩) ⟨v.x, 0, 0, v.y⟩
            have e : P.val ((gyro a b g).flow ⟨v.x, 0, 0, v.y⟩)
                = P.pol ((gyro a b g).flow ⟨v.x, 0, 0, v.y⟩) ((gyro a b g).flow ⟨v.x, 0, 0, v.y⟩) := rfl
            rw [e, s] at p
            have t := congrArg (fun k => k * (v.x * v.y)) sy
            simp only [Q4.pol, Sys.flow, gyro] at p t; simp only [Q2.val]; grind)
  · have pos_of : ∀ {P : Q4 K} {l : K}, 0 < l → (∀ z, l * z.nsq ≤ P.val z) → ∀ z, z ≠ Z4.zero → 0 < P.val z :=
      fun h0 h z hz => by have := mul_pos h0 (Z4.nsq_pos hz); have := h z; grind
    rintro (⟨hab, hq, hd⟩ | ⟨rfl, rfl⟩)
    · rcases lt_or_le 0 a with ha | ha
      · obtain ⟨l, l0, hl⟩ := pencil_positive ha (pos_of_mul_pos ha hab) hq hd
        exact ⟨_, pos_of l0 hl, pencil_conserved a b g _⟩
      · -- both directions stable: the energy itself works
        have ha' : 0 < -a := by
          by_cases z : a = 0
          · rw [z] at hab; grind
          · grind
        have hb' : 0 < -b := pos_of_mul_pos ha' (by grind)
        obtain ⟨l1, p1, q1, q2⟩ := below _ _ ha' hb'
        obtain ⟨l, p, r1, r2⟩ := below l1 1 p1 (by grind)
        refine ⟨energy a b, pos_of p fun z => ?_, fun m => ?_⟩
        · have h1 := mul_nonneg (show 0 ≤ -a - l by grind) (sq_nonneg z.x)
          have h2 := mul_nonneg (show 0 ≤ -b - l by grind) (sq_nonneg z.y)
          have h3 := mul_nonneg (show 0 ≤ 1 - l by grind) (sq_nonneg z.u)
          have h4 := mul_nonneg (show 0 ≤ 1 - l by grind) (sq_nonneg z.v)
          simp only [energy, Q4.val, Q4.pol, Z4.nsq]; grind
        · have := energy_drift (gyro a b g) m rfl
          simp only [gyro] at this ⊢; rw [this]; grind
    · -- no static force: velocity and guiding centre are conserved
      have gg := sq_pos hg
      refine ⟨⟨g * g, g * g, 2, 2, 0, 0, g, -g, 0, 0⟩, fun z hz => ?_, fun m => ?_⟩
      · have n := Z4.nsq_pos hz
        have hx := sq_nonneg (g * z.x + z.v); have hy := sq_nonneg (g * z.y - z.u)
        have hu := sq_nonneg z.u; have hv := sq_nonneg z.v
        have e : Q4.val ⟨g * g, g * g, 2, 2, 0, 0, g, -g, 0, 0⟩ z
            = (g * z.x + z.v) * (g * z.x + z.v) + (g * z.y - z.u) * (g * z.y - z.u) + z.u * z.u + z.v * z.v := by
          simp only [Q4.val, Q4.pol]; grind
        rw [e]
        by_cases k : z.u * z.u + z.v * z.v = 0
        · have u0 : z.u * z.u = 0 := by grind
          have v0 : z.v * z.v = 0 := by grind
          have u0 : z.u = 0 := by grind
          have v0 : z.v = 0 := by grind
          simp only [Z4.nsq] at n
          rw [u0, v0] at n ⊢
          have := mul_pos gg (show 0 < z.x * z.x + z.y * z.y by grind)
          grind
        · grind
      · simp only [Q4.pol, Sys.flow, gyro]; grind

/-! ### The isotropic case: energy plus a Casimir-type invariant -/

/-- Twice the conserved angular momentum of the coupled motion. -/
def swirl (g : K) : Q4 K := ⟨g, g, 0, 0, 0, 0, 1, -1, 0, 0⟩
/-- Energy plus `mu` times the invariant. -/
def energyCasimir (k g mu : K) : Q4 K :=
  ⟨-k + mu * g, -k + mu * g, 1, 1, 0, 0, mu, -mu, 0, 0⟩

theorem energyCasimir_eq (k g mu : K) (z : Z4 K) :
    (energyCasimir k g mu).val z = (energy k k).val z + mu * (swirl g).val z := by
  simp only [energyCasimir, energy, swirl, Q4.val, Q4.pol]; grind

theorem swirl_conserved (k g : K) (m : Z4 K) : (swirl g).pol m ((gyro k k g).flow m) = 0 := by
  simp only [swirl, Q4.pol, Sys.flow, gyro]; grind

/-- In the frame turning at rate `-mu` the potential becomes `mu g - mu^2 - k`. -/
theorem energyCasimir_frame (k g mu : K) (z : Z4 K) : (energyCasimir k g mu).val z
    = (z.u - mu * z.y) * (z.u - mu * z.y) + (z.v + mu * z.x) * (z.v + mu * z.x)
      + (mu * g - mu * mu - k) * (z.x * z.x + z.y * z.y) := by
  simp only [energyCasimir, Q4.val, Q4.pol]; grind

/-- **Energy-Casimir certificate, sharp.** Some `mu` makes `H + mu C` positive definite iff `g^2 > 4 k`. -/
theorem energyCasimir_iff (k g : K) :
    (∃ mu, ∀ z, z ≠ Z4.zero → 0 < (energyCasimir k g mu).val z) ↔ 4 * k < g * g := by
  constructor
  · rintro ⟨mu, h⟩
    have a := h ⟨1, 0, 0, -mu⟩ (by intro e; simp only [Z4.zero, Z4.mk.injEq] at e; grind)
    rw [energyCasimir_frame] at a
    have := sq_nonneg (g - 2 * mu)
    dsimp only at a; grind
  · intro h
    refine ⟨g / 2, fun z hz => ?_⟩
    rw [energyCasimir_frame]
    have n := Z4.nsq_pos hz
    have m : 0 < g / 2 * g - g / 2 * (g / 2) - k := by grind
    generalize g / 2 = mu at *
    generalize mu * g - mu * mu - k = N at *
    have h1 := sq_nonneg (z.u - mu * z.y); have h2 := sq_nonneg (z.v + mu * z.x)
    have hx := sq_nonneg z.x; have hy := sq_nonneg z.y
    by_cases t : z.x * z.x + z.y * z.y = 0
    · have x0 : z.x * z.x = 0 := by grind
      have y0 : z.y * z.y = 0 := by grind
      have x0 : z.x = 0 := by grind
      have y0 : z.y = 0 := by grind
      simp only [Z4.nsq] at n
      rw [x0, y0] at n ⊢; grind
    · have := mul_pos m (show 0 < z.x * z.x + z.y * z.y by grind)
      grind
end Gyro
end FloquetEscape
