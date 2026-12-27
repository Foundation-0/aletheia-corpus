import GridResilience.Calculus
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace GridResilience
/-! ## 6. Loss of generation: inertia limits the first rate, droop limits the final error

`P` is the lost power, `M` the inertia, `D` the damping or droop of the load, `w` the frequency deviation.
Statements named `Swing`, `Governor`, `Turbine` and `TwoArea` are about solutions of differential equations
over a complete ordered field. They say what every solution does; they do not construct one. -/
section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-! ### One lumped area: `M w' + D w = -P` -/

structure Swing (M D P : K) (w w' : K → K) : Prop where
  rest : w 0 = 0
  rate : ∀ t, 0 ≤ t → Rate w t (w' t)
  law : ∀ t, 0 ≤ t → M * w' t + D * w t = -P

/-- **Initial rate.** It equals `-P / M` for every damping `D`. -/
theorem rocof_initial {M D P : K} {w w' : K → K} (hM : 0 < M) (S : Swing M D P w w') : w' 0 = -P / M := by
  have := S.law 0 (Std.le_refl _)
  rw [S.rest] at this
  have : M ≠ 0 := by grind
  grind

/-- **Rest point.** Wherever the frequency stops moving it equals `-P / D`, for every inertia `M`. -/
theorem droop_steady {M D P : K} {w w' : K → K} (hD : 0 < D) (S : Swing M D P w w') {t : K} (ht : 0 ≤ t)
    (still : w' t = 0) : w t = -P / D := by
  have := S.law t ht
  have : D ≠ 0 := by grind
  grind

theorem swing_band (C : Complete K) {M D P : K} {w w' : K → K} (hM : 0 < M) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (S : Swing M D P w w') {t : K} (ht : 0 ≤ t) : w t ≤ 0 ∧ -P ≤ D * w t := by
  have one : (0 : K) < 1 := by grind
  constructor
  · refine barrier C ht one (fun s a _ => S.rate s a) (by rw [S.rest]; exact Std.le_refl _) fun s a _ p _ => ?_
    have := S.law s a
    have := mul_nonneg hD (Std.le_of_lt p)
    have : M * w' s ≤ M * 0 := by grind
    exact le_of_mul_le_mul hM this
  · have := barrier C (f := fun s => -D * w s + -P) (f' := fun s => -D * w' s + 0) ht one
      (fun s a _ => ((S.rate s a).smul (-D)).add (Rate.const _ s)) (by rw [S.rest]; grind) fun s a _ p _ => by
        have := S.law s a
        have : 0 ≤ w' s := nonneg_of_mul_nonneg hM (by grind)
        have := mul_nonneg hD this
        grind
    grind

/-- The initial rate is the largest one. -/
theorem swing_rocof (C : Complete K) {M D P : K} {w w' : K → K} (hM : 0 < M) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (S : Swing M D P w w') {t : K} (ht : 0 ≤ t) : -P ≤ M * w' t ∧ M * w' t ≤ 0 := by
  have b := swing_band C hM hD hP S ht
  have := S.law t ht
  have := mul_nonneg hD (show 0 ≤ -w t by grind)
  grind

/-- The frequency error comes arbitrarily close to `P / D`. More inertia only delays this. -/
theorem swing_reaches (C : Complete K) {M D P : K} {w w' : K → K} (hM : 0 < M) (hD : 0 < D)
    (S : Swing M D P w w') {e : K} (he : 0 < e) : ∃ t, 0 ≤ t ∧ D * w t < -P + e := by
  refine Classical.byContradiction fun no => ?_
  have all : ∀ t, 0 ≤ t → -P + e ≤ D * w t := fun t ht => by
    rcases lt_or_le (D * w t) (-P + e) with k | k
    · exact absurd ⟨t, ht, k⟩ no
    · exact k
  -- then `w` falls at rate at least `e / M` forever, and so does `D w`
  have q : 0 < e / M := div_pos he hM
  have a0 := all 0 (Std.le_refl _)
  rw [S.rest] at a0
  have g : ∀ T, 0 ≤ T → w T ≤ w 0 + -(e / M) * T := fun T hT =>
    growth_le C _ hT (fun t a _ => S.rate t a) fun t a _ => by
      have := S.law t a; have := all t a; have := mul_div_self (b := e) hM
      exact le_of_mul_le_mul hM (by grind)
  have dq := mul_pos hD q
  have T0 : 0 ≤ (P + 1) / (D * (e / M)) ∨ P + 1 < 0 := by
    rcases lt_or_le (P + 1) 0 with k | k
    · exact .inr k
    · exact .inl (div_nonneg k dq)
  rcases T0 with T0 | k
  · have g1 := mul_le_mul_left (Std.le_of_lt hD) (g _ T0)
    have a1 := all _ T0
    have := mul_div_self (b := P + 1) dq
    rw [S.rest] at g1
    grind
  · grind

/-- **Sizing theorem for one area.** The rate limit `R` and the deviation limit `W` both hold for all time if
and only if `P ≤ M R` and `P ≤ D W`. The first condition contains no `D` and the second contains no `M`, so
neither resource can replace the other. -/
theorem sizing_iff (C : Complete K) {M D P R W : K} {w w' : K → K} (hM : 0 < M) (hD : 0 < D) (hP : 0 ≤ P)
    (S : Swing M D P w w') :
    (∀ t, 0 ≤ t → Within R (w' t) ∧ Within W (w t)) ↔ P ≤ M * R ∧ P ≤ D * W := by
  constructor
  · intro h
    have h0 := (h 0 (Std.le_refl _)).1.1
    have l0 := S.law 0 (Std.le_refl _)
    rw [S.rest] at l0
    have := mul_le_mul_left (Std.le_of_lt hM) h0
    refine ⟨by grind, ?_⟩
    rcases lt_or_le (D * W) P with k | k
    · obtain ⟨t, t0, ht⟩ := swing_reaches C hM hD S (show 0 < P - D * W by grind)
      have := mul_le_mul_left (Std.le_of_lt hD) (h t t0).2.1
      grind
    · exact k
  · rintro ⟨a, b⟩ t ht
    have r := swing_rocof C hM (Std.le_of_lt hD) hP S ht
    have v := swing_band C hM (Std.le_of_lt hD) hP S ht
    have R0 : 0 ≤ R := nonneg_of_mul_nonneg hM (by grind)
    have W0 : 0 ≤ W := nonneg_of_mul_nonneg hD (by grind)
    exact ⟨⟨le_of_mul_le_mul hM (by grind), le_of_mul_le_mul hM (by have := mul_nonneg (Std.le_of_lt hM) R0; grind)⟩,
      ⟨le_of_mul_le_mul hD (by grind), by grind⟩⟩

/-! ### Governor that integrates the frequency error -/

structure Governor (M D k P : K) (w g w' g' : K → K) : Prop where
  rest : w 0 = 0 ∧ g 0 = 0
  rate : ∀ t, 0 ≤ t → Rate w t (w' t) ∧ Rate g t (g' t)
  swing : ∀ t, 0 ≤ t → M * w' t = -P + g t - D * w t
  act : ∀ t, 0 ≤ t → g' t = -k * w t

/-- **Energy identity in integrated form.** `(M w')^2 + k M w^2` never exceeds its initial value `P^2`. -/
theorem governor_energy (C : Complete K) {M D k P : K} {w g w' g' : K → K} (hM : 0 < M) (hD : 0 ≤ D)
    (G : Governor M D k P w g w' g') {t : K} (ht : 0 ≤ t) :
    M * w' t * (M * w' t) + k * M * (w t * w t) ≤ P * P := by
  have e := energy_decays C (a := 1) (b := k * M) (c := 0) (x := fun s => g s + (-D * w s + -P)) (y := w) (z := w)
    (x' := fun s => g' s + (-D * w' s + 0)) (y' := w') (z' := w')
    (fun s hs => (G.rate s hs).2.add (((G.rate s hs).1.smul (-D)).add (Rate.const _ s)))
    (fun s hs => (G.rate s hs).1) (fun s hs => (G.rate s hs).1) 0 (fun s hs => by
      have a := G.swing s hs; have b := G.act s hs
      have := mul_nonneg hD (mul_nonneg (Std.le_of_lt hM) (sq_nonneg (w' s)))
      rw [b]
      have : g s + (-D * w s + -P) = M * w' s := by grind
      rw [this]; grind) ht
  have a := G.swing t ht
  have : g t + (-D * w t + -P) = M * w' t := by grind
  simp only [this, G.rest.1, G.rest.2] at e
  grind

/-- **Sufficient size, for any damping.** `P ≤ M R` and `P^2 ≤ k M W^2` keep both limits for all time. -/
theorem governor_safe (C : Complete K) {M D k P R W : K} {w g w' g' : K → K} (hM : 0 < M) (hD : 0 ≤ D)
    (hk : 0 < k) (hW : 0 ≤ W) (G : Governor M D k P w g w' g') (hP : 0 ≤ P) (a : P ≤ M * R)
    (b : P * P ≤ k * M * (W * W)) {t : K} (ht : 0 ≤ t) : Within R (w' t) ∧ Within W (w t) := by
  have e := governor_energy C hM hD G ht
  have km := mul_pos hk hM
  have s1 := mul_nonneg (Std.le_of_lt km) (sq_nonneg (w t))
  have s2 := sq_nonneg (M * w' t)
  constructor
  · have : Within P (M * w' t) := (within_iff_sq hP).2 (by grind)
    exact ⟨le_of_mul_le_mul hM (by have := this.1; grind), le_of_mul_le_mul hM (by have := this.2; grind)⟩
  · exact (within_iff_sq hW).2 (le_of_mul_le_mul km (by grind))

/-- **Exact size without damping.** The two inequalities are then also necessary, so
`M ≥ max (P / R) (P^2 / (k W^2))` is the least safe inertia. By `governor_safe`, zero damping is the worst case. -/
theorem governor_sizing_iff (C : Complete K) {M k P R W : K} {w g w' g' : K → K} (hM : 0 < M) (hk : 0 < k)
    (hP : 0 ≤ P) (hW : 0 ≤ W) (G : Governor M 0 k P w g w' g') :
    (∀ t, 0 ≤ t → Within R (w' t) ∧ Within W (w t)) ↔ P ≤ M * R ∧ P * P ≤ k * M * (W * W) := by
  constructor
  · intro h
    have s0 := G.swing 0 (Std.le_refl _)
    rw [G.rest.1, G.rest.2] at s0
    have := mul_le_mul_left (Std.le_of_lt hM) (h 0 (Std.le_refl _)).1.1
    refine ⟨by grind, ?_⟩
    refine Classical.byContradiction fun no => ?_
    have km := mul_pos hk hM
    -- `u = M w'` satisfies `u^2 + k M w^2 = P^2`, so it stays away from zero by a fixed amount `n`
    have cons : ∀ t, 0 ≤ t → P * P ≤ (g t - P) * (g t - P) + k * M * (w t * w t) := fun t ht => by
      have e := energy_decays C (a := -1) (b := -(k * M)) (c := 0) (x := fun s => g s + -P) (y := w) (z := w)
        (x' := fun s => g' s + 0) (y' := w') (z' := w') (fun s hs => (G.rate s hs).2.add (Rate.const _ s))
        (fun s hs => (G.rate s hs).1) (fun s hs => (G.rate s hs).1) 0 (fun s hs => by
          have a := G.swing s hs; have b := G.act s hs
          have : g s + -P = M * w' s := by grind
          rw [b, this]; grind) ht
      simp only [G.rest.1, G.rest.2] at e; grind
    have pp : 0 < P := by
      by_cases z : P = 0
      · subst z; have := mul_nonneg (Std.le_of_lt km) (sq_nonneg W); grind
      · grind
    let n := (P * P - k * M * (W * W)) / P
    have n0 : 0 < n := div_pos (by grind) pp
    have nP : P * n = P * P - k * M * (W * W) := mul_div_self pp
    have far : ∀ t, 0 ≤ t → P * n ≤ (g t - P) * (g t - P) := fun t ht => by
      have a := cons t ht
      have := mul_le_mul_left (Std.le_of_lt km) ((within_iff_sq hW).1 (h t ht).2)
      grind
    have low : ∀ t, 0 ≤ t → -P ≤ g t - P := fun t ht => by
      have e := governor_energy C hM (Std.le_refl _) G ht
      have a := G.swing t ht
      have : M * w' t = g t - P := by grind
      rw [this] at e
      exact ((within_iff_sq hP).2 (by
        have := mul_nonneg (Std.le_of_lt km) (sq_nonneg (w t)); grind)).1
    have down : ∀ T, 0 ≤ T → g T - P ≤ -n := fun T hT => by
      have := barrier C (f := fun s => g s + (-P + n)) (f' := fun s => g' s + 0) hT n0
        (fun s hs _ => (G.rate s hs).2.add (Rate.const _ s)) (by
          rw [G.rest.2]
          have := mul_nonneg (Std.le_of_lt km) (sq_nonneg W)
          have : P * n ≤ P * P := by grind
          have := le_of_mul_le_mul pp this; grind)
        (fun s hs _ p q => by
          exfalso
          have f := far s hs
          have l := low s hs
          have : 0 ≤ -(g s - P) := by grind
          have := mul_pos (show 0 < n + (g s - P) by grind) pp
          have := mul_nonneg ‹0 ≤ -(g s - P)› (show 0 ≤ P + (g s - P) by grind)
          grind)
      grind
    -- so the frequency falls at a fixed rate forever, past every limit
    have T0 : 0 ≤ (M * W + 1) / n := div_nonneg (by have := mul_nonneg (Std.le_of_lt hM) hW; grind) n0
    have fall := growth_le C (f := fun s => M * w s) (f' := fun s => M * w' s) (-n) T0
      (fun s hs _ => (G.rate s hs).1.smul M) fun s hs _ => by
        have := G.swing s hs; have := down s hs; grind
    simp only [G.rest.1] at fall
    have := mul_div_self (b := M * W + 1) n0
    have := mul_le_mul_left (Std.le_of_lt hM) (h _ T0).2.1
    grind
  · rintro ⟨a, b⟩ t ht
    exact governor_safe C hM (Std.le_refl _) hk hW G hP a b ht

/-! ### Reserve that ramps at a fixed rate -/

/-- Until time `P / r` the reserve `r t` is still short of the loss. -/
structure Ramp (M r P : K) (w w' : K → K) : Prop where
  rest : w 0 = 0
  rate : ∀ t, 0 ≤ t → Rate w t (w' t)
  law : ∀ t, 0 ≤ t → r * t ≤ P → M * w' t = -P + r * t

/-- The solution is a parabola: `2 M w(t) = r t^2 - 2 P t`. -/
theorem ramp_solution (C : Complete K) {M r P : K} {w w' : K → K} (hr : 0 < r) (S : Ramp M r P w w') {t : K}
    (ht : 0 ≤ t) (h : r * t ≤ P) : 2 * (M * w t) = r * (t * t) - 2 * (P * t) := by
  have law : ∀ s, 0 ≤ s → s ≤ t → M * w' s = -P + r * s := fun s a b =>
    S.law s a (by have := mul_le_mul_left (Std.le_of_lt hr) b; grind)
  have rate : ∀ s, 0 ≤ s → ∀ c : K, Rate (fun u => c * (2 * M * w u + (-r * (u * u) + 2 * P * u))) s
      (c * (2 * M * w' s + (-r * (2 * (s * 1)) + 2 * P * 1))) := fun s a c =>
    (((S.rate s a).smul (2 * M)).add (((Rate.time s).sq.smul (-r)).add ((Rate.time s).smul (2 * P)))).smul c
  have up := growth_le C 0 ht (fun s a _ => rate s a 1) fun s a b => by have := law s a b; grind
  have dn := growth_le C 0 ht (fun s a _ => rate s a (-1)) fun s a b => by have := law s a b; grind
  simp only [S.rest] at up dn
  grind

/-- The parabola does solve the equations, so `Ramp` is not an empty hypothesis in any ordered field. -/
theorem ramp_exists {M r P : K} (hM : 0 < M) :
    Ramp M r P (fun t => (2 * M)⁻¹ * (r * (t * t) + -(2 * P) * t)) (fun t => (2 * M)⁻¹ * (r * (2 * (t * 1)) + -(2 * P) * 1)) :=
  ⟨by grind, fun t _ => (((Rate.time t).sq.smul r).add ((Rate.time t).smul (-(2 * P)))).smul _, fun t _ _ => by
    have : 2 * M ≠ 0 := by grind
    grind⟩

/-- **Exact nadir for a ramping reserve.** The lowest point is `-P^2 / (2 r M)`, reached at time `P / r`, so the
limit `W` holds during the fall if and only if `P^2 ≤ 2 r M W`. Inertia and ramp rate trade one for one. -/
theorem ramp_sizing_iff (C : Complete K) {M r P W : K} {w w' : K → K} (hM : 0 < M) (hr : 0 < r) (hP : 0 ≤ P)
    (S : Ramp M r P w w') : (∀ t, 0 ≤ t → r * t ≤ P → -W ≤ w t) ↔ P * P ≤ 2 * (r * M) * W := by
  have rm := mul_pos hr hM
  constructor
  · intro h
    have e : r * (P / r) = P := mul_div_self hr
    have t0 := div_nonneg hP hr
    have s := ramp_solution C hr S t0 (by rw [e]; exact Std.le_refl _)
    have l := mul_le_mul_left (Std.le_of_lt rm) (h _ t0 (by rw [e]; exact Std.le_refl _))
    have : 2 * (r * M * w (P / r)) = -(P * P) := by
      have : 2 * (r * M * w (P / r)) = r * (2 * (M * w (P / r))) := by grind
      rw [this, s]
      generalize P / r = T at *
      rw [← e]; grind
    grind
  · intro h t ht hh
    have s := ramp_solution C hr S ht hh
    refine le_of_mul_le_mul rm ?_
    have := sq_nonneg (r * t - P)
    have : 2 * (r * M * w t) = r * (r * (t * t) - 2 * (P * t)) := by rw [← s]; grind
    grind

/-! ### Turbine with a lag, `T g' = -g - k w` -/

structure Turbine (M D k T P : K) (w g w' g' : K → K) : Prop where
  rest : w 0 = 0 ∧ g 0 = 0
  rate : ∀ t, 0 ≤ t → Rate w t (w' t) ∧ Rate g t (g' t)
  swing : ∀ t, 0 ≤ t → M * w' t = -P + g t - D * w t
  act : ∀ t, 0 ≤ t → T * g' t = -g t - k * w t

/-- **Sufficient size for a lagging turbine.** With total droop `S = D + k`, the limits hold for all time once
`P ≤ M R`, `P ≤ S W` and `P^2 (M + T k) ≤ M (S W - P)^2`. -/
theorem turbine_safe (C : Complete K) {M D k T P R W : K} {w g w' g' : K → K} (hM : 0 < M) (hD : 0 ≤ D)
    (hk : 0 < k) (hT : 0 < T) (hP : 0 ≤ P) (G : Turbine M D k T P w g w' g') (a : P ≤ M * R)
    (b : P ≤ (D + k) * W) (c : P * P * (M + T * k) ≤ M * (((D + k) * W - P) * ((D + k) * W - P)))
    {t : K} (ht : 0 ≤ t) : Within R (w' t) ∧ Within W (w t) := by
  have km := mul_pos hk hM
  have kT := mul_pos hk hT
  have S0 : 0 < D + k := by grind
  constructor
  · -- the rates `w'`, `g'` obey the same equations without the load, starting from `-P / M` and `0`
    have e := energy_decays C (a := k * T) (b := M) (c := 0) (x := fun s => g s + (-D * w s + -P))
      (y := fun s => -1 * g s + -k * w s) (z := w) (x' := fun s => g' s + (-D * w' s + 0))
      (y' := fun s => -1 * g' s + -k * w' s) (z' := w')
      (fun s hs => (G.rate s hs).2.add (((G.rate s hs).1.smul (-D)).add (Rate.const _ s)))
      (fun s hs => ((G.rate s hs).2.smul (-1)).add ((G.rate s hs).1.smul (-k)))
      (fun s hs => (G.rate s hs).1) 0 (fun s hs => by
        have a := G.swing s hs; have b := G.act s hs
        have h1 : g s + (-D * w s + -P) = M * w' s := by grind
        have h2 : -1 * g s + -k * w s = T * g' s := by grind
        rw [h1, h2]
        have q1 := mul_nonneg hD (mul_nonneg (Std.le_of_lt kT) (mul_nonneg (Std.le_of_lt hM) (sq_nonneg (w' s))))
        have q2 := mul_nonneg (Std.le_of_lt hM) (mul_nonneg (Std.le_of_lt hT) (sq_nonneg (g' s)))
        grind) ht
    have h1 : g t + (-D * w t + -P) = M * w' t := by have := G.swing t ht; grind
    simp only [h1, G.rest.1, G.rest.2] at e
    have q := mul_nonneg (Std.le_of_lt hM) (sq_nonneg (-1 * g t + -k * w t))
    have : M * w' t * (M * w' t) ≤ P * P := le_of_mul_le_mul kT (by grind)
    have w1 : Within P (M * w' t) := (within_iff_sq hP).2 this
    exact ⟨le_of_mul_le_mul hM (by have := w1.1; grind), le_of_mul_le_mul hM (by have := w1.2; grind)⟩
  · -- distance from the rest point `w = -P / S`, `g = k P / S`
    have e := energy_decays C (a := k * M) (b := T) (c := 0) (x := fun s => (D + k) * w s + P)
      (y := fun s => (D + k) * g s + -(k * P)) (z := w) (x' := fun s => (D + k) * w' s + 0)
      (y' := fun s => (D + k) * g' s + 0) (z' := w')
      (fun s hs => ((G.rate s hs).1.smul _).add (Rate.const _ s))
      (fun s hs => ((G.rate s hs).2.smul _).add (Rate.const _ s))
      (fun s hs => (G.rate s hs).1) 0 (fun s hs => by
        have a := G.swing s hs; have b := G.act s hs
        have q1 := mul_nonneg (mul_nonneg (Std.le_of_lt hk) hD) (sq_nonneg ((D + k) * w s + P))
        have q2 := sq_nonneg ((D + k) * g s + -(k * P))
        have : k * M * (((D + k) * w s + P) * ((D + k) * w' s + 0)) + T * (((D + k) * g s + -(k * P)) * ((D + k) * g' s + 0))
            = k * ((D + k) * w s + P) * ((D + k) * (M * w' s)) + ((D + k) * g s + -(k * P)) * ((D + k) * (T * g' s)) := by grind
        rw [this, a, b]; grind) ht
    simp only [G.rest.1, G.rest.2] at e
    have q := mul_nonneg (Std.le_of_lt hT) (sq_nonneg ((D + k) * g t + -(k * P)))
    have k1 := mul_le_mul_left (Std.le_of_lt hk) c
    have : ((D + k) * w t + P) * ((D + k) * w t + P) ≤ ((D + k) * W - P) * ((D + k) * W - P) :=
      le_of_mul_le_mul km (by grind)
    have w1 := (within_iff_sq (show 0 ≤ (D + k) * W - P by grind)).2 this
    exact ⟨le_of_mul_le_mul S0 (by have := w1.1; grind), le_of_mul_le_mul S0 (by have := w1.2; grind)⟩

/-- **What no inertia can repair.** Any lagging turbine that respects the limits has `P ≤ M R` and
`P ≤ (D + k) W`. The second condition mentions neither the inertia nor the lag. -/
theorem turbine_needs (C : Complete K) {M D k T P R W : K} {w g w' g' : K → K} (hM : 0 < M) (hD : 0 < D)
    (hk : 0 < k) (hT : 0 < T) (G : Turbine M D k T P w g w' g')
    (h : ∀ t, 0 ≤ t → Within R (w' t) ∧ Within W (w t)) : P ≤ M * R ∧ P ≤ (D + k) * W := by
  have s0 := G.swing 0 (Std.le_refl _)
  rw [G.rest.1, G.rest.2] at s0
  have := mul_le_mul_left (Std.le_of_lt hM) (h 0 (Std.le_refl _)).1.1
  refine ⟨by grind, Classical.byContradiction fun no => ?_⟩
  have S0 : 0 < D + k := by grind
  have n0 : 0 < P - (D + k) * W := by grind
  refine energy_cannot_drain C (a := k * M) (b := T) (c := 0) (x := fun s => (D + k) * w s + P)
      (y := fun s => (D + k) * g s + -(k * P)) (z := w) (x' := fun s => (D + k) * w' s + 0)
      (y' := fun s => (D + k) * g' s + 0) (z' := w') (Std.le_of_lt (mul_pos hk hM)) (Std.le_of_lt hT)
      (Std.le_refl _) (fun s hs => ((G.rate s hs).1.smul _).add (Rate.const _ s))
      (fun s hs => ((G.rate s hs).2.smul _).add (Rate.const _ s)) (fun s hs => (G.rate s hs).1)
      (m := 2 * (k * D * ((P - (D + k) * W) * (P - (D + k) * W))))
      (by have := mul_pos (mul_pos hk hD) (mul_pos n0 n0); grind) fun s hs => ?_
  have a := G.swing s hs; have b := G.act s hs
  have l := mul_le_mul_left (Std.le_of_lt S0) (h s hs).2.1
  have x0 : P - (D + k) * W ≤ (D + k) * w s + P := by grind
  have xx : (P - (D + k) * W) * (P - (D + k) * W) ≤ ((D + k) * w s + P) * ((D + k) * w s + P) := by
    have := mul_nonneg (show 0 ≤ (D + k) * w s + P - (P - (D + k) * W) by grind)
      (show 0 ≤ (D + k) * w s + P + (P - (D + k) * W) by grind)
    grind
  have q1 := mul_le_mul_left (Std.le_of_lt (mul_pos hk hD)) xx
  have q2 := sq_nonneg ((D + k) * g s + -(k * P))
  have s1 : (D + k) * (M * w' s) = -D * ((D + k) * w s + P) + ((D + k) * g s + -(k * P)) := by rw [a]; grind
  have s2 : (D + k) * (T * g' s) = -((D + k) * g s + -(k * P)) - k * ((D + k) * w s + P) := by rw [b]; grind
  generalize (D + k) * w s + P = x at *
  generalize (D + k) * g s + -(k * P) = y at *
  have : k * M * (x * ((D + k) * w' s + 0)) + T * (y * ((D + k) * g' s + 0))
      = k * x * ((D + k) * (M * w' s)) + y * ((D + k) * (T * g' s)) := by grind
  rw [this, s1, s2]
  grind

/-! ### Two areas joined by a tie line -/

/-- Area 1 loses `P`. The tie flow `f` leaves area 1 and changes at rate `T (w1 - w2)`. -/
structure TwoArea (M1 M2 D1 D2 T P : K) (w1 w2 f w1' w2' f' : K → K) : Prop where
  rest : w1 0 = 0 ∧ w2 0 = 0 ∧ f 0 = 0
  rate : ∀ t, 0 ≤ t → Rate w1 t (w1' t) ∧ Rate w2 t (w2' t) ∧ Rate f t (f' t)
  swing1 : ∀ t, 0 ≤ t → M1 * w1' t = -P - f t - D1 * w1 t
  swing2 : ∀ t, 0 ≤ t → M2 * w2' t = f t - D2 * w2 t
  tie : ∀ t, 0 ≤ t → f' t = T * (w1 t - w2 t)

/-- **The initial rate is local.** The area that loses generation starts at `-P / M1`, the other area at zero.
The inertia-weighted average starts at `-P / (M1 + M2)`, which is smaller and hides the local rate. -/
theorem two_area_start {M1 M2 D1 D2 T P : K} {w1 w2 f w1' w2' f' : K → K} (h1 : 0 < M1) (h2 : 0 < M2) (hP : 0 < P)
    (S : TwoArea M1 M2 D1 D2 T P w1 w2 f w1' w2' f') :
    w1' 0 = -P / M1 ∧ w2' 0 = 0 ∧ (M1 * w1' 0 + M2 * w2' 0) / (M1 + M2) = -P / (M1 + M2)
      ∧ P / (M1 + M2) < P / M1 := by
  have a := S.swing1 0 (Std.le_refl _)
  have b := S.swing2 0 (Std.le_refl _)
  rw [S.rest.1, S.rest.2.2] at a
  rw [S.rest.2.1, S.rest.2.2] at b
  have m1 : M1 ≠ 0 := by grind
  have z : w2' 0 = 0 := by have : M2 ≠ 0 := by grind
                           grind
  refine ⟨by grind, z, by rw [z]; grind, (lt_div_iff h1).2 ?_⟩
  have e := mul_div_self (b := P) (show 0 < M1 + M2 by grind)
  have := mul_pos h2 (div_pos hP (show 0 < M1 + M2 by grind))
  grind

/-- **Sufficient size for two areas.** With `S = D1 + D2`, both areas respect both limits for all time once
`P ≤ M1 R`, `P^2 ≤ M1 M2 R^2`, `P ≤ S W` and `P^2 (T (M1 + M2) + D2^2) ≤ T Mi (S W - P)^2` for `i = 1, 2`. -/
theorem two_area_safe (C : Complete K) {M1 M2 D1 D2 T P R W : K} {w1 w2 f w1' w2' f' : K → K} (h1 : 0 < M1)
    (h2 : 0 < M2) (d1 : 0 ≤ D1) (d2 : 0 ≤ D2) (hS : 0 < D1 + D2) (hT : 0 < T) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (S : TwoArea M1 M2 D1 D2 T P w1 w2 f w1' w2' f') (a : P ≤ M1 * R) (a' : P * P ≤ M1 * M2 * (R * R))
    (b : P ≤ (D1 + D2) * W)
    (c1 : P * P * (T * (M1 + M2) + D2 * D2) ≤ T * M1 * (((D1 + D2) * W - P) * ((D1 + D2) * W - P)))
    (c2 : P * P * (T * (M1 + M2) + D2 * D2) ≤ T * M2 * (((D1 + D2) * W - P) * ((D1 + D2) * W - P)))
    {t : K} (ht : 0 ≤ t) : (Within R (w1' t) ∧ Within W (w1 t)) ∧ Within R (w2' t) ∧ Within W (w2 t) := by
  have tm1 := mul_pos hT h1
  have tm2 := mul_pos hT h2
  -- rates
  have er := energy_decays C (a := T * M2) (b := T * M1) (c := M1 * M2) (x := fun s => -1 * f s + (-D1 * w1 s + -P))
    (y := fun s => f s + -D2 * w2 s) (z := fun s => T * w1 s + -T * w2 s)
    (x' := fun s => -1 * f' s + (-D1 * w1' s + 0)) (y' := fun s => f' s + -D2 * w2' s)
    (z' := fun s => T * w1' s + -T * w2' s)
    (fun s hs => ((S.rate s hs).2.2.smul (-1)).add (((S.rate s hs).1.smul (-D1)).add (Rate.const _ s)))
    (fun s hs => (S.rate s hs).2.2.add ((S.rate s hs).2.1.smul (-D2)))
    (fun s hs => ((S.rate s hs).1.smul T).add ((S.rate s hs).2.1.smul (-T))) 0 (fun s hs => by
      have a := S.swing1 s hs; have b := S.swing2 s hs; have c := S.tie s hs
      have e1 : -1 * f s + (-D1 * w1 s + -P) = M1 * w1' s := by grind
      have e2 : f s + -D2 * w2 s = M2 * w2' s := by grind
      have e3 : T * w1 s + -T * w2 s = f' s := by grind
      rw [e1, e2, e3]
      have q1 := mul_nonneg (mul_nonneg (Std.le_of_lt tm2) (Std.le_of_lt h1)) (mul_nonneg d1 (sq_nonneg (w1' s)))
      have q2 := mul_nonneg (mul_nonneg (Std.le_of_lt tm1) (Std.le_of_lt h2)) (mul_nonneg d2 (sq_nonneg (w2' s)))
      grind) ht
  have e1 : -1 * f t + (-D1 * w1 t + -P) = M1 * w1' t := by have := S.swing1 t ht; grind
  have e2 : f t + -D2 * w2 t = M2 * w2' t := by have := S.swing2 t ht; grind
  simp only [e1, e2, S.rest.1, S.rest.2.1, S.rest.2.2] at er
  have n1 := mul_nonneg (Std.le_of_lt tm2) (sq_nonneg (M1 * w1' t))
  have n2 := mul_nonneg (Std.le_of_lt tm1) (sq_nonneg (M2 * w2' t))
  have n3 := mul_nonneg (mul_nonneg (Std.le_of_lt h1) (Std.le_of_lt h2)) (sq_nonneg (T * w1 t + -T * w2 t))
  -- deviations from the common rest point `-P / S`, tie flow `-D2 P / S`
  have ed := energy_decays C (a := T * M1) (b := T * M2) (c := 1) (x := fun s => (D1 + D2) * w1 s + P)
    (y := fun s => (D1 + D2) * w2 s + P) (z := fun s => (D1 + D2) * f s + D2 * P)
    (x' := fun s => (D1 + D2) * w1' s + 0) (y' := fun s => (D1 + D2) * w2' s + 0) (z' := fun s => (D1 + D2) * f' s + 0)
    (fun s hs => ((S.rate s hs).1.smul _).add (Rate.const _ s))
    (fun s hs => ((S.rate s hs).2.1.smul _).add (Rate.const _ s))
    (fun s hs => ((S.rate s hs).2.2.smul _).add (Rate.const _ s)) 0 (fun s hs => by
      have a := S.swing1 s hs; have b := S.swing2 s hs; have c := S.tie s hs
      have s1 : (D1 + D2) * (M1 * w1' s) = -D1 * ((D1 + D2) * w1 s + P) - ((D1 + D2) * f s + D2 * P) := by rw [a]; grind
      have s2 : (D1 + D2) * (M2 * w2' s) = ((D1 + D2) * f s + D2 * P) - D2 * ((D1 + D2) * w2 s + P) := by rw [b]; grind
      have s3 : (D1 + D2) * f' s = T * (((D1 + D2) * w1 s + P) - ((D1 + D2) * w2 s + P)) := by rw [c]; grind
      generalize (D1 + D2) * w1 s + P = x at *
      generalize (D1 + D2) * w2 s + P = y at *
      generalize (D1 + D2) * f s + D2 * P = z at *
      have : T * M1 * (x * ((D1 + D2) * w1' s + 0)) + T * M2 * (y * ((D1 + D2) * w2' s + 0)) + 1 * (z * ((D1 + D2) * f' s + 0))
          = T * (x * ((D1 + D2) * (M1 * w1' s))) + T * (y * ((D1 + D2) * (M2 * w2' s))) + z * ((D1 + D2) * f' s) := by grind
      rw [this, s1, s2, s3]
      have q1 := mul_nonneg (Std.le_of_lt hT) (mul_nonneg d1 (sq_nonneg x))
      have q2 := mul_nonneg (Std.le_of_lt hT) (mul_nonneg d2 (sq_nonneg y))
      grind) ht
  simp only [S.rest.1, S.rest.2.1, S.rest.2.2] at ed
  have m1 := mul_nonneg (Std.le_of_lt tm1) (sq_nonneg ((D1 + D2) * w1 t + P))
  have m2 := mul_nonneg (Std.le_of_lt tm2) (sq_nonneg ((D1 + D2) * w2 t + P))
  have m3 := sq_nonneg ((D1 + D2) * f t + D2 * P)
  have V0 : 0 ≤ (D1 + D2) * W - P := by grind
  have x1 := (within_iff_sq V0).2 (le_of_mul_le_mul tm1 (show T * M1 * (((D1 + D2) * w1 t + P) * ((D1 + D2) * w1 t + P)) ≤ _ by grind))
  have x2 := (within_iff_sq V0).2 (le_of_mul_le_mul tm2 (show T * M2 * (((D1 + D2) * w2 t + P) * ((D1 + D2) * w2 t + P)) ≤ _ by grind))
  have er' : T * M2 * (M1 * w1' t * (M1 * w1' t)) + T * M1 * (M2 * w2' t * (M2 * w2' t)) ≤ T * M2 * (P * P) := by
    clear ed c1 c2 a' a b m1 m2 m3 x1 x2
    grind
  have r1 : Within P (M1 * w1' t) := (within_iff_sq hP).2 (le_of_mul_le_mul tm2 (by grind))
  have r2 : Within R (w2' t) := by
    refine (within_iff_sq hR).2 (le_of_mul_le_mul (mul_pos h1 h2) ?_)
    have : T * M1 * (M2 * w2' t * (M2 * w2' t)) = T * M2 * (M1 * M2 * (w2' t * w2' t)) := by grind
    rw [this] at er'
    exact Std.le_trans (le_of_mul_le_mul tm2 (show T * M2 * (M1 * M2 * (w2' t * w2' t)) ≤ T * M2 * (P * P) by grind)) a'
  exact ⟨⟨⟨le_of_mul_le_mul h1 (by have := r1.1; grind), le_of_mul_le_mul h1 (by have := r1.2; grind)⟩,
      ⟨le_of_mul_le_mul hS (by have := x1.1; grind), le_of_mul_le_mul hS (by have := x1.2; grind)⟩⟩,
    r2, ⟨le_of_mul_le_mul hS (by have := x2.1; grind), le_of_mul_le_mul hS (by have := x2.2; grind)⟩⟩

/-- What no placement of inertia can repair: with both limits respected, `P ≤ M1 R` and `P ≤ (D1 + D2) W`. -/
theorem two_area_needs (C : Complete K) {M1 M2 D1 D2 T P R W : K} {w1 w2 f w1' w2' f' : K → K} (h1 : 0 < M1)
    (h2 : 0 < M2) (d1 : 0 ≤ D1) (d2 : 0 ≤ D2) (hS : 0 < D1 + D2) (hT : 0 < T)
    (S : TwoArea M1 M2 D1 D2 T P w1 w2 f w1' w2' f')
    (h : ∀ t, 0 ≤ t → Within R (w1' t) ∧ Within W (w1 t) ∧ Within W (w2 t)) :
    P ≤ M1 * R ∧ P ≤ (D1 + D2) * W := by
  have s0 := S.swing1 0 (Std.le_refl _)
  rw [S.rest.1, S.rest.2.2] at s0
  have := mul_le_mul_left (Std.le_of_lt h1) (h 0 (Std.le_refl _)).1.1
  refine ⟨by grind, Classical.byContradiction fun no => ?_⟩
  have n0 : 0 < P - (D1 + D2) * W := by grind
  refine energy_cannot_drain C (a := T * M1) (b := T * M2) (c := 1) (x := fun s => (D1 + D2) * w1 s + P)
    (y := fun s => (D1 + D2) * w2 s + P) (z := fun s => (D1 + D2) * f s + D2 * P)
    (x' := fun s => (D1 + D2) * w1' s + 0) (y' := fun s => (D1 + D2) * w2' s + 0) (z' := fun s => (D1 + D2) * f' s + 0)
    (Std.le_of_lt (mul_pos hT h1)) (Std.le_of_lt (mul_pos hT h2)) (by grind)
    (fun s hs => ((S.rate s hs).1.smul _).add (Rate.const _ s))
    (fun s hs => ((S.rate s hs).2.1.smul _).add (Rate.const _ s))
    (fun s hs => ((S.rate s hs).2.2.smul _).add (Rate.const _ s))
    (m := 2 * (T * ((D1 + D2) * ((P - (D1 + D2) * W) * (P - (D1 + D2) * W)))))
    (by have := mul_pos hT (mul_pos hS (mul_pos n0 n0)); grind) fun s hs => ?_
  have a := S.swing1 s hs; have b := S.swing2 s hs; have c := S.tie s hs
  have s1 : (D1 + D2) * (M1 * w1' s) = -D1 * ((D1 + D2) * w1 s + P) - ((D1 + D2) * f s + D2 * P) := by rw [a]; grind
  have s2 : (D1 + D2) * (M2 * w2' s) = ((D1 + D2) * f s + D2 * P) - D2 * ((D1 + D2) * w2 s + P) := by rw [b]; grind
  have s3 : (D1 + D2) * f' s = T * (((D1 + D2) * w1 s + P) - ((D1 + D2) * w2 s + P)) := by rw [c]; grind
  have l1 := mul_le_mul_left (Std.le_of_lt hS) (h s hs).2.1.1
  have l2 := mul_le_mul_left (Std.le_of_lt hS) (h s hs).2.2.1
  have x0 : P - (D1 + D2) * W ≤ (D1 + D2) * w1 s + P := by grind
  have y0 : P - (D1 + D2) * W ≤ (D1 + D2) * w2 s + P := by grind
  clear l1 l2 a b c
  generalize (D1 + D2) * w1 s + P = x at *
  generalize (D1 + D2) * w2 s + P = y at *
  generalize (D1 + D2) * f s + D2 * P = z at *
  generalize P - (D1 + D2) * W = n at *
  have : T * M1 * (x * ((D1 + D2) * w1' s + 0)) + T * M2 * (y * ((D1 + D2) * w2' s + 0)) + 1 * (z * ((D1 + D2) * f' s + 0))
      = T * (x * ((D1 + D2) * (M1 * w1' s))) + T * (y * ((D1 + D2) * (M2 * w2' s))) + z * ((D1 + D2) * f' s) := by grind
  rw [this, s1, s2, s3]
  have xx : n * n ≤ x * x := by have := mul_nonneg (show 0 ≤ x - n by grind) (show 0 ≤ x + n by grind); grind
  have yy : n * n ≤ y * y := by have := mul_nonneg (show 0 ≤ y - n by grind) (show 0 ≤ y + n by grind); grind
  have q1 := mul_le_mul_left (Std.le_of_lt hT) (mul_le_mul_left d1 xx)
  have q2 := mul_le_mul_left (Std.le_of_lt hT) (mul_le_mul_left d2 yy)
  grind

/-! ### Placing virtual inertia -/

variable [DecidableLE K]

def pospart (x : K) : K := if 0 ≤ x then x else 0

/-- **Cheapest placement.** Area `i` has inertia `M i` and may lose `P i`. Added inertia `x i ≥ 0` keeps every
initial rate within `R` only if `x i ≥ P i / R - M i`, and adding exactly the shortfalls is the unique minimum.
Inertia in one area does not count for another. -/
theorem least_added_inertia {n : Nat} {M P x : Nat → K} {R : K} (hR : 0 < R)
    (hx : ∀ i, i < n → 0 ≤ x i) (h : ∀ i, i < n → P i ≤ (M i + x i) * R) :
    sum n (fun i => pospart (P i / R - M i)) ≤ sum n x
      ∧ (sum n x = sum n (fun i => pospart (P i / R - M i)) → ∀ i, i < n → x i = pospart (P i / R - M i)) := by
  have each : ∀ i, i < n → pospart (P i / R - M i) ≤ x i := fun i hi => by
    unfold pospart; split
    · have := (div_le_iff hR (a := M i + x i) (b := P i)).2 (by have := h i hi; grind); grind
    · exact hx i hi
  refine ⟨sum_le each, fun e i hi => ?_⟩
  have z := sum_eq_zero (f := fun i => x i - pospart (P i / R - M i)) (n := n)
    (fun i hi => by have := each i hi; grind) (by rw [sum_sub, e]; grind) i hi
  grind

theorem shortfall_suffices {M P R : K} (hR : 0 < R) : P ≤ (M + pospart (P / R - M)) * R := by
  have e := mul_div_self (b := P) hR
  unfold pospart; split
  · grind
  · have := mul_le_mul_left (Std.le_of_lt hR) (show P / R ≤ M by grind); grind

end
section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-! ### Discrete time, exact midpoint steps of length `h` -/

structure Steps (M D h P : K) (w : Nat → K) : Prop where
  rest : w 0 = 0
  law : ∀ n, M * (w (n + 1) - w n) = h * (-P - D * ((w n + w (n + 1)) / 2))

theorem steps_ratio {M D h P : K} {w : Nat → K} (S : Steps M D h P w) (n : Nat) :
    (2 * M + h * D) * (P + D * w (n + 1)) = (2 * M - h * D) * (P + D * w n) := by
  have := S.law n; grind

/-- **A rate meter that averages over a window** `h` reads `P / (M + h D / 2)`, less than `P / M`. Damping
enters only through the window, and the reading tends to `P / M` as the window shrinks. -/
theorem windowed_rocof {M D h P : K} {w : Nat → K} (hM : 0 < M) (hD : 0 < D) (hh : 0 < h) (hP : 0 < P)
    (S : Steps M D h P w) : (w 1 - w 0) / h = -(P / (M + h * D / 2)) ∧ P / (M + h * D / 2) < P / M := by
  have hd := mul_pos hh hD
  have q : 0 < M + h * D / 2 := by grind
  have l := S.law 0
  rw [S.rest] at l ⊢
  have e := mul_div_self (b := P) q
  constructor
  · have h0 : h ≠ 0 := by grind
    have q0 : M + h * D / 2 ≠ 0 := by grind
    grind
  · refine (lt_div_iff hM).2 ?_
    have := mul_pos hd (div_pos hP q)
    grind

/-- Every element is below some natural number. True for the rationals and the reals. -/
def Arch (K : Type) [Field K] [LE K] : Prop := ∀ x : K, ∃ n : Nat, x ≤ nat n

theorem nat_rat (n : Nat) : nat (K := Rat) n = ((n : Int) : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih => show nat n + 1 = _; rw [ih, Int.natCast_succ, Rat.intCast_add]; rfl

theorem rat_arch : Arch Rat := fun x => ⟨(x.floor + 1).toNat, by
  have h := Rat.lt_floor_add_one x
  have k : ((x.floor + 1 : Int) : Rat) ≤ (((x.floor + 1).toNat : Int) : Rat) :=
    Rat.intCast_le_intCast.2 (Int.self_le_toNat _)
  rw [nat_rat]; grind⟩

/-- **Sizing theorem in discrete time**, valid over the rationals: for steps with `h D ≤ 2 M` the two limits,
with the rate read from the swing equation at every step, hold forever if and only if `P ≤ M R` and
`P ≤ D W`. -/
theorem steps_sizing_iff (A : Arch K) {M D h P R W : K} {w : Nat → K} (hM : 0 < M) (hD : 0 < D) (hh : 0 < h)
    (hP : 0 ≤ P) (fine : h * D ≤ 2 * M) (S : Steps M D h P w) :
    (∀ n, Within R ((-P - D * w n) / M) ∧ Within W (w n)) ↔ P ≤ M * R ∧ P ≤ D * W := by
  have hd := mul_pos hh hD
  have q : 0 < 2 * M + h * D := by grind
  have band : ∀ n, 0 ≤ P + D * w n ∧ P + D * w n ≤ P := fun n => by
    induction n with
    | zero => rw [S.rest]; grind
    | succ n ih =>
      have r := steps_ratio S n
      have a := mul_nonneg (show 0 ≤ 2 * M - h * D by grind) ih.1
      have b := mul_nonneg (Std.le_of_lt hd) ih.1
      have c := mul_le_mul_left (Std.le_of_lt q) ih.2
      exact ⟨nonneg_of_mul_nonneg q (by grind), le_of_mul_le_mul q (by grind)⟩
  have rd : ∀ n, M * ((-P - D * w n) / M) = -P - D * w n := fun n => mul_div_self hM
  constructor
  · intro H
    have h0 := mul_le_mul_left (Std.le_of_lt hM) (H 0).1.1
    rw [rd, S.rest] at h0
    refine ⟨by grind, Classical.byContradiction fun no => ?_⟩
    -- the distance to the rest point would shrink by a fixed amount at every step
    have m0 : 0 < P - D * W := by grind
    have far : ∀ n, P - D * W ≤ P + D * w n := fun n => by
      have := mul_le_mul_left (Std.le_of_lt hD) (H n).2.1; grind
    let c := 2 * (h * D) * (P - D * W) / (2 * M + h * D)
    have c0 : 0 < c := div_pos (by have := mul_pos hd m0; grind) q
    have cq : (2 * M + h * D) * c = 2 * (h * D) * (P - D * W) := mul_div_self q
    have drift : ∀ n, P + D * w n ≤ P - nat n * c := fun n => by
      induction n with
      | zero => rw [S.rest]; show _ ≤ P - 0 * c; grind
      | succ n ih =>
        have r := steps_ratio S n
        have f := mul_le_mul_left (Std.le_of_lt hd) (far n)
        have : P + D * w (n + 1) ≤ P + D * w n - c := le_of_mul_le_mul q (by grind)
        show _ ≤ P - (nat n + 1) * c
        grind
    obtain ⟨n, hn⟩ := A ((P + 1) / c)
    have := mul_le_mul_left (Std.le_of_lt c0) hn
    rw [mul_div_self c0] at this
    have := drift n
    have := (band n).1
    grind
  · rintro ⟨a, b⟩ n
    have bn := band n
    exact ⟨⟨le_of_mul_le_mul hM (by rw [rd]; grind), le_of_mul_le_mul hM (by rw [rd]; grind)⟩,
      ⟨le_of_mul_le_mul hD (by grind), le_of_mul_le_mul hD (by grind)⟩⟩

/-- Governor in midpoint steps. -/
structure GovSteps (M D k h P : K) (w g : Nat → K) : Prop where
  rest : w 0 = 0 ∧ g 0 = 0
  swing : ∀ n, M * (w (n + 1) - w n) = h * (-P + (g n + g (n + 1)) / 2 - D * ((w n + w (n + 1)) / 2))
  act : ∀ n, g (n + 1) - g n = -(h * k) * ((w n + w (n + 1)) / 2)

/-- **Exact energy step.** Midpoint steps lose exactly the damping work, and conserve energy when `D = 0`. -/
theorem gov_energy_step {M D k h P : K} {w g : Nat → K} (S : GovSteps M D k h P w g) (n : Nat) :
    k * M * (w (n + 1) * w (n + 1)) + (g (n + 1) - P) * (g (n + 1) - P)
      = k * M * (w n * w n) + (g n - P) * (g n - P)
        - 2 * (h * k * D * ((w n + w (n + 1)) / 2 * ((w n + w (n + 1)) / 2))) := by
  have a := S.swing n
  have b := S.act n
  have e1 : k * M * (w (n + 1) * w (n + 1)) - k * M * (w n * w n)
      = k * (w n + w (n + 1)) * (M * (w (n + 1) - w n)) := by grind
  have e2 : (g (n + 1) - P) * (g (n + 1) - P) - (g n - P) * (g n - P)
      = (g n + g (n + 1) - 2 * P) * (g (n + 1) - g n) := by grind
  rw [a] at e1
  rw [b] at e2
  grind

/-- **The nadir bound holds for every step length**: `k M w^2 ≤ P^2` along the whole run. -/
theorem gov_steps_nadir {M D k h P : K} {w g : Nat → K} (hD : 0 ≤ D) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (S : GovSteps M D k h P w g) (n : Nat) : k * M * (w n * w n) ≤ P * P := by
  have : k * M * (w n * w n) + (g n - P) * (g n - P) ≤ P * P := by
    induction n with
    | zero => rw [S.rest.1, S.rest.2]; grind
    | succ n ih =>
      rw [gov_energy_step S n]
      have := mul_nonneg (mul_nonneg (mul_nonneg hh hk) hD) (sq_nonneg ((w n + w (n + 1)) / 2))
      grind
  have := sq_nonneg (g n - P)
  grind

/-- One midpoint step, solved. -/
def govNext (M D k h P : K) (s : K × K) : K × K :=
  let a := (4 * M * s.1 + 2 * h * (s.2 - P)) / (4 * M + 2 * h * D + h * h * k)
  (2 * a - s.1, s.2 - h * k * a)
def govRun (M D k h P : K) : Nat → K × K
  | 0 => (0, 0)
  | n + 1 => govNext M D k h P (govRun M D k h P n)

/-- The computed run is the only one. -/
theorem govRun_unique {M D k h P : K} {w g : Nat → K} (nz : 4 * M + 2 * h * D + h * h * k ≠ 0)
    (S : GovSteps M D k h P w g) : ∀ n, govRun M D k h P n = (w n, g n)
  | 0 => by rw [S.rest.1, S.rest.2]; rfl
  | n + 1 => by
    show govNext M D k h P (govRun M D k h P n) = _
    rw [govRun_unique nz S n]
    have a := S.swing n
    have b := S.act n
    have m : (4 * M * w n + 2 * h * (g n - P)) / (4 * M + 2 * h * D + h * h * k) = (w n + w (n + 1)) / 2 := by
      have : g (n + 1) = g n - h * k * ((w n + w (n + 1)) / 2) := by grind
      rw [this] at a
      have : 4 * M * w n + 2 * h * (g n - P) = (4 * M + 2 * h * D + h * h * k) * ((w n + w (n + 1)) / 2) := by grind
      rw [this]; grind
    simp only [govNext, m, Prod.mk.injEq]
    constructor <;> grind
end
end GridResilience
