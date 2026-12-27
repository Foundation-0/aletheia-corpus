
/-! ## 3. Metriplectic certificates

`e` and `s` are the energy and entropy gradients at one state, `J` is skew, `M` is symmetric positive
semidefinite, `J s = 0` and `M e = 0`. The velocity is `F = J e + M s`. -/

section Metriplectic
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] {n : Nat}

def Sym (n : Nat) (M : Nat → Nat → K) : Prop := ∀ i j, i < n → j < n → M i j = M j i
def Skew (n : Nat) (J : Nat → Nat → K) : Prop := ∀ i j, i < n → j < n → J i j = -J j i
def PSD (n : Nat) (M : Nat → Nat → K) : Prop := ∀ x, 0 ≤ dot n x (app n M x)

theorem sym_adjoint {M : Nat → Nat → K} (h : Sym n M) (x y : Nat → K) :
    dot n x (app n M y) = dot n y (app n M x) := by
  rw [adjoint, dot_comm]
  exact dot_congr (fun _ _ => rfl) fun i hi => sum_congr fun j hj => by simp only [h j i hj hi]

theorem skew_adjoint {J : Nat → Nat → K} (h : Skew n J) (x y : Nat → K) :
    dot n x (app n J y) = -dot n y (app n J x) := by
  rw [adjoint, dot_comm, show -dot n y (app n J x) = -1 * dot n (app n J x) y by
    rw [dot_comm n y]; grind, ← dot_smul, dot_comm]
  refine dot_congr (fun i hi => ?_) fun _ _ => rfl
  show sum n _ = -1 * sum n _
  rw [← sum_mul]; exact sum_congr fun j hj => by simp only [h j i hj hi]; grind

theorem skew_self {J : Nat → Nat → K} (h : Skew n J) (x : Nat → K) : dot n x (app n J x) = 0 := by
  have := skew_adjoint h x x; grind

/-- A positive semidefinite form vanishes only on its kernel. -/
theorem psd_kernel {M : Nat → Nat → K} (hs : Sym n M) (hp : PSD n M) {x : Nat → K}
    (h : dot n x (app n M x) = 0) : Null n (app n M x) := by
  let y := app n M x
  let P := dot n y (app n M y)
  refine null_of_dot_self (x := y) (Classical.byContradiction fun ne => ?_)
  -- probe the form at `(P + 1) / |y|² x - y`
  have k := hp fun i => (P + 1) / dot n y y * x i + -1 * y i
  have c : dot n x (app n M y) = dot n y y := sym_adjoint hs x y
  have e : dot n (fun i => (P + 1) / dot n y y * x i + -1 * y i)
      (app n M fun i => (P + 1) / dot n y y * x i + -1 * y i) = -2 * (P + 1) + P := by
    have q : ∀ z : Nat → K, dot n z (app n M fun i => (P + 1) / dot n y y * x i + -1 * y i) =
        (P + 1) / dot n y y * dot n z y + -1 * dot n z (app n M y) := fun z => by
      rw [← dot_comb_right]; exact dot_congr (fun _ _ => rfl) fun i _ => app_comb n M _ _ x y i
    rw [dot_comb, q, q, c, h]
    show (P + 1) / dot n y y * ((P + 1) / dot n y y * 0 + -1 * dot n y y) +
      -1 * ((P + 1) / dot n y y * dot n y y + -1 * P) = _
    grind
  have hP : 0 ≤ P := hp y
  rw [e] at k; grind

def flow (n : Nat) (J M : Nat → Nat → K) (e s : Nat → K) : Nat → K := fun i => app n J e i + app n M s i

theorem dot_flow (J M : Nat → Nat → K) (e s z : Nat → K) :
    dot n (flow n J M e s) z = dot n (app n J e) z + dot n (app n M s) z := by
  have h := dot_comb n 1 1 (app n J e) (app n M s) z
  have g : dot n (flow n J M e s) z = dot n (fun i => 1 * app n J e i + 1 * app n M s i) z :=
    dot_congr (fun i _ => by show app n J e i + app n M s i = _; grind) fun _ _ => rfl
  rw [g, h]; grind

/-- The two operators, their gradients and their four structural laws. -/
structure MetriState (K : Type) where
  (J M : Nat → Nat → K)
  (e s : Nat → K)

def MetriState.Lawful (n : Nat) (x : MetriState K) : Prop :=
  Skew n x.J ∧ Sym n x.M ∧ PSD n x.M ∧ Null n (app n x.J x.s) ∧ Null n (app n x.M x.e)

def MetriState.vel (n : Nat) (x : MetriState K) : Nat → K := flow n x.J x.M x.e x.s

theorem energy_kept {x : MetriState K} (h : x.Lawful n) : dot n (x.vel n) x.e = 0 := by
  show dot n (flow n _ _ _ _) _ = 0
  rw [dot_flow, dot_comm, skew_self h.1, dot_comm n (app n x.M x.s), sym_adjoint h.2.1, dot_comm,
    dot_null h.2.2.2.2]
  grind

theorem production {x : MetriState K} (h : x.Lawful n) :
    dot n (x.vel n) x.s = dot n x.s (app n x.M x.s) := by
  have a : dot n (app n x.J x.e) x.s = 0 := by
    have b := skew_adjoint h.1 x.s x.e
    rw [dot_comm n x.e, dot_null h.2.2.2.1] at b
    rw [dot_comm, b]; grind
  show dot n (flow n _ _ _ _) _ = _
  rw [dot_flow, a, dot_comm]; grind

/-- Entropy production as a certificate. The skew part never appears in it. -/
def entropyCert (n : Nat) : UniversalCert K (MetriState K) where
  dom x := x.Lawful n
  margin x := dot n (x.vel n) x.s
  reserve := 0
  terms := 1
  scale _ := 1
  price _ _ := 1
  slack _ x := dot n x.s (app n x.M x.s)
  scale_pos _ _ := by grind
  price_nonneg _ _ _ _ := by grind
  slack_nonneg x h _ _ := h.2.2.1 x.s
  identity x h := by rw [sum_one, production h]; grind

/-- `F` is reached by some lawful pair at gradients `e, s`. -/
def Representable (n : Nat) (F e s : Nat → K) : Prop :=
  ∃ x : MetriState K, x.Lawful n ∧ x.e = e ∧ x.s = s ∧ ∀ i, i < n → F i = x.vel n i
/-- `e` is a multiple of `s`. -/
def Along (n : Nat) (e s : Nat → K) : Prop := ∃ c, ∀ i, i < n → e i = c * s i

theorem app_zero (x : Nat → K) (i : Nat) : app n (fun _ _ => (0 : K)) x i = 0 :=
  (sum_congr (g := fun _ => 0) fun j _ => Semiring.zero_mul (x j)).trans (sum_zero n)

theorem dot_zero_right (x : Nat → K) : dot n x (app n (fun _ _ => (0 : K)) x) = 0 := by
  rw [dot_comm, dot_null fun i _ => app_zero x i]

theorem app_rank_one (c : K) (F x : Nat → K) (i : Nat) :
    app n (fun i j => c * (F i * F j)) x i = c * F i * dot n F x := by
  show sum n _ = _ * sum n _
  rw [← sum_mul]; exact sum_congr fun _ _ => by grind

theorem app_wedge (c : K) (F w x : Nat → K) (i : Nat) :
    app n (fun i j => c * (F i * w j - w i * F j)) x i = c * (F i * dot n w x - w i * dot n F x) := by
  have h : app n (fun i j => c * (F i * w j - w i * F j)) x i =
      c * F i * dot n w x + -(c * w i) * dot n F x := by
    show sum n _ = _ * sum n _ + _ * sum n _
    rw [← sum_mul, ← sum_mul, ← sum_add]; exact sum_congr fun _ _ => by grind
  rw [h]; grind

/-- Exact reach: a velocity is representable iff it conserves energy and either produces entropy, or
rests, or is reversible while the energy gradient is not along the entropy gradient. -/
theorem representable_iff {F e s : Nat → K} :
    Representable n F e s ↔
      dot n F e = 0 ∧ (0 < dot n F s ∨ Null n F ∨ (dot n F s = 0 ∧ ¬Along n e s)) := by
  constructor
  · rintro ⟨x, hx, rfl, rfl, h⟩
    have a : dot n F x.e = 0 := by rw [dot_congr h fun _ _ => rfl]; exact energy_kept hx
    have b : dot n F x.s = dot n x.s (app n x.M x.s) := by
      rw [dot_congr h fun _ _ => rfl]; exact production hx
    refine ⟨a, ?_⟩
    have p := hx.2.2.1 x.s
    by_cases k : dot n x.s (app n x.M x.s) = 0
    · right
      have hk := psd_kernel hx.2.1 hx.2.2.1 k
      have hF : ∀ i, i < n → F i = app n x.J x.e i := fun i hi => by
        rw [h i hi]; show app n x.J x.e i + app n x.M x.s i = _; rw [hk i hi]; grind
      by_cases q : dot n F F = 0
      · exact .inl (null_of_dot_self q)
      · refine .inr ⟨b.trans k, fun ⟨c, hc⟩ => q (dot_null (fun i hi => ?_) F)⟩
        rw [hF i hi, app_congr x.J hc i, app_smul, hx.2.2.2.1 i hi]; grind
    · left; rw [b]; grind
  · rintro ⟨a, h | h | ⟨hs0, hns⟩⟩
    · have hc : (1 / dot n F s) * dot n F s = 1 := by grind
      have cp : 0 < 1 / dot n F s := by
        refine pos_of_mul_pos h ?_
        grind
      refine ⟨⟨fun _ _ => 0, fun i j => 1 / dot n F s * (F i * F j), e, s⟩,
        ⟨fun _ _ _ _ => by grind, fun i j _ _ => by simp only; grind, fun x => ?_, fun i _ => app_zero s i,
          fun i _ => ?_⟩, rfl, rfl, fun i _ => ?_⟩
      · have q : dot n x (app n (fun i j => 1 / dot n F s * (F i * F j)) x) =
            1 / dot n F s * (dot n F x * dot n F x) := by
          have r : dot n x (app n (fun i j => 1 / dot n F s * (F i * F j)) x) =
              dot n (fun i => (1 / dot n F s * dot n F x) * F i) x := by
            rw [dot_comm]; exact dot_congr (fun i _ => by rw [app_rank_one]; grind) fun _ _ => rfl
          rw [r, dot_smul]; grind
        simp only; rw [q]; exact mul_nonneg (by grind) (sq_nonneg _)
      · simp only; rw [app_rank_one, a]; grind
      · show F i = app n _ e i + app n _ s i
        simp only; rw [app_zero, app_rank_one]; grind
    · exact ⟨⟨fun _ _ => 0, fun _ _ => 0, e, s⟩, ⟨fun _ _ _ _ => by grind, fun _ _ _ _ => rfl,
        fun x => by simp only; rw [dot_zero_right]; exact Std.le_refl _, fun i _ => app_zero s i,
        fun i _ => app_zero e i⟩, rfl, rfl, fun i hi => by
          show F i = app n _ e i + app n _ s i
          simp only; rw [h i hi, app_zero, app_zero]; grind⟩
    · -- remove the part of `e` along `s`
      let k := dot n e s / dot n s s
      let w : Nat → K := fun i => 1 * e i + -k * s i
      have hks : dot n e s = k * dot n s s := by
        by_cases q : dot n s s = 0
        · rw [q, dot_comm, dot_null (null_of_dot_self q)]; grind
        · show _ = dot n e s / dot n s s * dot n s s; grind
      have hws : dot n w s = 0 := by
        show dot n (fun i => 1 * e i + -k * s i) s = 0
        rw [dot_comb, hks]; grind
      have hwe : dot n w e = dot n w w := by
        have : dot n w w = 1 * dot n w e + -k * dot n w s := dot_comb_right n 1 (-k) e s w
        rw [this, hws]; grind
      have hw : dot n w w ≠ 0 := fun q => hns ⟨k, fun i hi => by
        have : 1 * e i + -k * s i = 0 := null_of_dot_self q i hi
        grind⟩
      refine ⟨⟨fun i j => 1 / dot n w w * (F i * w j - w i * F j), fun _ _ => 0, e, s⟩,
        ⟨fun i j _ _ => by simp only; grind, fun _ _ _ _ => rfl,
          fun x => by simp only; rw [dot_zero_right]; exact Std.le_refl _, fun i _ => ?_,
          fun i _ => app_zero e i⟩, rfl, rfl, fun i _ => ?_⟩
      · simp only; rw [app_wedge, hws, hs0]; grind
      · show F i = app n _ e i + app n _ s i
        simp only; rw [app_zero, app_wedge, hwe, a]; grind

/-- What a scalar certificate sees at one state: energy kept and entropy not decreasing. -/
def ScalarSafe (n : Nat) (F e s : Nat → K) : Prop := dot n F e = 0 ∧ 0 ≤ dot n F s

/-- Every metriplectic velocity is scalar safe. -/
theorem representable_scalarSafe {F e s : Nat → K} (h : Representable n F e s) : ScalarSafe n F e s := by
  obtain ⟨a, b⟩ := representable_iff.1 h
  refine ⟨a, ?_⟩
  rcases b with b | b | b
  · grind
  · rw [dot_null b]; exact Std.le_refl _
  · rw [b.1]; exact Std.le_refl _

/-- The exact separation. Scalar safe but unreachable means moving, producing nothing, with the energy
gradient along the entropy gradient. -/
theorem scalar_gap_iff {F e s : Nat → K} :
    (ScalarSafe n F e s ∧ ¬Representable n F e s) ↔
      dot n F e = 0 ∧ dot n F s = 0 ∧ ¬Null n F ∧ Along n e s := by
  rw [representable_iff]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    have z : dot n F s = 0 := Classical.byContradiction fun q => h ⟨a, .inl (by grind)⟩
    exact ⟨a, z, fun q => h ⟨a, .inr (.inl q)⟩, Classical.byContradiction fun q => h ⟨a, .inr (.inr ⟨z, q⟩)⟩⟩
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨a, by rw [b]; exact Std.le_refl _⟩, ?_⟩
    rintro ⟨_, h | h | h⟩
    · rw [b] at h; grind
    · exact c h
    · exact h.2 d

/-- The gap is inhabited, so the metriplectic certificate is strictly stronger than the scalar one. -/
theorem scalar_gap_inhabited :
    ∃ F e s : Nat → K, ScalarSafe 2 F e s ∧ ¬Representable 2 F e s := by
  refine ⟨fun i => if i = 1 then 1 else 0, fun i => if i = 0 then 1 else 0,
    fun i => if i = 0 then 1 else 0, scalar_gap_iff.2 ⟨?_, ?_, fun h => ?_, 1, fun i _ => by grind⟩⟩
  · show (((0 : K) + _) + _) = 0; simp; grind
  · show (((0 : K) + _) + _) = 0; simp; grind
  · have := h 1 (by omega); simp at this; grind

/-- A certificate whose states also carry a lawful realisation of their velocity. -/
structure MetriplecticCert (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
    [OrderedRing K] (X : Type) (n : Nat) extends UniversalCert K X where
  (vel e s : X → Nat → K)
  margin_eq : ∀ x, dom x → margin x = dot n (vel x) (s x)
  realised : ∀ x, dom x → Representable n (vel x) (e x) (s x)

/-- The structure `F = J e + M s` itself, for every lawful pair. -/
def genericCert (n : Nat) : MetriplecticCert K (MetriState K) n where
  toUniversalCert := entropyCert n
  vel := MetriState.vel n
  e := MetriState.e
  s := MetriState.s
  margin_eq _ _ := rfl
  realised x h := ⟨x, h, rfl, rfl, fun _ _ => rfl⟩

/-- Extra skew coupling that respects the entropy leaves every margin unchanged, whatever its size. -/
theorem reversible_coupling_free {x : MetriState K} (h : x.Lawful n) {J' : Nat → Nat → K}
    (hJ : Skew n J') (hs : Null n (app n J' x.s)) :
    let y : MetriState K := ⟨fun i j => x.J i j + J' i j, x.M, x.e, x.s⟩
    y.Lawful n ∧ dot n (y.vel n) y.s = dot n (x.vel n) x.s := by
  intro y
  have ly : y.Lawful n := by
    refine ⟨fun i j hi hj => ?_, h.2.1, h.2.2.1, fun i hi => ?_, h.2.2.2.2⟩
    · show x.J i j + J' i j = -(x.J j i + J' j i)
      rw [h.1 i j hi hj, hJ i j hi hj]; grind
    · have q : app n (fun i j => x.J i j + J' i j) x.s i = app n x.J x.s i + app n J' x.s i := by
        show sum n _ = sum n _ + sum n _
        rw [← sum_add]; exact sum_congr fun _ _ => by grind
      show app n (fun i j => x.J i j + J' i j) x.s i = 0
      rw [q, h.2.2.2.1 i hi, hs i hi]; grind
  exact ⟨ly, by rw [production ly, production h]⟩

/-! ### Damped oscillator with its heat bath, an explicit witness -/

def vec3 (a b c : K) : Nat → K
  | 0 => a | 1 => b | 2 => c | _ => 0
def oscJ : Nat → Nat → K
  | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
def oscM (γ p : K) : Nat → Nat → K
  | 1, 1 => γ | 1, 2 => -(γ * p) | 2, 1 => -(γ * p) | 2, 2 => γ * p * p | _, _ => 0
def oscState (γ q p : K) : MetriState K := ⟨oscJ, oscM γ p, vec3 q p 1, vec3 0 0 1⟩

theorem forall_lt_three₂ {P : Nat → Nat → Prop} (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) :
    ∀ i j, i < 3 → j < 3 → P i j := fun i j hi hj =>
  forall_lt_three (P := fun i => ∀ j, j < 3 → P i j) (forall_lt_three h00 h01 h02)
    (forall_lt_three h10 h11 h12) (forall_lt_three h20 h21 h22) i hi j hj

theorem oscillator_lawful {γ : K} (hγ : 0 ≤ γ) (q p : K) :
    (oscState γ q p).Lawful 3 ∧
      (∀ i, i < 3 → (oscState γ q p).vel 3 i = vec3 p (-q - γ * p) (γ * p * p) i) ∧
      dot 3 ((oscState γ q p).vel 3) (oscState γ q p).s = γ * (p * p) := by
  have law : (oscState γ q p).Lawful 3 := by
    refine ⟨?_, ?_, fun x => ?_, ?_, ?_⟩
    · apply forall_lt_three₂ <;> simp only [oscState, oscJ] <;> grind
    · apply forall_lt_three₂ <;> simp only [oscState, oscM]
    · have e : dot 3 x (app 3 (oscState γ q p).M x) = γ * ((x 1 - p * x 2) * (x 1 - p * x 2)) := by
        simp only [dot, app, sum_three, oscState, oscM]; grind
      rw [e]; exact mul_nonneg hγ (sq_nonneg _)
    · apply forall_lt_three <;> simp only [app, sum_three, oscState, oscJ, vec3] <;> grind
    · apply forall_lt_three <;> simp only [app, sum_three, oscState, oscM, vec3] <;> grind
  refine ⟨law, ?_, ?_⟩
  · apply forall_lt_three <;>
      simp only [MetriState.vel, flow, app, sum_three, oscState, oscJ, oscM, vec3] <;> grind
  · rw [production law]; simp only [dot, app, sum_three, oscState, oscM, vec3]; grind

theorem entropyCert_sharp : (entropyCert (K := K) 3).Sharp :=
  ⟨oscState 1 1 0, (oscillator_lawful (by grind) 1 0).1, by
    show dot 3 _ _ = 0; rw [(oscillator_lawful (by grind) 1 0).2.2]; grind⟩
end Metriplectic
