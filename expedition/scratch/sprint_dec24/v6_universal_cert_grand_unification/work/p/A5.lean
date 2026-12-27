
/-! ## 5. Metatheorem B: the positive circuit

A single multiplier `l` assigns the value `q l i` to state `i`. A positive circuit is a nonzero
nonnegative weighting of the states under which every admissible multiplier averages to zero. -/

section Obstruction
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- `w` is a positive circuit for the multiplier family `q` on `m` states. -/
def Circuit {Λ : Type} (q : Λ → Nat → K) (m : Nat) (w : Nat → K) : Prop :=
  (∀ i, i < m → 0 ≤ w i) ∧ (∃ i, i < m ∧ 0 < w i) ∧ ∀ l, sum m (fun i => w i * q l i) = 0

/-- Lifting, equality form: a multiplier with one sign on the circuit vanishes on its support. -/
theorem circuit_vanishes {Λ : Type} {q : Λ → Nat → K} {m : Nat} {w : Nat → K} (h : Circuit q m w)
    {l : Λ} (hl : ∀ i, i < m → 0 ≤ q l i) : ∀ i, i < m → 0 < w i → q l i = 0 := fun i hi hw => by
  have z : w i * q l i = 0 := sum_eq_zero (fun i hi => mul_nonneg (h.1 i hi) (hl i hi)) (h.2.2 l) i hi
  rcases mul_eq_zero z with k | k <;> grind

/-- Lifting, strict form: no multiplier is positive on every state of a circuit. -/
theorem circuit_blocks {Λ : Type} {q : Λ → Nat → K} {m : Nat} {w : Nat → K} (h : Circuit q m w) :
    ¬∃ l, ∀ i, i < m → 0 < q l i := fun ⟨l, hl⟩ => by
  obtain ⟨i, hi, hw⟩ := h.2.1
  have a : q l i = 0 := circuit_vanishes h (l := l) (fun i hi => by have := hl i hi; grind) i hi hw
  have := hl i hi; grind

theorem half_root {a b ε : K} (ha : 0 < a) (hb : b < 0) (q : a + ε * b ≤ 0) :
    0 < a / (-2 * b) ∧ a / (-2 * b) ≤ ε ∧ 0 < a + a / (-2 * b) * b := by
  have c : 0 < -2 * b := by grind
  have e : -2 * b * (a / (-2 * b)) = a := by grind
  generalize a / (-2 * b) = x at e ⊢
  exact ⟨pos_of_mul_pos c (by rw [e]; exact ha), by
    have := nonneg_of_mul_nonneg (b := ε - x) c (by grind); grind, by grind⟩

/-- A finite family of strict inequalities survives a small enough perturbation. -/
theorem small_step (a b : Nat → K) : ∀ m : Nat, (∀ i, i < m → 0 < a i) →
    ∃ ε : K, 0 < ε ∧ ∀ i, i < m → 0 < a i + ε * b i
  | 0, _ => ⟨1, by grind, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, h => by
    obtain ⟨ε, he, k⟩ := small_step a b m fun i hi => h i (Nat.lt_succ_of_lt hi)
    have am := h m (Nat.lt_succ_self m)
    -- any smaller positive step also works for the earlier indices
    have shrink : ∀ δ, 0 < δ → δ ≤ ε → ∀ i, i < m → 0 < a i + δ * b i := fun δ hδ hle i hi => by
      have ai := h i (Nat.lt_succ_of_lt hi)
      have ki := k i hi
      rcases Std.le_total (a := 0) (b := b i) with q | q
      · have := mul_nonneg (show 0 ≤ δ by grind) q; grind
      · have := mul_nonneg (show 0 ≤ ε - δ by grind) (show 0 ≤ -b i by grind); grind
    by_cases q : 0 < a m + ε * b m
    · exact ⟨ε, he, fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
        · exact k i r
        · rw [r]; exact q⟩
    · have hb : b m < 0 := by
        refine Classical.byContradiction fun r => q ?_
        have := mul_nonneg (show 0 ≤ ε by grind) (show 0 ≤ b m by grind); grind
      obtain ⟨pos, le, last⟩ := half_root (ε := ε) am hb (by grind)
      refine ⟨_, pos, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
      · exact shrink _ pos le i r
      · rw [r]; exact last

theorem dot_add_smul (n : Nat) (x y z : Nat → K) (c : K) :
    dot n x (fun k => y k + c * z k) = dot n x y + c * dot n x z := by
  have h := dot_comb_right n 1 c y z x
  rw [show dot n x (fun k => y k + c * z k) = dot n x (fun i => 1 * y i + c * z i) from
    dot_congr (fun _ _ => rfl) fun i _ => by grind, h]; grind

/-- One of the two alternatives always holds, by elimination of the last vector. -/
theorem alternative (n : Nat) : ∀ (m : Nat) (v : Nat → Nat → K),
    (∃ l : Nat → K, ∀ i, i < m → 0 < dot n l (v i)) ∨
      ∃ w, Circuit (fun l i => dot n l (v i)) m w
  | 0, _ => .inl ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, v => by
    rcases alternative n m v with ⟨l, hl⟩ | ⟨w, h1, ⟨i, hi, hw⟩, h3⟩
    rotate_left
    · refine .inr ⟨fun i => if i < m then w i else 0, fun j hj => ?_,
        ⟨i, Nat.lt_succ_of_lt hi, by simp only [hi, ite_true]; exact hw⟩, fun l => ?_⟩
      · by_cases k : j < m
        · simp only [k, ite_true]; exact h1 j k
        · simp only [k, ite_false]; exact Std.le_refl _
      · have a := h3 l
        have b : sum m (fun i => (if i < m then w i else 0) * dot n l (v i)) = 0 := by
          rw [← a]; exact sum_congr fun j hj => by simp only [hj, ite_true]
        show sum m _ + _ = 0
        rw [b]; simp only [Nat.lt_irrefl, ite_false]; grind
    · by_cases zero : dot n (v m) (v m) = 0
      · -- the last vector is zero, a circuit by itself
        refine .inr ⟨fun i => if i = m then 1 else 0, fun j _ => by simp only; split <;> grind,
          ⟨m, Nat.lt_succ_self m, by simp only [ite_true]; grind⟩, fun l => ?_⟩
        have a : dot n l (v m) = 0 := by rw [dot_comm, dot_null (null_of_dot_self zero)]
        have b : sum m (fun i => (if i = m then (1 : K) else 0) * dot n l (v i)) = 0 := by
          refine (sum_congr (g := fun _ => 0) fun j hj => ?_).trans (sum_zero m)
          have : j ≠ m := by omega
          simp only [this, ite_false]; exact Semiring.zero_mul _
        show sum m _ + _ = 0
        rw [b]; simp only [ite_true, a]; grind
      have npos : 0 < dot n (v m) (v m) := by have := dot_self_nonneg n (v m); grind
      by_cases hm : 0 < dot n l (v m)
      · exact .inl ⟨l, fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
          · exact hl i r
          · rw [r]; exact hm⟩
      by_cases hz : dot n l (v m) = 0
      · -- tilt `l` a little towards the last vector
        obtain ⟨ε, he, k⟩ := small_step (fun i => dot n l (v i)) (fun i => dot n (v m) (v i)) m hl
        refine .inl ⟨fun j => l j + ε * v m j, fun i hi => ?_⟩
        rw [dot_comm, dot_add_smul, dot_comm n (v i), dot_comm n (v i)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
        · exact k i r
        · rw [r, hz]; have := mul_pos he npos; grind
      -- `l` is negative on the last vector: slide the others along it into the kernel of `l`
      have hneg : dot n l (v m) < 0 := by grind
      let c : Nat → K := fun i => dot n l (v i) / -dot n l (v m)
      have hc : ∀ i, i < m → 0 < c i := fun i hi =>
        pos_of_mul_pos (show 0 < -dot n l (v m) by grind) (by
          show 0 < -dot n l (v m) * (dot n l (v i) / -dot n l (v m)); have := hl i hi; grind)
      have slide : ∀ (g : Nat → K) (i : Nat),
          dot n g (fun k => v i k + c i * v m k) = dot n g (v i) + c i * dot n g (v m) :=
        fun g i => dot_add_smul n g (v i) (v m) (c i)
      rcases alternative n m fun i k => v i k + c i * v m k with ⟨g, hg⟩ | ⟨w, h1, ⟨i, hi, hw⟩, h3⟩
      · -- correct `g` to vanish on the last vector, then tilt against `l`
        let t := dot n g (v m) / dot n l (v m)
        have val : ∀ i, i < m → 0 < dot n g (v i) + -t * dot n l (v i) := fun i hi => by
          have a := hg i hi
          simp only [slide] at a
          have b : c i * dot n g (v m) = -t * dot n l (v i) := by
            show dot n l (v i) / -dot n l (v m) * _ = -(dot n g (v m) / dot n l (v m)) * _; grind
          rw [b] at a; exact a
        obtain ⟨ε, he, k⟩ := small_step (fun i => dot n g (v i) + -t * dot n l (v i))
          (fun i => -dot n l (v i)) m val
        refine .inl ⟨fun j => g j + (-t - ε) * l j, fun i hi => ?_⟩
        rw [dot_comm, dot_add_smul, dot_comm n (v i), dot_comm n (v i)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with r | r
        · have := k i r; grind
        · rw [r]
          have a : t * dot n l (v m) = dot n g (v m) := by
            show dot n g (v m) / dot n l (v m) * _ = _; grind
          have b := mul_pos he (show 0 < -dot n l (v m) by grind)
          grind
      · -- a circuit of the slid vectors closes with the last one
        refine .inr ⟨fun i => if i < m then w i else sum m fun i => w i * c i, fun j hj => ?_,
          ⟨i, Nat.lt_succ_of_lt hi, by simp only [hi, ite_true]; exact hw⟩, fun g => ?_⟩
        · by_cases k : j < m
          · simp only [k, ite_true]; exact h1 j k
          · simp only [k, ite_false]
            exact sum_nonneg fun i hi => mul_nonneg (h1 i hi) (by have := hc i hi; grind)
        · have a := h3 g
          have b : sum m (fun i => w i * dot n g (fun k => v i k + c i * v m k)) =
              sum m (fun i => w i * dot n g (v i)) + dot n g (v m) * sum m fun i => w i * c i := by
            rw [← sum_mul, ← sum_add]; exact sum_congr fun i _ => by rw [slide]; grind
          have d : sum m (fun i => (if i < m then w i else sum m fun i => w i * c i) * dot n g (v i)) =
              sum m (fun i => w i * dot n g (v i)) :=
            sum_congr fun j hj => by simp only [hj, ite_true]
          show sum m _ + _ = 0
          rw [d]; simp only [Nat.lt_irrefl, ite_false]
          simp only at a; rw [b] at a; grind

/-- **Exact obstruction.** On finitely many states with `n` features, one strict linear multiplier
exists iff there is no positive circuit. -/
theorem obstruction_iff (n m : Nat) (v : Nat → Nat → K) :
    (∃ l : Nat → K, ∀ i, i < m → 0 < dot n l (v i)) ↔
      ¬∃ w, Circuit (fun l i => dot n l (v i)) m w :=
  ⟨fun h ⟨_, c⟩ => circuit_blocks c h, fun h => (alternative n m v).resolve_right h⟩

/-- Coordinates of a state among `n` named states. -/
def unit (a k : Nat) : K := if k = a then 1 else 0

theorem dot_unit {n a : Nat} (h : a < n) (V : Nat → K) : dot n V (unit a) = V a := by
  have : ∀ m, (a < m → dot m V (unit a) = V a) ∧ (m ≤ a → dot m V (unit a) = 0) := by
    intro m
    induction m with
    | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
    | succ m ih =>
      constructor
      · intro q
        show dot m V (unit a) + V m * (if m = a then 1 else 0) = V a
        by_cases e : m = a
        · rw [ih.2 (by omega)]; simp only [e, ite_true]; grind
        · rw [ih.1 (by omega)]; simp only [e, ite_false]; grind
      · intro q
        show dot m V (unit a) + V m * (if m = a then 1 else 0) = 0
        have e : m ≠ a := by omega
        rw [ih.2 (by omega)]; simp only [e, ite_false]; grind
  exact (this n).1 h

/-- The same statement for arbitrary functions on `n` states: a strictly increasing state function for
the moves `src i → dst i` exists iff no nonzero nonnegative circulation uses them. -/
theorem state_barrier_iff (n m : Nat) (src dst : Nat → Nat) (hs : ∀ i, i < m → src i < n)
    (hd : ∀ i, i < m → dst i < n) :
    (∃ V : Nat → K, ∀ i, i < m → V (src i) < V (dst i)) ↔
      ¬∃ w : Nat → K, Circuit (fun (V : Nat → K) i => V (dst i) - V (src i)) m w := by
  have val : ∀ (V : Nat → K) i, i < m →
      dot n V (fun k => unit (dst i) k + -1 * unit (src i) k) = V (dst i) - V (src i) := fun V i hi => by
    rw [dot_add_smul, dot_unit (hd i hi), dot_unit (hs i hi)]; grind
  have h := obstruction_iff (K := K) n m fun i k => unit (dst i) k + -1 * unit (src i) k
  constructor
  · rintro ⟨V, hV⟩ ⟨w, c⟩
    exact circuit_blocks c ⟨V, fun i hi => by have := hV i hi; grind⟩
  · intro k
    obtain ⟨V, hV⟩ := h.2 fun ⟨w, c1, c2, c3⟩ => k ⟨w, c1, c2, fun V => by
      rw [← c3 V]; exact sum_congr fun i hi => by simp only [val V i hi]⟩
    exact ⟨V, fun i hi => by have := hV i hi; rw [val V i hi] at this; grind⟩

/-! ### The three regimes as circuits -/

/-- Any two opposite signs form a circuit, weighted by each other's size. -/
theorem sign_change_circuit {a b : K} (ha : 0 < a) (hb : b < 0) :
    Circuit (fun (l : K) i => l * pick3 a b 0 i) 2 (pick3 (-b) a 0) := by
  refine ⟨forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind),
    ⟨1, by omega, by simp only [pick3]; exact ha⟩, fun l => ?_⟩
  rw [sum_two]; simp only [pick3]; grind

/-- Battery: the advantage of pulsing changes sign between the two electrolytes, so no fixed sign
rule covers both. -/
theorem battery_circuit : Circuit (fun (l : K) i =>
    l * pick3 (3 - pulseRule argyroditePulse) (3 - pulseRule garnetPulse) 0 i) 2
    (pick3 (-(3 - pulseRule garnetPulse)) (3 - pulseRule argyroditePulse) 0) := by
  have h := pulse_sides (K := K)
  exact sign_change_circuit (by grind) (by grind)

/-- Divertor, field line: the front requirement rises to the X-point and falls beyond it. -/
theorem divertor_fold_circuit : Circuit (fun (l : K) i =>
    l * pick3 (legRequirement7 1 - legRequirement7 0) (upperRequirement7 (1 / 2) - upperRequirement7 0) 0 i) 2
    (pick3 (-(upperRequirement7 (1 / 2) - upperRequirement7 0)) (legRequirement7 1 - legRequirement7 0) 0) := by
  have h := requirement_turns (K := K)
  exact sign_change_circuit (by grind) (by grind)

/-- Divertor, composition: a blend, and each parent with its sign reversed, close a circuit. Features
are the capacities at the two ends of the window, a multiplier `(1, -ρ)` tests the ratio `ρ`. -/
def blendFeatures (x : BlendState K) (i : Nat) : Nat → K :=
  pick3 (pick3 (x.w * x.A + (1 - x.w) * x.B) (-x.A) (-x.B) i)
    (pick3 (x.w * x.A' + (1 - x.w) * x.B') (-x.A') (-x.B') i) 0

theorem blend_circuit (x : BlendState K) (h0 : 0 ≤ x.w) (h1 : x.w ≤ 1) :
    Circuit (fun l i => dot 2 l (blendFeatures x i)) 3 (pick3 1 x.w (1 - x.w)) := by
  refine ⟨forall_lt_three (by simp only [pick3]; grind) (by simp only [pick3]; grind)
    (by simp only [pick3]; grind), ⟨0, by omega, by simp only [pick3]; grind⟩, fun l => ?_⟩
  rw [sum_three]; simp only [dot, sum_two, blendFeatures, pick3]; grind

/-- No blend beats a ratio that both parents respect. -/
theorem no_blend_beats_parents (x : BlendState K) (h0 : 0 ≤ x.w) (h1 : x.w ≤ 1)
    (hA : x.A ≤ x.ρ * x.A') (hB : x.B ≤ x.ρ * x.B') :
    x.w * x.A + (1 - x.w) * x.B ≤ x.ρ * (x.w * x.A' + (1 - x.w) * x.B') := by
  refine Classical.byContradiction fun q => ?_
  have v := circuit_vanishes (blend_circuit x h0 h1) (l := pick3 1 (-x.ρ) 0)
    (forall_lt_three (by simp only [dot, sum_two, blendFeatures, pick3]; grind)
      (by simp only [dot, sum_two, blendFeatures, pick3]; grind)
      (by simp only [dot, sum_two, blendFeatures, pick3]; grind)) 0 (by omega) (by simp only [pick3]; grind)
  simp only [dot, sum_two, blendFeatures, pick3] at v; grind

/-- Rotation: if `A` maps the plane of `x` and `A x` with `A (A x) = -ω x`, the states `x` and `A x`
with weights `ω` and 1 close a circuit for every symmetric quadratic storage `H`. -/
theorem rotation_circuit {n : Nat} {A : Nat → Nat → K} {x : Nat → K} {ω : K} (hω : 0 < ω)
    (h : ∀ i, i < n → app n A (app n A x) i = -ω * x i) :
    Circuit (fun (H : { H : Nat → Nat → K // Sym n H }) i =>
      -dot n (app n H.1 (pick3 x (app n A x) x i)) (app n A (pick3 x (app n A x) x i))) 2 (pick3 ω 1 0) := by
  refine ⟨forall_lt_two (by simp only [pick3]; grind) (by simp only [pick3]; grind),
    ⟨0, by omega, by simp only [pick3]; exact hω⟩, fun H => ?_⟩
  have a : dot n (app n H.1 (app n A x)) (app n A (app n A x)) = -ω * dot n (app n H.1 x) (app n A x) := by
    rw [dot_comm, dot_congr h fun _ _ => rfl, dot_smul, sym_adjoint H.2, dot_comm n (app n A x)]
  rw [sum_two]; simp only [pick3]; rw [a]; grind

/-- Gradient flow has no rotating plane. Obtained from the circuit, for any semidefinite mobility. -/
theorem no_rotation_in_gradient_flow {n : Nat} {M H : Nat → Nat → K} {ω : K} {x : Nat → K}
    (hM : Sym n M) (hp : PSD n M) (hH : Sym n H) (hω : 0 < ω)
    (h : ∀ i, i < n → app n M (app n H (app n M (app n H x))) i = -ω * x i) : Null n x := by
  let A : Nat → Nat → K := fun i j => -sum n fun k => M i k * H k j
  have hA : ∀ (y : Nat → K) i, app n A y i = -app n M (app n H y) i := fun y i => by
    have a : app n A y i = -1 * sum n (fun j => sum n fun k => M i k * (H k j * y j)) := by
      show sum n _ = _
      rw [← sum_mul]; refine sum_congr fun j _ => ?_
      show -(sum n fun k => M i k * H k j) * y j = _
      have b : sum n (fun k => M i k * (H k j * y j)) = y j * sum n fun k => M i k * H k j := by
        rw [← sum_mul]; exact sum_congr fun k _ => by grind
      rw [b]; grind
    have c : app n M (app n H y) i = sum n fun j => sum n fun k => M i k * (H k j * y j) := by
      rw [sum_comm]; exact sum_congr fun k _ => (sum_mul _ _ _).symm
    rw [a, c]; grind
  have hAA : ∀ i, i < n → app n A (app n A x) i = -ω * x i := fun i hi => by
    rw [hA, ← h i hi]
    have : app n M (app n H (app n A x)) i = -1 * app n M (app n H (app n M (app n H x))) i := by
      rw [← app_smul]; refine app_congr M (fun j _ => ?_) i
      rw [← app_smul]; exact app_congr H (fun k _ => by rw [hA]; grind) j
    rw [this]; grind
  have val : ∀ y : Nat → K, -dot n (app n H y) (app n A y) = dot n (app n H y) (app n M (app n H y)) :=
    fun y => by
      have : dot n (app n H y) (app n A y) = -1 * dot n (app n H y) (app n M (app n H y)) := by
        rw [dot_comm, dot_comm n (app n H y) (app n M _), ← dot_smul]
        exact dot_congr (fun i _ => by rw [hA]; grind) fun _ _ => rfl
      rw [this]; grind
  have v := circuit_vanishes (rotation_circuit hω hAA) (l := ⟨H, hH⟩)
    (forall_lt_two (by simp only [pick3]; rw [val]; exact hp _) (by simp only [pick3]; rw [val]; exact hp _))
    0 (by omega) (by simp only [pick3]; exact hω)
  simp only [pick3] at v; rw [val] at v
  have ker := psd_kernel hM hp v
  intro i hi
  have e := h i hi
  rw [app_null M (fun j _ => app_null H ker j) i] at e
  rcases mul_eq_zero (show ω * x i = 0 by grind) with k | k <;> grind

/-- The map `v ↦ v × b`. -/
def cross (x b : Nat → K) : Nat → K :=
  pick3 (x 1 * b 2 - x 2 * b 1) (x 2 * b 0 - x 0 * b 2) (x 0 * b 1 - x 1 * b 0)

/-- The magnetic law is not a gradient flow: `v × b = -M H v` for all `v` forces `b = 0`. -/
theorem magnetic_law_not_gradient {M H : Nat → Nat → K} {b : Nat → K} (hM : Sym 3 M) (hp : PSD 3 M)
    (hH : Sym 3 H) (h : ∀ v : Nat → K, ∀ i, i < 3 → cross v b i = -app 3 M (app 3 H v) i) : Null 3 b := by
  refine Classical.byContradiction fun nb => ?_
  have pos : 0 < dot 3 b b := by
    have := dot_self_nonneg 3 b
    have : dot 3 b b ≠ 0 := fun q => nb (null_of_dot_self q)
    grind
  have key : ∀ e : Nat → K, Null 3 (cross e b) := fun e => by
    refine no_rotation_in_gradient_flow (ω := dot 3 b b) hM hp hH pos fun i hi => ?_
    have h1 : ∀ j, j < 3 → app 3 M (app 3 H (cross e b)) j = -1 * cross (cross e b) b j := fun j hj => by
      have := h (cross e b) j hj; grind
    have h2 : app 3 M (app 3 H (app 3 M (app 3 H (cross e b)))) i =
        -1 * app 3 M (app 3 H (cross (cross e b) b)) i := by
      rw [← app_smul]; refine app_congr M (fun j _ => ?_) i
      rw [← app_smul]; exact app_congr H h1 j
    have h3 := h (cross (cross e b) b) i hi
    have h4 : ∀ i, i < 3 → cross (cross (cross e b) b) b i = -dot 3 b b * cross e b i := by
      apply forall_lt_three <;> simp only [cross, pick3, dot, sum_three] <;> grind
    have := h4 i hi
    rw [h2]; grind
  have e0 := key (unit 0)
  have e1 := key (unit 1)
  refine nb (forall_lt_three ?_ ?_ ?_)
  · have := e1 2 (by omega); simp only [cross, pick3, unit] at this; grind
  · have := e0 2 (by omega); simp only [cross, pick3, unit] at this; grind
  · have := e0 1 (by omega); simp only [cross, pick3, unit] at this; grind

/-- **One obstruction, three regimes.** The same lemma blocks a fixed sign rule for the battery pulse,
a one-directional rule along the divertor field line, and a strict quadratic storage for a rotation. -/
theorem unified_obstruction :
    (¬∃ l : K, ∀ i, i < 2 →
      0 < l * pick3 (3 - pulseRule argyroditePulse) (3 - pulseRule garnetPulse) 0 i) ∧
    (¬∃ l : K, ∀ i, i < 2 → 0 < l * pick3 (legRequirement7 1 - legRequirement7 0)
      (upperRequirement7 (1 / 2) - upperRequirement7 0) 0 i) ∧
    (∀ x : BlendState K, 0 ≤ x.w → x.w ≤ 1 →
      ¬∃ l : Nat → K, ∀ i, i < 3 → 0 < dot 2 l (blendFeatures x i)) ∧
    ∀ (n : Nat) (A : Nat → Nat → K) (x : Nat → K) (ω : K), 0 < ω →
      (∀ i, i < n → app n A (app n A x) i = -ω * x i) →
      ¬∃ H : { H : Nat → Nat → K // Sym n H }, ∀ i, i < 2 →
        0 < -dot n (app n H.1 (pick3 x (app n A x) x i)) (app n A (pick3 x (app n A x) x i)) :=
  ⟨circuit_blocks battery_circuit, circuit_blocks divertor_fold_circuit,
    fun x h0 h1 => circuit_blocks (blend_circuit x h0 h1),
    fun _ _ _ _ hω h => circuit_blocks (rotation_circuit hω h)⟩

/-- What a sign change costs: two multipliers, one for each side, always suffice in one feature. -/
theorem two_pieces_suffice (m : Nat) (a : Nat → K) (h : ∀ i, i < m → a i ≠ 0) :
    ∃ l₁ l₂ : K, ∀ i, i < m → 0 < l₁ * a i ∨ 0 < l₂ * a i :=
  ⟨1, -1, fun i hi => by have := h i hi; grind⟩
end Obstruction
