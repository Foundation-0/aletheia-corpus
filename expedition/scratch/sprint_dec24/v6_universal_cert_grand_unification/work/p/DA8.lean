import DA7
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace UniversalCertUnification

namespace IR
section Nonlinear
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The product of two noise parts stays within `crossRad` of `halfDiag`: each square `e²` lies in
`[0, 1]` and each mixed product in `[-1, 1]`. -/
theorem noise_product {ε : Nat → K} (h : Small ε) (l m : List Rat) :
    -inj (crossRad l m) ≤ noise ε l * noise ε m - inj (halfDiag l m) ∧
      noise ε l * noise ε m - inj (halfDiag l m) ≤ inj (crossRad l m) := by
  induction l generalizing m ε with
  | nil =>
    show -inj 0 ≤ 0 * noise ε m - inj 0 ∧ 0 * noise ε m - inj 0 ≤ inj 0
    rw [inj_zero]; grind
  | cons a l ih =>
    cases m with
    | nil =>
      show -inj 0 ≤ noise ε (a :: l) * 0 - inj 0 ∧ noise ε (a :: l) * 0 - inj 0 ≤ inj 0
      rw [inj_zero]; grind
    | cons b m =>
      let ε' : Nat → K := fun k => ε (k + 1)
      have hε' : Small ε' := fun k => h (k + 1)
      have t := h 0
      have i := ih (m := m) hε'
      -- the mixed terms with symbol 0
      have c : -inj (radius (addL (scaleL a m) (scaleL b l))) ≤
            ε 0 * (inj a * noise ε' m + inj b * noise ε' l) ∧
          ε 0 * (inj a * noise ε' m + inj b * noise ε' l) ≤ inj (radius (addL (scaleL a m) (scaleL b l))) := by
        have q := noise_bound hε' (addL (scaleL a m) (scaleL b l))
        rw [noise_addL, noise_scaleL, noise_scaleL] at q
        generalize inj a * noise ε' m + inj b * noise ε' l = y at q ⊢
        generalize inj (K := K) (radius (addL (scaleL a m) (scaleL b l))) = r at q ⊢
        have p1 := mul_nonneg (show 0 ≤ 1 + ε 0 by grind) (show 0 ≤ r + y by grind)
        have p2 := mul_nonneg (show 0 ≤ 1 - ε 0 by grind) (show 0 ≤ r - y by grind)
        have p3 := mul_nonneg (show 0 ≤ 1 + ε 0 by grind) (show 0 ≤ r - y by grind)
        have p4 := mul_nonneg (show 0 ≤ 1 - ε 0 by grind) (show 0 ≤ r + y by grind)
        constructor <;> grind
      -- the square of symbol 0, centred at one half
      have s : -1 ≤ 2 * (ε 0 * ε 0) - 1 ∧ 2 * (ε 0 * ε 0) - 1 ≤ 1 := by
        have p := sq_nonneg (ε 0)
        have q := mul_nonneg (show 0 ≤ 1 + ε 0 by grind) (show 0 ≤ 1 - ε 0 by grind)
        constructor <;> grind
      have d := abs_bound (K := K) (a * b) s
      show -inj (rabs (a * b) / 2 + radius (addL (scaleL a m) (scaleL b l)) + crossRad l m) ≤
          (inj a * ε 0 + noise ε' l) * (inj b * ε 0 + noise ε' m) - inj (a * b / 2 + halfDiag l m) ∧
        (inj a * ε 0 + noise ε' l) * (inj b * ε 0 + noise ε' m) - inj (a * b / 2 + halfDiag l m) ≤
          inj (rabs (a * b) / 2 + radius (addL (scaleL a m) (scaleL b l)) + crossRad l m)
      simp only [inj_add, inj_half]
      rw [inj_mul] at d ⊢
      constructor <;> grind

theorem minO_le (a b : Rat) : minO (some a) b ≤ a ∧ minO (some a) b ≤ b := by
  simp only [minO]; split <;> grind
theorem le_maxO (a b : Rat) : a ≤ maxO (some a) b ∧ b ≤ maxO (some a) b := by
  simp only [maxO]; split <;> grind

/-- A product of two bounded quantities lies between the extreme corner products. -/
theorem corner_bound {a b c d : Rat} {x y : K} (hx : inj a ≤ x ∧ x ≤ inj b) (hy : inj c ≤ y ∧ y ≤ inj d) :
    inj (min4 (a * c) (a * d) (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ inj (max4 (a * c) (a * d) (b * c) (b * d)) := by
  have m1 := minO_le (a * c) (a * d); have m2 := minO_le (b * c) (b * d)
  have m3 := minO_le (minO (some (a * c)) (a * d)) (minO (some (b * c)) (b * d))
  have M1 := le_maxO (a * c) (a * d); have M2 := le_maxO (b * c) (b * d)
  have M3 := le_maxO (maxO (some (a * c)) (a * d)) (maxO (some (b * c)) (b * d))
  have low : ∀ q : Rat, min4 (a * c) (a * d) (b * c) (b * d) ≤ q → inj (K := K) (min4 (a * c) (a * d) (b * c) (b * d)) ≤ inj q :=
    fun q h => inj_le.2 h
  have high : ∀ q : Rat, q ≤ max4 (a * c) (a * d) (b * c) (b * d) → inj (K := K) q ≤ inj (max4 (a * c) (a * d) (b * c) (b * d)) :=
    fun q h => inj_le.2 h
  have l1 := low (a * c) (by unfold min4; grind); have l2 := low (a * d) (by unfold min4; grind)
  have l3 := low (b * c) (by unfold min4; grind); have l4 := low (b * d) (by unfold min4; grind)
  have h1 := high (a * c) (by unfold max4; grind); have h2 := high (a * d) (by unfold max4; grind)
  have h3 := high (b * c) (by unfold max4; grind); have h4 := high (b * d) (by unfold max4; grind)
  rw [inj_mul] at l1 l2 l3 l4 h1 h2 h3 h4
  generalize inj (K := K) (min4 (a * c) (a * d) (b * c) (b * d)) = lo at *
  generalize inj (K := K) (max4 (a * c) (a * d) (b * c) (b * d)) = hi at *
  -- first move `y` to a corner for each end of `x`, then move `x`
  have side : ∀ u : K, (lo ≤ u * inj c ∧ u * inj c ≤ hi) → (lo ≤ u * inj d ∧ u * inj d ≤ hi) →
      lo ≤ u * y ∧ u * y ≤ hi := fun u p q => by
    rcases Std.le_total (a := 0) (b := u) with k | k
    · have := mul_nonneg k (show 0 ≤ y - inj c by grind)
      have := mul_nonneg k (show 0 ≤ inj d - y by grind)
      constructor <;> grind
    · have := mul_nonneg (show 0 ≤ -u by grind) (show 0 ≤ y - inj c by grind)
      have := mul_nonneg (show 0 ≤ -u by grind) (show 0 ≤ inj d - y by grind)
      constructor <;> grind
  have A := side (inj a) ⟨l1, h1⟩ ⟨l2, h2⟩
  have B := side (inj b) ⟨l3, h3⟩ ⟨l4, h4⟩
  rcases Std.le_total (a := 0) (b := y) with k | k
  · have := mul_nonneg k (show 0 ≤ x - inj a by grind)
    have := mul_nonneg k (show 0 ≤ inj b - x by grind)
    constructor <;> grind
  · have := mul_nonneg (show 0 ≤ -y by grind) (show 0 ≤ x - inj a by grind)
    have := mul_nonneg (show 0 ≤ -y by grind) (show 0 ≤ inj b - x by grind)
    constructor <;> grind

theorem isPoint_spec {v : AVal} {a : Rat} (h : IsPoint v = some a) : v.lo = some a ∧ v.hi = some a := by
  simp only [IsPoint] at h
  split at h
  · rename_i p q hp hq
    split at h
    · cases h; rename_i e; exact ⟨hp, by rw [hq, e]⟩
    · cases h
  · cases h

theorem isPoint_value {ε : Nat → K} {N : Nat} {v : AVal} {a : Rat} {x : K} (h : IsPoint v = some a)
    (hv : Has ε N v x) : x = inj a := by
  obtain ⟨p, q⟩ := isPoint_spec h
  have := hv.1 a p; have := hv.2.1 a q; grind

/-- The extra symbol of a rule absorbs its remainder, and nothing already named changes. -/
def Extends (ε ε' : Nat → K) (N : Nat) : Prop := Small ε' ∧ ∀ k, k < N → ε k = ε' k

theorem mul_sound {ε : Nat → K} {N : Nat} {same : Bool} {u v : AVal} {x y : K} (hε : Small ε)
    (hu : Has ε N u x) (hv : Has ε N v y) (hs : same = true → x = y) :
    ∃ ε', Extends ε ε' N ∧ Has ε' (N + 1) (mul N same u v) (x * y) := by
  have triv : ∀ {w : AVal}, Has ε N w (x * y) → ∃ ε', Extends ε ε' N ∧ Has ε' (N + 1) w (x * y) :=
    fun h => ⟨ε, ⟨hε, fun _ _ => rfl⟩, has_mono h (Nat.le_succ N) fun _ _ => rfl⟩
  simp only [mul]; split
  · rename_i a h
    have q := scale_sound a hε hv
    rw [← isPoint_value h hu] at q
    exact triv q
  · rename_i b _ h
    have q := scale_sound b hε hu
    rw [← isPoint_value h hv] at q
    have e : y * x = x * y := by grind
    rw [e] at q; exact triv q
  · unfold mulForms; split
    · rename_i a b p l c d q m ha hb hf hc hd hg
      have hx := And.intro (hu.1 a ha) (hu.2.1 b hb)
      have hy := And.intro (hv.1 c hc) (hv.2.1 d hd)
      obtain ⟨ex, lx⟩ := hu.2.2 _ _ hf
      obtain ⟨ey, ly⟩ := hv.2.2 _ _ hg
      obtain ⟨t, ht, et⟩ := as_symbol (noise_product hε l m)
      have hε' := put_unit (N := N) hε ht
      have keep := put_below ε N t
      refine ⟨put ε N t, ⟨hε', keep⟩, tight_sound hε' ⟨fun r k => ?_, fun r k => ?_, fun r w k => ?_⟩⟩
      · have cb := (corner_bound hx hy).1
        cases k; split
        · rename_i s
          refine maxO_le (fun _ e => by cases e; exact cb) ?_
          rw [inj_zero, ← hs s]; exact sq_nonneg x
        · exact cb
      · cases k; exact (corner_bound hx hy).2
      · simp only [Option.some.injEq, Prod.mk.injEq] at k
        obtain ⟨rfl, rfl⟩ := k
        have nl : noise (put ε N t) l = noise ε l := (noise_congr fun k hk => keep k (by omega)).symm
        have nm : noise (put ε N t) m = noise ε m := (noise_congr fun k hk => keep k (by omega)).symm
        refine ⟨?_, by simp only [length_addL, length_scaleL, length_fresh]; omega⟩
        simp only [noise_addL, noise_scaleL, noise_fresh, put_at, nl, nm, inj_add, inj_mul]
        rw [ex, ey]; grind
    · exact ⟨ε, ⟨hε, fun _ _ => rfl⟩, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem apart_spec {v : AVal} (h : apart v = true) :
    (∃ a, v.lo = some a ∧ 0 < a) ∨ ∃ b, v.hi = some b ∧ b < 0 := by
  simp only [apart, Bool.or_eq_true] at h
  rcases h with h | h
  · cases k : v.lo <;> simp [k] at h
    exact .inl ⟨_, rfl, h⟩
  · cases k : v.hi <;> simp [k] at h
    exact .inr ⟨_, rfl, h⟩

theorem recip_mono {p q : K} (h : 0 < p * q) (k : p ≤ q) : 1 / q ≤ 1 / p := by
  have hp : p ≠ 0 := fun e => by rw [e] at h; grind
  have hq : q ≠ 0 := fun e => by rw [e] at h; grind
  have e : p * q * (1 / p - 1 / q) = q - p := by grind
  have := nonneg_of_mul_nonneg h (by rw [e]; grind)
  grind

/-- With `s ≤ 1/(p q)` for all `p, q` in the range, `1/x + s x` does not increase. -/
theorem slope_mono {p q s : K} (h : 0 < p * q) (hs : s * (p * q) ≤ 1) (k : p ≤ q) :
    1 / q + s * q ≤ 1 / p + s * p := by
  have hp : p ≠ 0 := fun e => by rw [e] at h; grind
  have hq : q ≠ 0 := fun e => by rw [e] at h; grind
  have e : p * q * (1 / p + s * p - (1 / q + s * q)) = (q - p) * (1 - s * (p * q)) := by grind
  have := nonneg_of_mul_nonneg h (by rw [e]; exact mul_nonneg (by grind) (by grind))
  grind

theorem inj_recip (b : Rat) : inj (K := K) (1 / b) = 1 / inj b := by rw [inj_div, inj_one]

theorem inv_sound {ε : Nat → K} {N : Nat} {v w : AVal} {x : K} (hε : Small ε) (hv : Has ε N v x)
    (h : inv N v = some w) : x ≠ 0 ∧ ∃ ε', Extends ε ε' N ∧ Has ε' (N + 1) w (1 / x) := by
  simp only [inv] at h
  split at h
  rotate_left
  · cases h
  rename_i ap
  -- the sign of `x`, and of every endpoint on record
  have sign : x ≠ 0 ∧ (∀ a, v.lo = some a → 0 < inj a * x ∨ x < 0) ∧ (∀ b, v.hi = some b → 0 < x * inj b ∨ 0 < x) ∧
      (0 < x → ∀ b, v.hi = some b → 0 < x * inj b) ∧ (x < 0 → ∀ a, v.lo = some a → 0 < inj a * x) ∧
      ((∃ a, v.lo = some a ∧ 0 < inj (K := K) a) ∧ 0 < x ∨ (∃ b, v.hi = some b ∧ inj (K := K) b < 0) ∧ x < 0) := by
    have pp : ∀ {p q : K}, p < 0 → q < 0 → 0 < p * q := fun {p q} hp hq => by
      have := mul_pos (show 0 < -p by grind) (show 0 < -q by grind); grind
    have up : 0 < x → ∀ b, v.hi = some b → 0 < x * inj b := fun hx b hb =>
      mul_pos hx (by have := hv.2.1 b hb; grind)
    have dn : x < 0 → ∀ a, v.lo = some a → 0 < inj a * x := fun hx a ha =>
      pp (by have := hv.1 a ha; grind) hx
    rcases apart_spec ap with ⟨a, ha, pa⟩ | ⟨b, hb, nb⟩
    · have := inj_pos (K := K) pa
      have hx : 0 < x := by have := hv.1 a ha; grind
      refine ⟨by grind, fun a' ha' => .inl ?_, fun b hb => .inl (up hx b hb), up, dn, .inl ⟨⟨a, ha, this⟩, hx⟩⟩
      rw [ha] at ha'; cases ha'; exact mul_pos this hx
    · have : inj (K := K) b < 0 := by
        have := inj_lt (K := K) (a := b) (b := 0); rw [inj_zero] at this; exact this.2 nb
      have hx : x < 0 := by have := hv.2.1 b hb; grind
      refine ⟨by grind, fun a ha => .inr hx, fun b' hb' => .inl ?_, up, dn, .inr ⟨⟨b, hb, this⟩, hx⟩⟩
      rw [hb] at hb'; cases hb'; exact pp hx this
  obtain ⟨hx0, _, _, up, dn, side⟩ := sign
  refine ⟨hx0, ?_⟩
  split at h
  · rename_i a b c l ha hb hf
    cases h
    have xa := hv.1 a ha; have xb := hv.2.1 b hb
    -- both endpoints have the sign of `x`
    have pax : 0 < inj (K := K) a * x := by
      rcases side with ⟨⟨a', ha', p⟩, hx⟩ | ⟨_, hx⟩
      · rw [ha] at ha'; cases ha'; exact mul_pos p hx
      · exact dn hx a ha
    have pxb : 0 < x * inj (K := K) b := by
      rcases side with ⟨_, hx⟩ | ⟨⟨b', hb', p⟩, hx⟩
      · exact up hx b hb
      · rw [hb] at hb'; cases hb'
        have := mul_pos (show 0 < -x by grind) (show 0 < -inj (K := K) b by grind); grind
    let m := maxO (some (a * a)) (b * b)
    have m1 := (le_maxO (a * a) (b * b)).1
    have m2 := (le_maxO (a * a) (b * b)).2
    have ma : inj (K := K) a * inj a ≤ inj m := by rw [← inj_mul]; exact inj_le.2 m1
    have mb : inj (K := K) b * inj b ≤ inj m := by rw [← inj_mul]; exact inj_le.2 m2
    -- every product of two values of the range is at most `m`
    have cap : inj (K := K) a * x ≤ inj m ∧ x * inj b ≤ inj m := by
      rcases side with ⟨_, hx⟩ | ⟨_, hx⟩
      · have q1 := mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ inj b - x by grind)
        have q2 := mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ x - inj a by grind)
        have q3 := mul_nonneg (show 0 ≤ inj (K := K) b by grind) (show 0 ≤ inj b - x by grind)
        constructor <;> grind
      · have q1 := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ inj b - x by grind)
        have q2 := mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ x - inj a by grind)
        have q3 := mul_nonneg (show 0 ≤ -inj (K := K) a by grind) (show 0 ≤ x - inj a by grind)
        constructor <;> grind
    have mpos : 0 < inj (K := K) m := by grind
    have es : inj (K := K) (1 / m) * inj m = 1 := by rw [inj_recip]; grind
    have spos : 0 < inj (K := K) (1 / m) := by rw [inj_recip]; exact inv_pos mpos
    have capS : ∀ z : K, z ≤ inj m → inj (1 / m) * z ≤ 1 := fun z hz => by
      have := mul_nonneg (show 0 ≤ inj (K := K) (1 / m) by grind) (show 0 ≤ inj m - z by grind); grind
    have g1 := slope_mono pax (capS _ cap.1) xa
    have g2 := slope_mono pxb (capS _ cap.2) xb
    let s := 1 / m
    let g := 1 / b + s * b
    let h' := 1 / a + s * a
    have eg : inj (K := K) g = 1 / inj b + inj s * inj b := by show inj (1 / b + s * b) = _; rw [inj_add, inj_mul, inj_recip]
    have eh : inj (K := K) h' = 1 / inj a + inj s * inj a := by show inj (1 / a + s * a) = _; rw [inj_add, inj_mul, inj_recip]
    obtain ⟨t, ht, et⟩ := as_symbol (r := inj ((h' - g) / 2)) (y := 1 / x + inj s * x - inj ((g + h') / 2)) (by
      rw [inj_half, inj_half, inj_sub h' g, inj_add g h', eg, eh]; constructor <;> grind)
    have hε' := put_unit (N := N) hε ht
    have keep := put_below ε N t
    obtain ⟨ex, lx⟩ := hv.2.2 _ _ hf
    refine ⟨put ε N t, ⟨hε', keep⟩, tight_sound hε' ⟨fun r k => ?_, fun r k => ?_, fun r w k => ?_⟩⟩
    · cases k; rw [inj_recip]; exact recip_mono pxb xb
    · cases k; rw [inj_recip]; exact recip_mono pax xa
    · simp only [Option.some.injEq, Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      have nl : noise (put ε N t) l = noise ε l := (noise_congr fun k hk => keep k (by omega)).symm
      refine ⟨?_, by simp only [length_addL, length_scaleL, length_fresh]; omega⟩
      simp only [noise_addL, noise_scaleL, noise_fresh, put_at, nl]
      rw [et, inj_neg, inj_sub, inj_mul]
      have : inj (K := K) s * x = inj s * inj c + inj s * noise ε l := by rw [ex]; grind
      show 1 / x = inj ((g + h') / 2) - inj s * inj c + (-inj s * noise ε l + (1 / x + inj s * x - inj ((g + h') / 2)))
      grind
  · cases h
    refine ⟨ε, ⟨hε, fun _ _ => rfl⟩, fun r k => ?_, fun r k => ?_, fun _ _ k => by simp at k⟩
    · cases k; split
      · rename_i b hb
        rw [inj_recip]
        rcases side with ⟨_, hx⟩ | ⟨⟨b', hb', p⟩, hx⟩
        · exact recip_mono (up hx b hb) (hv.2.1 b hb)
        · rw [hb] at hb'; cases hb'
          exact recip_mono (by have := mul_pos (show 0 < -x by grind) (show 0 < -inj (K := K) b by grind); grind) (hv.2.1 b hb)
      · rename_i hb
        rcases side with ⟨_, hx⟩ | ⟨⟨b', hb', p⟩, hx⟩
        · rw [inj_zero]; have := inv_pos hx; grind
        · rw [hb] at hb'; cases hb'
    · cases k; split
      · rename_i a ha
        rw [inj_recip]
        rcases side with ⟨⟨a', ha', p⟩, hx⟩ | ⟨_, hx⟩
        · rw [ha] at ha'; cases ha'; exact recip_mono (mul_pos p hx) (hv.1 a ha)
        · exact recip_mono (dn hx a ha) (hv.1 a ha)
      · rename_i ha
        rcases side with ⟨⟨a', ha', p⟩, hx⟩ | ⟨_, hx⟩
        · rw [ha] at ha'; cases ha'
        · rw [inj_zero]; have := inv_pos (show 0 < -x by grind)
          have e : 1 / -x = -(1 / x) := by grind
          rw [e] at this; grind
end Nonlinear
end IR
end UniversalCertUnification
