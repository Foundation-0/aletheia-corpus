import FloquetEscape.Damping
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace FloquetEscape
/-! ## 6. A certificate checker over the rationals, proved sound -/

section Sylvester
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

namespace Q4
/-- Coefficients of the drift: `(drift S V).val m = V.pol m (S.flow m)`. The off-diagonal entries are doubled
to stay free of fractions, so the drift is stored twice over. -/
def drift2 (S : Sys K) (V : Q4 K) : Q4 K :=
  ⟨2 * (V.xu * S.a + V.xv * S.n), 2 * (V.yv * S.b - V.yu * S.n),
   2 * (V.xu - V.uu * S.d - V.uv * S.g), 2 * (V.yv - V.vv * S.e + V.uv * S.g),
   V.yu * S.a + V.yv * S.n + V.xv * S.b - V.xu * S.n,
   V.xx + V.uu * S.a + V.uv * S.n - V.xu * S.d - V.xv * S.g,
   V.xy + V.uv * S.a + V.vv * S.n + V.xu * S.g - V.xv * S.e,
   V.xy - V.uu * S.n + V.uv * S.b - V.yu * S.d - V.yv * S.g,
   V.yy - V.uv * S.n + V.vv * S.b + V.yu * S.g - V.yv * S.e,
   V.xv + V.yu - V.uv * S.d - V.uv * S.e + V.uu * S.g - V.vv * S.g⟩

theorem drift2_val (S : Sys K) (V : Q4 K) (m : Z4 K) : (drift2 S V).val m = 2 * V.pol m (S.flow m) := by
  simp only [drift2, val, pol, Sys.flow]; grind

/-- `s V - c I`. -/
def shift (s c : K) (V : Q4 K) : Q4 K :=
  ⟨s * V.xx - c, s * V.yy - c, s * V.uu - c, s * V.vv - c, s * V.xy, s * V.xu, s * V.xv, s * V.yu, s * V.yv, s * V.uv⟩

theorem shift_val (s c : K) (V : Q4 K) (z : Z4 K) : (shift s c V).val z = s * V.val z - c * z.nsq := by
  simp only [shift, val, pol, Z4.nsq]; grind

/-- Positive definiteness by repeated Schur complements, without division. -/
def Pos (P : Q4 K) : Prop :=
  let yy := P.xx * P.yy - P.xy * P.xy
  let uu := P.xx * P.uu - P.xu * P.xu
  let vv := P.xx * P.vv - P.xv * P.xv
  let yu := P.xx * P.yu - P.xy * P.xu
  let yv := P.xx * P.yv - P.xy * P.xv
  let uv := P.xx * P.uv - P.xu * P.xv
  0 < P.xx ∧ 0 < yy ∧ 0 < yy * uu - yu * yu
    ∧ 0 < (yy * uu - yu * yu) * (yy * vv - yv * yv) - (yy * uv - yu * yv) * (yy * uv - yu * yv)

theorem Pos.nonneg {P : Q4 K} (h : P.Pos) (z : Z4 K) : 0 ≤ P.val z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : P.xx * P.val z = (P.xx * z.x + P.xy * z.y + P.xu * z.u + P.xv * z.v) * (P.xx * z.x + P.xy * z.y + P.xu * z.u + P.xv * z.v)
      + ((P.xx * P.yy - P.xy * P.xy) * (z.y * z.y) + (P.xx * P.uu - P.xu * P.xu) * (z.u * z.u)
        + (P.xx * P.vv - P.xv * P.xv) * (z.v * z.v) + 2 * ((P.xx * P.yu - P.xy * P.xu) * (z.y * z.u))
        + 2 * ((P.xx * P.yv - P.xy * P.xv) * (z.y * z.v)) + 2 * ((P.xx * P.uv - P.xu * P.xv) * (z.u * z.v))) := by
    simp only [val, pol]; grind
  generalize P.xx * P.yy - P.xy * P.xy = yy at *
  generalize P.xx * P.uu - P.xu * P.xu = uu at *
  generalize P.xx * P.vv - P.xv * P.xv = vv at *
  generalize P.xx * P.yu - P.xy * P.xu = yu at *
  generalize P.xx * P.yv - P.xy * P.xv = yv at *
  generalize P.xx * P.uv - P.xu * P.xv = uv at *
  have pd : Q2.PD (⟨yy * uu - yu * yu, yy * uv - yu * yv, yy * vv - yv * yv⟩ : Q2 K) := ⟨h3, h4⟩
  have n := pd.nonneg ⟨z.u, z.v⟩
  have e2 : yy * (yy * (z.y * z.y) + uu * (z.u * z.u) + vv * (z.v * z.v) + 2 * (yu * (z.y * z.u))
        + 2 * (yv * (z.y * z.v)) + 2 * (uv * (z.u * z.v)))
      = (yy * z.y + yu * z.u + yv * z.v) * (yy * z.y + yu * z.u + yv * z.v)
        + Q2.val ⟨yy * uu - yu * yu, yy * uv - yu * yv, yy * vv - yv * yv⟩ ⟨z.u, z.v⟩ := by
    simp only [Q2.val]; grind
  have s2 := sq_nonneg (yy * z.y + yu * z.u + yv * z.v)
  have r := nonneg_of_mul_nonneg h2 (by rw [e2]; grind)
  have s1 := sq_nonneg (P.xx * z.x + P.xy * z.y + P.xu * z.u + P.xv * z.v)
  exact nonneg_of_mul_nonneg h1 (by rw [e1]; grind)
end Q4
end Sylvester

/-! ### Certificates, faults and claims -/

deriving instance DecidableEq for V2, Q2, Z4, Q4, Sys

/-- What a fault says about a rejected certificate. -/
inductive Tag
  | areaNotPreserved | modesDoNotCommute | noStretch | zeroVector | notShared | shrinksShared
  | modeNotUnstable | wrongMultiplier | formNotPositive | noDecrease | mixtureNotExcluded | commutatorMislabeled
  | badParameters | belowWindow | aboveWindow
  | badRates | notClosed | ceilingTooLow | unorderedPhases | outputMismatch | workMismatch | noEscape
  | workNotZero | equalEnergies | noDrivingForce | wrongPeak | wrongCeiling
  | concaveHazard | badWeights | lengthMismatch | slackMismatch | wrongDuty | wrongGain
  | notConserved | startNotPositive | noGrowth | noDecay
deriving DecidableEq, Repr

/-- Certificates for the four themes. All data are rational. -/
inductive Cert
  /-- two commuting area preserving maps, the first hyperbolic -/
  | area (A B : M2 Rat)
  /-- modes that share the direction `v`, each with its multiplier on it -/
  | shared (v : V2 Rat) (modes : List (M2 Rat × Rat))
  /-- two unstable maps with a contracting product: multipliers, directions, form, whether they commute -/
  | escape (A B : M2 Rat) (la : Rat) (va : V2 Rat) (lb : Rat) (vb : V2 Rat) (P : Q2 Rat) (commuting : Bool)
  /-- alternating gradient focusing with damping `r` and kick `k` -/
  | window (r k : Rat)
  /-- static volcano with peak `r0` and ceiling `c` -/
  | volcano (A A' B B' r0 c : Rat)
  /-- a closed schedule that beats the static ceiling `J` -/
  | cycle (P Q : Phase Rat) (sched : List Bool) (h0 J made work : Rat)
  /-- a closed schedule with zero work -/
  | zeroWork (P Q : Phase Rat) (sched : List Bool) (h0 J : Rat)
  /-- waveform against the hazard `al j^2 + be j + ga` -/
  | pulse (al be ga : Rat) (w j : List Rat) (slack : Rat)
  /-- on-off waveform against the saturating hazard -/
  | onOff (j0 J D gain : Rat)
  /-- conserved form `V`, bounded below by `l` -/
  | bounded (S : Sys Rat) (V : Q4 Rat) (l : Rat)
  /-- form `V` that grows at rate `c`, positive at `z0` -/
  | grow (S : Sys Rat) (V : Q4 Rat) (c : Rat) (z0 : Z4 Rat)
  /-- form `V`, bounded below by `l`, that decays at rate `c` -/
  | settle (S : Sys Rat) (V : Q4 Rat) (c l : Rat)

def chk (p : Prop) [Decidable p] (t : Tag) : List Tag := if p then [] else [t]

theorem chk_nil {p : Prop} [Decidable p] {t : Tag} : chk p t = [] ↔ p := by
  unfold chk; split <;> simp_all

def onSched (s : List Bool) : Nat → Bool := fun t => s.getD t false
/-- Occupancies computed along a schedule. -/
def occs (P Q : Phase Rat) (s : List Bool) (h0 : Rat) : Nat → Rat
  | 0 => h0
  | n + 1 => (Two P Q (onSched s) n).next (occs P Q s h0 n)
def madeBy (P Q : Phase Rat) (s : List Bool) (h0 : Rat) : Rat :=
  sum s.length fun t => (Two P Q (onSched s) t).made (occs P Q s h0 t)
def workOn (P Q : Phase Rat) (s : List Bool) (h0 : Rat) : Rat :=
  work s.length (Two P Q (onSched s)) (occs P Q s h0)
def entries (l : List Rat) : Nat → Rat := fun i => l.getD i 0

instance (p : Phase Rat) : Decidable p.Valid := by unfold Phase.Valid; infer_instance
instance (P : Q2 Rat) : Decidable P.PD := by unfold Q2.PD; infer_instance
instance (P : Q4 Rat) : Decidable P.Pos := by unfold Q4.Pos; infer_instance

/-- All faults of a certificate. An empty list means acceptance. -/
def faults : Cert → List Tag
  | .area A B =>
    chk (A.det = 1 ∧ B.det = 1) .areaNotPreserved
      ++ chk (M2.mul A B = M2.mul B A) .modesDoNotCommute ++ chk (4 < A.tr * A.tr) .noStretch
  | .shared v modes =>
    chk (v ≠ ⟨0, 0⟩) .zeroVector
      ++ chk (∀ m ∈ modes, M2.app m.1 v = ⟨m.2 * v.x, m.2 * v.y⟩) .notShared
      ++ chk (∀ m ∈ modes, 1 ≤ m.2 * m.2) .shrinksShared
  | .escape A B la va lb vb P com =>
    chk (va ≠ ⟨0, 0⟩ ∧ vb ≠ ⟨0, 0⟩) .zeroVector
      ++ chk (A.app va = ⟨la * va.x, la * va.y⟩ ∧ B.app vb = ⟨lb * vb.x, lb * vb.y⟩) .wrongMultiplier
      ++ chk (1 < la * la ∧ 1 < lb * lb) .modeNotUnstable
      ++ chk P.PD .formNotPositive ++ chk (P.sub (P.pull (M2.mul B A))).PD .noDecrease
      ++ chk (2 ≤ A.tr ∧ 2 ≤ B.tr) .mixtureNotExcluded
      ++ chk (com = decide (M2.mul A B = M2.mul B A)) .commutatorMislabeled
  | .window r k =>
    chk (0 < r ∧ r < 1 ∧ 0 < k) .badParameters
      ++ chk ((1 - r) * (1 - r) ≤ r * k) .belowWindow ++ chk (r * k < 1 + r * r) .aboveWindow
  | .volcano A A' B B' r0 c =>
    chk (0 < A + B' ∧ 0 < r0) .badParameters ++ chk (0 < A * B - A' * B') .noDrivingForce
      ++ chk (A' + B = (A + B') * (r0 * r0)) .wrongPeak
      ++ chk (c = (A * B - A' * B') / (2 * ((A + B') * r0))) .wrongCeiling
  | .cycle P Q s h0 J m w =>
    chk (P.Valid ∧ Q.Valid) .badRates ++ chk (occs P Q s h0 s.length = h0) .notClosed
      ++ chk (P.steady ≤ J ∧ Q.steady ≤ J) .ceilingTooLow
      ++ chk (P.E < Q.E ∧ Q.fill ≤ P.fill ∧ P.empty ≤ Q.empty) .unorderedPhases
      ++ chk (madeBy P Q s h0 = m) .outputMismatch ++ chk (workOn P Q s h0 = w) .workMismatch
      ++ chk (nat s.length * J < madeBy P Q s h0) .noEscape
  | .zeroWork P Q s h0 J =>
    chk (P.Valid ∧ Q.Valid) .badRates ++ chk (occs P Q s h0 s.length = h0) .notClosed
      ++ chk (P.steady ≤ J ∧ Q.steady ≤ J) .ceilingTooLow ++ chk (P.E ≠ Q.E) .equalEnergies
      ++ chk (workOn P Q s h0 = 0) .workNotZero
  | .pulse al _ _ w j slack =>
    chk (0 ≤ al) .concaveHazard ++ chk (j.length = w.length) .lengthMismatch
      ++ chk ((∀ i, i < w.length → 0 ≤ entries w i) ∧ sum w.length (entries w) = 1) .badWeights
      ++ chk (slack = al * avg w.length (entries w) fun i =>
          (entries j i - avg w.length (entries w) (entries j)) * (entries j i - avg w.length (entries w) (entries j)))
        .slackMismatch
  | .onOff j0 J D gain =>
    chk (0 < j0 ∧ j0 < J) .badParameters ++ chk (D = j0 * (1 + J) / (J * (1 + j0))) .wrongDuty
      ++ chk (gain = (1 + J) / (1 + j0)) .wrongGain
  | .bounded S V l =>
    chk (0 < l) .badParameters ++ chk (Q4.drift2 S V = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) .notConserved
      ++ chk (Q4.shift 1 l V).Pos .formNotPositive
  | .grow S V c z0 =>
    chk (0 < c) .badParameters ++ chk (0 < V.val z0) .startNotPositive
      ++ chk (Q4.shift 1 (2 * c) (Q4.drift2 S V)).Pos .noGrowth
  | .settle S V c l =>
    chk (0 < c ∧ 0 < l) .badParameters ++ chk (Q4.shift 1 l V).Pos .formNotPositive
      ++ chk (Q4.shift (-1) (2 * c) (Q4.drift2 S V)).Pos .noDecay

/-- What an accepted certificate means. -/
def Claim : Cert → Prop
  | .area A B => 4 ≤ (M2.mul B A).tr * (M2.mul B A).tr
  | .shared _ modes => ∀ w : List (M2 Rat), (∀ A ∈ w, ∃ l, (A, l) ∈ modes) → ¬ (word w).Jury
  | .escape A B _ va _ vb _ com =>
    Escape A B ∧ (Diverges fun n => ((M2.pow A n).app va).nsq) ∧ (Diverges fun n => ((M2.pow B n).app vb).nsq)
      ∧ (∀ v, Vanishes fun n => (alt A B v n).nsq)
      ∧ (∀ t : Rat, 0 ≤ t → t ≤ 1 → ¬ (M2.blend t A B).Jury) ∧ (com = true ↔ M2.mul A B = M2.mul B A)
  | .window r k => ¬ (cell r k).Jury ∧ (M2.mul (cell r (-k)) (cell r k)).Jury
      ∧ (M2.mul (cell r k) (cell r (-k))).Jury
  | .volcano A A' B B' r0 c => ∀ r E : Rat, 0 < r → (bep A A' B B' (r * r) r⁻¹ E).steady ≤ c
      ∧ ((bep A A' B B' (r * r) r⁻¹ E).steady = c ↔ r = r0)
  | .cycle P Q s h0 J m w => Closed s.length (Two P Q (onSched s)) (occs P Q s h0)
      ∧ P.steady ≤ J ∧ Q.steady ≤ J ∧ madeBy P Q s h0 = m ∧ workOn P Q s h0 = w
      ∧ nat s.length * J < m ∧ 0 < w ∧ (Q.E - P.E) * (m - nat s.length * J) ≤ w
  | .zeroWork P Q s h0 J => madeBy P Q s h0 ≤ nat s.length * J
  | .pulse al be ga w j slack => Convex (fun x : Rat => al * (x * x) + be * x + ga)
      ∧ avg w.length (entries w) (fun i => al * (entries j i * entries j i) + be * entries j i + ga)
        - (al * (avg w.length (entries w) (entries j) * avg w.length (entries w) (entries j))
          + be * avg w.length (entries w) (entries j) + ga) = slack ∧ 0 ≤ slack
  | .onOff j0 J D gain =>
      (∀ n (w j : Nat → Rat), Wave n w → (∀ i, i < n → 0 ≤ j i ∧ j i ≤ J) →
        avg n w (fun i => sat (j i)) ≤ sat j0 → avg n w j ≤ j0 * gain)
      ∧ avg 2 (duty D) (fun i => sat (onOff J i)) = sat j0 ∧ avg 2 (duty D) (onOff J) = j0 * gain ∧ 1 < gain
  | .bounded S V l => ∀ (q : Rat) (z : Nat → Z4 Rat), Orbit S q z → ∀ n, (z n).nsq ≤ V.size / l * (z 0).nsq
  | .grow S _ _ z0 => ∀ q : Rat, 0 < q → ∀ z, Orbit S q z → z 0 = z0 → Diverges fun n => (z n).nsq
  | .settle S _ _ _ => ∀ q : Rat, 0 < q → ∀ z, Orbit S q z → Vanishes fun n => (z n).nsq

/-- **Soundness.** A certificate without faults proves its claim. -/
theorem sound (c : Cert) (h : faults c = []) : Claim c := by
  cases c with
  | area A B =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    exact area_preserving_no_escape h.1.1.1 h.1.1.2 h.1.2 h.2
  | shared v modes =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    intro w hw
    refine shared_direction_no_escape h.1.1 fun A hA => ?_
    obtain ⟨l, hl⟩ := hw A hA
    exact ⟨l, h.2 _ hl, h.1.2 _ hl⟩
  | escape A B la va lb vb P com =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    have j : (M2.mul B A).Jury := M2.jury_of_lyap ⟨h4, h5⟩
    refine ⟨⟨not_jury_of_eigen h1.1 h2.1 (Std.le_of_lt h3.1), not_jury_of_eigen h1.2 h2.2 (Std.le_of_lt h3.2), j⟩,
      M2.eigen_diverges rat_arch h1.1 h2.1 h3.1, M2.eigen_diverges rat_arch h1.2 h2.2 h3.2,
      (alt_vanishes_iff rat_arch A B).2 j, fun t => blend_never_jury h6.1 h6.2, ?_⟩
    rw [h7]; exact decide_eq_true_iff
  | window r k =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    exact (focusing_window h.1.1.1 h.1.1.2.1 h.1.1.2.2).2 ⟨h.1.2, h.2⟩
  | volcano A A' B B' r0 c =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    intro r E hr
    rw [h.2]
    exact volcano_ceiling h.1.1.1.1 hr h.1.1.1.2 h.1.1.2 h.1.2
  | cycle P Q s h0 J m w =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    have c : Closed s.length (Two P Q (onSched s)) (occs P Q s h0) :=
      ⟨fun t _ => by
        simp only [Two]; cases onSched s t
        · exact h1.2
        · exact h1.1, fun t _ => rfl, h2⟩
    have k := above_ceiling_costs_work c h1.1 h1.2 ⟨h4.1, h4.2.1, h4.2.2⟩ h3.1 h3.2 h7
    refine ⟨c, h3.1, h3.2, h5, h6, ?_, ?_, ?_⟩
    · rw [← h5]; exact h7
    · rw [← h6]; exact k.1
    · rw [← h5, ← h6]; exact k.2
  | zeroWork P Q s h0 J =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have c : Closed s.length (Two P Q (onSched s)) (occs P Q s h0) :=
      ⟨fun t _ => by
        simp only [Two]; cases onSched s t
        · exact h1.2
        · exact h1.1, fun t _ => rfl, h2⟩
    exact zero_work_below_ceiling c h4 h5 h3.1 h3.2
  | pulse al be ga w j slack =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := h
    have W : Wave w.length (entries w) := ⟨h3.1, h3.2⟩
    refine ⟨quadratic_convex h1, ?_, ?_⟩
    · rw [quadratic_slack W, h4]
    · rw [h4]
      exact mul_nonneg h1 (sum_nonneg fun i hi => mul_nonneg (W.nonneg i hi) (sq_nonneg _))
  | onOff j0 J D gain =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have a := saturation_escape h1.1 h1.2
    have b := saturation_duty h1.1 h1.2
    rw [h2, h3]
    exact ⟨a.1, b.2.2.1, b.2.2.2, a.2.2⟩
  | bounded S V l =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro q z o n
    refine FloquetEscape.bounded h1 (fun z => ?_) (fun m => ?_) o n
    · have := h3.nonneg z; rw [Q4.shift_val] at this; grind
    · have := Q4.drift2_val S V m
      rw [h2] at this
      simp only [Q4.val] at this
      have z : Q4.pol (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Q4 Rat) m m = 0 := by simp only [Q4.pol]; grind
      rw [z] at this; grind
  | grow S V c z0 =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro q hq z o e
    refine growth rat_arch hq h1 (fun m => ?_) o (by rw [e]; exact h2)
    have := h3.nonneg m; rw [Q4.shift_val, Q4.drift2_val] at this; grind
  | settle S V c l =>
    simp only [faults, List.append_eq_nil_iff, chk_nil] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro q hq z o
    refine decay rat_arch hq h1.1 h1.2 (V := V) (fun z => ?_) (fun m => ?_) o
    · have := h2.nonneg z; rw [Q4.shift_val] at this; grind
    · have := h3.nonneg m; rw [Q4.shift_val, Q4.drift2_val] at this; grind
end FloquetEscape
