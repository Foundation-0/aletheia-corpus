import PCurvature.Monodromy.Periods.Defs
import PCurvature.DifferentialEquations.Charts
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

noncomputable section
namespace PCurvatureTheory.Monodromy.Periods
open Matrix Polynomial Metric Topology
open scoped Matrix.Norms.Operator
variable {r : Type} [Fintype r] [DecidableEq r] {P : Finset ℂ} {S : Sys ℂ r} {M v : Cochain P (Matrix r r ℂ)}
  {Y : Chart P → ℂ → Matrix r r ℂ} {i j : Chart P} {z : ℂ} {w : ℂ → Matrix r r ℂ}

omit [DecidableEq r] in
theorem hasDerivAt_iff {D : Matrix r r ℂ} : HasDerivAt w D z ↔ ∀ a b, HasDerivAt (w · a b) (D a b) z :=
  (hasDerivAt_pi (φ := fun z a b => w z a b) (φ' := fun a b => D a b)).trans (forall_congr' fun _ => hasDerivAt_pi)

def form (q : ℂ[X]) : Matrix r r ℂ[X] →ₗ[ℂ] ℂ → Matrix r r ℂ where
  toFun B z := (q.eval z)⁻¹ • B.map (eval z)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

omit [Fintype r] [DecidableEq r] in
theorem form_apply (q : ℂ[X]) (B : Matrix r r ℂ[X]) (z : ℂ) : form q B z = (q.eval z)⁻¹ • B.map (eval z) := rfl

omit [Fintype r] [DecidableEq r] in
theorem form_raise (q : ℂ[X]) (B : Matrix r r ℂ[X]) (m n : ℕ) : form (q ^ (m + n + 1)) (q ^ n • B) = form (q ^ (m + 1)) B := by
  ext z a b
  by_cases h : q.eval z = 0 <;> simp [form_apply, h]
  field_simp; ring

omit [DecidableEq r] in
theorem hasDerivAt_eval (B : Matrix r r ℂ[X]) (z : ℂ) : HasDerivAt (fun z => B.map (eval z)) ((B.map derivative).map (eval z)) z :=
  hasDerivAt_iff.2 fun a b => (B a b).hasDerivAt z

variable (S M Y) in
def periods : Submodule ℂ ((ℂ → Matrix r r ℂ) × Cochain P (Matrix r r ℂ)) where
  carrier := {p | ∃ Z : Chart P → ℂ → Matrix r r ℂ,
    (∀ i : Chart P, ∀ z ∈ i.set, HasDerivAt (Z i) (form S.q S.A z * Z i z + p.1 z * Y i z) z) ∧
      ∀ ⦃i j : Chart P⦄ ⦃z⦄, z ∈ i.set → z ∈ j.set → Z i z = Z j z * (M i j)ᵀ + Y j z * (p.2 i j)ᵀ}
  zero_mem' := ⟨fun _ _ => 0, fun i z _ => (hasDerivAt_const z (0 : Matrix r r ℂ)).congr_deriv (by simp), by simp⟩
  add_mem' := by
    rintro p q ⟨Z, h, g⟩ ⟨Z', h', g'⟩
    refine ⟨Z + Z', fun i z hz => ((h i z hz).add (h' i z hz)).congr_deriv ?_, fun i j z hi hj => ?_⟩
    · simp [mul_add, add_mul]; abel
    · simp [g hi hj, g' hi hj, mul_add, add_mul]; abel
  smul_mem' := by
    rintro c p ⟨Z, h, g⟩
    exact ⟨c • Z, fun i z hz => ((h i z hz).const_smul c).congr_deriv (by simp), fun i j z hi hj => by simp [g hi hj]⟩

theorem hasPeriods_iff {m : ℕ} {B} : HasPeriods (raise S m) M Y B v ↔ (form (S.q ^ (m + 1)) B, v) ∈ periods S M Y := by
  refine exists_congr fun Z => and_congr_left' <| forall₃_congr fun i z _ => ?_
  have := form_raise S.q S.A 0 m
  simp only [zero_add, pow_one] at this
  rw [hasDerivAt_iff, ← this]
  simp [raise, Sys.scale, form_apply, pow_succ, mul_add]

variable (M) in
def coboundaries : Submodule ℂ (Cochain P (Matrix r r ℂ)) where
  carrier := {v | ∃ x : Chart P → Matrix r r ℂ, ∀ i j : Chart P, (i.set ∩ j.set).Nonempty → v i j = x i * M i j - M i j * x j}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro p q ⟨x, h⟩ ⟨y, g⟩
    exact ⟨x + y, fun i j n => by simp [h i j n, g i j n, mul_add, add_mul]; abel⟩
  smul_mem' := by
    rintro c p ⟨x, h⟩
    exact ⟨c • x, fun i j n => by simp [h i j n, smul_sub]⟩

variable (h : S.Frames M Y)
include h

theorem hasDerivAt_frame (hz : z ∈ i.set) : HasDerivAt (Y i) (form S.q S.A z * Y i z) z :=
  hasDerivAt_iff.2 fun a b => by simpa [form_apply] using h.deriv i z hz a b

theorem isUnit_det (hz : z ∈ i.set) : IsUnit (Y i z).det := (isUnit_iff_isUnit_det _).1 (h.unit i z hz)

theorem frame_eq (hi : z ∈ i.set) (hj : z ∈ j.set) : Y i z = Y j z * (M i j)ᵀ := by
  ext a b
  simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using congrFun (h.glued a hi hj) b

theorem hasDerivAt_inv (hz : z ∈ i.set) : HasDerivAt (fun z => (Y i z)⁻¹) (-((Y i z)⁻¹ * form S.q S.A z)) z := by
  have := (hasFDerivAt_ringInverse (𝕜 := ℂ) (h.unit i z hz).unit).comp_hasDerivAt z (hasDerivAt_frame h hz)
  refine (this.congr_of_eventuallyEq (.of_forall fun _ => nonsing_inv_eq_ringInverse _)).congr_deriv ?_
  change -((h.unit i z hz).unit⁻¹.val * (form S.q S.A z * Y i z) * (h.unit i z hz).unit⁻¹.val) = _
  simp [mul_assoc, mul_nonsing_inv _ (isUnit_det h hz)]

theorem exists_const {s : Set ℂ} (ho : IsOpen s) (hc : Convex ℝ s) (hs : s ⊆ i.set)
    (hw : ∀ z ∈ s, HasDerivAt w (form S.q S.A z * w z) z) : ∃ C, ∀ z ∈ s, w z = Y i z * C := by
  have d (z) (hz : z ∈ s) := ((hasDerivAt_inv h (hs hz)).mul (hw z hz)).congr_deriv (g' := 0) (by simp [mul_assoc])
  obtain ⟨C, hC⟩ := ho.exists_is_const_of_deriv_eq_zero hc.isPreconnected
    (fun z hz => (d z hz).differentiableAt.differentiableWithinAt) fun z hz => (d z hz).deriv
  exact ⟨C, fun z hz => by rw [← hC z hz]; exact (mul_nonsing_inv_cancel_left _ _ (isUnit_det h (hs hz))).symm⟩

theorem eval_ne_zero (hz : z ∈ i.set) : S.q.eval z ≠ 0 := by
  simpa using h.regular z fun m => by simpa using hz ⟨z, m⟩

theorem exists_mem_periods (m : ℕ) (B : Matrix r r ℂ[X]) : ∃ v, (form (S.q ^ m) B, v) ∈ periods S M Y := by
  have (i : Chart P) : ∃ Z : ℂ → Matrix r r ℂ, ∀ z ∈ i.set, HasDerivAt Z (form S.q S.A z * Z z + form (S.q ^ m) B z * Y i z) z := by
    obtain ⟨X, hX⟩ := i.convex.exists_forall_hasDerivWithinAt (f := fun z => (Y i z)⁻¹ * (form (S.q ^ m) B z * Y i z)) fun z hz =>
      ((hasDerivAt_inv h hz).mul (((((S.q ^ m).hasDerivAt z).inv (by simp [eval_ne_zero h hz])).smul
        (hasDerivAt_eval B z)).mul (hasDerivAt_frame h hz))).differentiableAt.differentiableWithinAt
    refine ⟨Y i * X, fun z hz => ((hasDerivAt_frame h hz).mul ((hX z hz).hasDerivAt (i.isOpen.mem_nhds hz))).congr_deriv ?_⟩
    rw [mul_nonsing_inv_cancel_left _ _ (isUnit_det h hz), mul_assoc]; rfl
  choose Z hZ using this
  choose C hC using fun i j : Chart P => exists_const h (w := fun z => Z i z - Z j z * (M i j)ᵀ) (i.isOpen.inter j.isOpen)
    (i.convex.inter j.convex) Set.inter_subset_right fun z hz => ((hZ i z hz.1).sub ((hZ j z hz.2).mul_const _)).congr_deriv
      (by rw [frame_eq h hz.1 hz.2]; noncomm_ring)
  exact ⟨fun i j => (C i j)ᵀ, Z, hZ, fun i j z hi hj => by simp [← hC i j z ⟨hi, hj⟩]⟩

theorem mem_coboundaries (hv : (w, v) ∈ periods S M Y) (f : Matrix r r ℂ[X]) {g : ℂ[X]} (hg : g ≠ 0)
    (hw : ∀ z, S.q.eval z ≠ 0 → g.eval z ≠ 0 →
      HasDerivAt (form g f) (w z + form S.q S.A z * form g f z - form g f z * form S.q S.A z) z) : v ∈ coboundaries M := by
  obtain ⟨Z, hZ, glue⟩ := hv
  have point {s : Set ℂ} (ho : IsOpen s) (hs : s.Nonempty) : ∃ z ∈ s, g.eval z ≠ 0 :=
    ((infinite_of_mem_nhds _ (ho.mem_nhds hs.some_mem)).sdiff (finite_setOfPred_isRoot hg)).nonempty
  have (i : Chart P) : ∃ C, ∀ z ∈ i.set, g.eval z ≠ 0 → Z i z = form g f z * Y i z + Y i z * C := by
    rcases i.set.eq_empty_or_nonempty with e | e
    · simp [e]
    obtain ⟨a, ha⟩ := point i.isOpen e
    obtain ⟨ε, hε, sub⟩ := Metric.isOpen_iff.1 (i.isOpen.inter (isOpen_ne.preimage g.differentiable.continuous)) a ha
    obtain ⟨C, hC⟩ := exists_const h (w := fun z => Z i z - form g f z * Y i z) isOpen_ball (convex_ball a ε) (fun z hz => (sub hz).1)
      fun z hz => ((hZ i z (sub hz).1).sub ((hw z (eval_ne_zero h (sub hz).1) (sub hz).2).mul (hasDerivAt_frame h (sub hz).1))).congr_deriv
        (by dsimp only; noncomm_ring)
    have key {z} (hz : g.eval z ≠ 0) : Z i z = form g f z * Y i z + Y i z * C ↔ g.eval z • (Z i z - Y i z * C) = f.map (eval z) * Y i z := by
      rw [← sub_eq_iff_eq_add, form_apply, smul_mul_assoc, eq_inv_smul_iff₀ hz]
    have d₁ : DifferentiableOn ℂ (fun z => g.eval z • (Z i z - Y i z * C)) i.set := fun z hz =>
      ((g.hasDerivAt z).smul ((hZ i z hz).sub ((hasDerivAt_frame h hz).mul_const C))).differentiableAt.differentiableWithinAt
    have d₂ : DifferentiableOn ℂ (fun z => f.map (eval z) * Y i z) i.set := fun z hz =>
      ((hasDerivAt_eval f z).mul (hasDerivAt_frame h hz)).differentiableAt.differentiableWithinAt
    refine ⟨C, fun z hz n => (key n).2 <| (d₁.analyticOnNhd i.isOpen).eqOn_of_preconnected_of_eventuallyEq
      (d₂.analyticOnNhd i.isOpen) i.convex.isPreconnected ha.1 ?_ hz⟩
    filter_upwards [ball_mem_nhds a hε] with z hz
    exact (key (sub hz).2).1 (sub_eq_iff_eq_add'.1 (hC z hz))
  choose C hC using this
  refine ⟨fun i => (C i)ᵀ, fun i j n => ?_⟩
  obtain ⟨z, ⟨hi, hj⟩, hz⟩ := point (i.isOpen.inter j.isOpen) n
  have := glue hi hj
  rw [hC i z hi hz, hC j z hj hz, frame_eq h hi hj, ← sub_eq_iff_eq_add'] at this
  refine transpose_injective ((h.unit j z hj).mul_left_cancel (this.symm.trans ?_))
  simp only [transpose_sub, transpose_mul, transpose_transpose]
  noncomm_ring

theorem sub_mem_coboundaries {v'} (hv : (w, v) ∈ periods S M Y) (hv' : (w, v') ∈ periods S M Y) : v - v' ∈ coboundaries M :=
  mem_coboundaries h (w := 0) (by simpa using (periods S M Y).sub_mem hv hv') 0 one_ne_zero fun z _ _ =>
    hasDerivAt_iff.2 fun a b => by simpa using hasDerivAt_const z (0 : ℂ)

end PCurvatureTheory.Monodromy.Periods
