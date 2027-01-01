import ExactKreiss.Base
import ExactKreiss.Circle
import ExactKreiss.Fourier
import ExactKreiss.Variation
import ExactKreiss.ResolventSampling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 4: From Resolvent Samples to All Powers (Main Upper Bound Theorem)

Proves:
1. `HasSamplingBound`: abstract `ℓ^q` resolvent sampling bound (5).
2. `deriv_sum_bound_of_sampling` (equation (7)):
   `∑ θ ∈ E, s^2 * ‖⟪y, (resolvent T ((1 + s) u_θ)^2) x⟫_ℂ‖ ≤ B^2 * (E.card : ℝ)^γ`.
3. `value_sum_bound_of_sampling` (equation (8)):
   `∑ θ ∈ E, s * ‖⟪y, resolvent T ((1 + s) u_θ) x⟫_ℂ‖ ≤ (4 / γ + 2 * π * K) * B^2 * (E.card : ℝ)^γ`.
4. `power_bound_of_sampling`: all-arcs bound `‖T ^ n‖ ≤ 14 * Real.exp 1 * B^2 * (n + 1)^γ`
   from any `HasSamplingBound` at `q > 2` (used both for the infinite-dimensional upper bound
   and for Corollary 4's sharp critical sampling exponent!).
5. `upper_bound_minimal_poly` (equation (2)), `upper_bound_power_index`, and
   `upper_bound_fin_dim` (upper half of equation (1)).
-/

noncomputable section

namespace ExactKreiss

open Real Complex Finset MeasureTheory intervalIntegral
open scoped InnerProductSpace Classical

section SamplingConsequences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Abstract uniform `ℓ^q` resolvent sampling bound (equation (5)). -/
def HasSamplingBound (T : H →L[ℂ] H) (q B : ℝ) : Prop :=
  ∀ (s : ℝ), 0 < s → s ≤ 1 →
    ∀ (E : Finset Real.Angle), IsSeparated s E →
    ∀ (x : H),
      (∑ θ ∈ E, ‖(s : ℂ) • resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) x‖ ^ q) ^ (1 / q) ≤
        B * ‖x‖

/-- Proposition 3 supplies `HasSamplingBound` for both `T` and `adjoint T`. -/
theorem hasSamplingBound_of_kreiss {T : H →L[ℂ] H} {K γ : ℝ} (hK1 : 1 < K)
    (hT : HasKreissBound T K) (hγ_lo : bVal K < γ) (hγ_hi : γ < 1) :
    let Δ := γ - bVal K
    let q := 2 / (1 - γ)
    HasSamplingBound T q (C_prop3 K * Δ ^ (-1 - 1 / q)) := by
  intro Δ q s hs _ E hsep x
  have h1 := resolvent_sampling_bound hK1 hT hγ_lo hγ_hi hs
    (θ := fun a : {θ // θ ∈ E} => a.val) (fun a b h => Subtype.ext h)
    (fun a b h => hsep a.val a.property b.val b.property (fun heq => h (Subtype.ext heq))) x
  dsimp only at h1
  rwa [Finset.sum_coe_sort E (fun θ => ‖(s : ℂ) • resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) x‖ ^ q)] at h1

/-- Hölder consequence: for `q > 2`, `γ = 1 - 2 / q`, and `a : α → ℝ` nonnegative,
`(∑ i ∈ S, a i ^ 2) ^ (1 / 2) ≤ (∑ i ∈ S, a i ^ q) ^ (1 / q) * (S.card : ℝ) ^ (γ / 2)`. -/
private theorem l2_le_lq_mul_card {α : Type*} {S : Finset α} {q : ℝ} (hq : 2 < q)
    (a : α → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) :
    (∑ i ∈ S, a i ^ 2) ^ (1 / 2 : ℝ) ≤
      (∑ i ∈ S, a i ^ q) ^ (1 / q) * (S.card : ℝ) ^ ((1 - 2 / q) / 2) := by
  have hq0 : 0 < q := by linarith
  set r : ℝ := q / 2
  set r' : ℝ := q / (q - 2)
  have hr1 : 1 < r := by dsimp [r]; rw [one_lt_div two_pos]; linarith
  have hconj : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    dsimp [r, r']; field_simp [show q - 2 ≠ 0 by linarith]; ring
  have hhold := Real.inner_le_Lp_mul_Lq S (fun i => a i ^ 2) (fun _ => (1 : ℝ)) hconj
  have hlhs : ∑ i ∈ S, a i ^ 2 * 1 = ∑ i ∈ S, a i ^ 2 := by simp
  rw [hlhs] at hhold
  have hr1_eq : (∑ i ∈ S, |a i ^ 2| ^ r) ^ (1 / r) = (∑ i ∈ S, a i ^ q) ^ (2 / q) := by
    have hsum : ∑ i ∈ S, |a i ^ 2| ^ r = ∑ i ∈ S, a i ^ q := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast (a i) 2, ← Real.rpow_mul (ha i hi)]
      congr 1; dsimp [r]; push_cast; ring
    rw [hsum]; congr 1; dsimp [r]; field_simp
  have hr2_eq : (∑ _i ∈ S, |(1 : ℝ)| ^ r') ^ (1 / r') = (S.card : ℝ) ^ (1 - 2 / q) := by
    simp only [abs_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; dsimp [r']; field_simp [hq0.ne', show q - 2 ≠ 0 by linarith]
  rw [hr1_eq, hr2_eq] at hhold
  have hsqrt := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => sq_nonneg (a i)) hhold (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) q) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) q),
    ← Real.rpow_mul (Nat.cast_nonneg _)] at hsqrt
  refine hsqrt.trans_eq ?_
  congr 1
  · congr 1; field_simp
  · congr 1; ring

/-- Equation (7): from `HasSamplingBound` for `T` and `adjoint T` at `q > 2` (`γ = 1 - 2 / q`),
for any `0 < s ≤ 1`, `s`-separated `E`, and `‖x‖ ≤ 1`, `‖y‖ ≤ 1`:
`∑ θ ∈ E, s^2 * ‖⟪y, (resolvent T ((1 + s) u_θ)^2) x⟫_ℂ‖ ≤ B^2 * (E.card : ℝ)^γ`. -/
theorem deriv_sum_bound_of_sampling {T : H →L[ℂ] H} {K q B : ℝ}
    (hT : HasKreissBound T K) (hq : 2 < q) (hB : 0 ≤ B)
    (hSamp : HasSamplingBound T q B) (hSampAdj : HasSamplingBound (ContinuousLinearMap.adjoint T) q B)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {E : Finset Real.Angle} (hsep : IsSeparated s E)
    {x y : H} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∑ θ ∈ E, s ^ 2 * ‖⟪y, (resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ ≤
      B ^ 2 * (E.card : ℝ) ^ (1 - 2 / q) := by
  let a : Real.Angle → ℝ := fun θ =>
    ‖(s : ℂ) • resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) x‖
  let b : Real.Angle → ℝ := fun θ =>
    ‖(s : ℂ) • resolvent (ContinuousLinearMap.adjoint T) (((1 + s : ℝ) : ℂ) * unitVec (-θ)) y‖
  have hpt : ∀ θ ∈ E,
      s ^ 2 * ‖⟪y, (resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ ≤ a θ * b θ := by
    intro θ _
    set z : ℂ := ((1 + s : ℝ) : ℂ) * unitVec θ
    have hz_norm : ‖z‖ = 1 + s := by
      dsimp [z]; rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_unitVec, mul_one]
    have hzc : starRingEnd ℂ z = ((1 + s : ℝ) : ℂ) * unitVec (-θ) := by
      dsimp [z]; rw [map_mul, Complex.conj_ofReal, unitVec_conj]
    have hmem : starRingEnd ℂ (starRingEnd ℂ z) ∈ resolventSet ℂ T := by
      rw [starRingEnd_self_apply]
      exact hT.mem_resolventSet (by rw [hz_norm]; linarith)
    have hadj := (resolvent_adjoint hmem).2
    rw [starRingEnd_self_apply] at hadj
    rw [pow_two (resolvent T z)]
    have hsq : ((resolvent T z * resolvent T z) x) = resolvent T z (resolvent T z x) := rfl
    rw [hsq, ← ContinuousLinearMap.adjoint_inner_left, ← hadj, hzc]
    have hcs := @norm_inner_le_norm ℂ H _ _ _
      (resolvent (ContinuousLinearMap.adjoint T) (((1 + s : ℝ) : ℂ) * unitVec (-θ)) y)
      (resolvent T z x)
    dsimp [a, b]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith [norm_nonneg (resolvent T z x),
      norm_nonneg (resolvent (ContinuousLinearMap.adjoint T) (((1 + s : ℝ) : ℂ) * unitVec (-θ)) y)]
  have hcs_sum := Real.inner_le_Lp_mul_Lq E a b Real.HolderConjugate.two_two
  have ha_nn : ∀ θ, 0 ≤ a θ := fun _ => norm_nonneg _
  have hb_nn : ∀ θ, 0 ≤ b θ := fun _ => norm_nonneg _
  have h2_eq : ∀ f : Real.Angle → ℝ, (∀ θ, 0 ≤ f θ) →
      (∑ x ∈ E, |f x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = (∑ x ∈ E, f x ^ 2) ^ (1 / (2 : ℝ)) := by
    intro f hf; congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [abs_of_nonneg (hf x), Real.rpow_two]
  rw [h2_eq a ha_nn, h2_eq b hb_nn] at hcs_sum
  have ha_l2 := l2_le_lq_mul_card (S := E) hq a (fun _ _ => norm_nonneg _)
  have hb_l2 := l2_le_lq_mul_card (S := E) hq b (fun _ _ => norm_nonneg _)
  have ha_lq : (∑ θ ∈ E, a θ ^ q) ^ (1 / q) ≤ B :=
    (hSamp s hs hs1 E hsep x).trans (by nlinarith)
  have hb_lq : (∑ θ ∈ E, b θ ^ q) ^ (1 / q) ≤ B := by
    let Eneg : Finset Real.Angle := E.image (fun θ => -θ)
    have hEneg_sep : IsSeparated s Eneg := by
      intro φ₁ h₁ φ₂ h₂ hne
      obtain ⟨θ₁, hθ₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨θ₂, hθ₂, rfl⟩ := Finset.mem_image.mp h₂
      have heq : angDist (-θ₁) (-θ₂) = angDist θ₁ θ₂ := by
        unfold angDist; rw [show -θ₁ - -θ₂ = -(θ₁ - θ₂) by abel, Real.Angle.abs_toReal_neg]
      rw [heq]
      exact hsep θ₁ hθ₁ θ₂ hθ₂ (fun h => hne (by rw [h]))
    have hsum_neg : ∑ θ ∈ E, b θ ^ q =
        ∑ φ ∈ Eneg, ‖(s : ℂ) • resolvent (ContinuousLinearMap.adjoint T) (((1 + s : ℝ) : ℂ) * unitVec φ) y‖ ^ q := by
      dsimp [Eneg, b]
      symm
      exact Finset.sum_image fun _ _ _ _ h => neg_inj.mp h
    rw [hsum_neg]
    exact (hSampAdj s hs hs1 Eneg hEneg_sep y).trans (by nlinarith)
  have ha_bound : (∑ θ ∈ E, a θ ^ 2) ^ (1 / 2 : ℝ) ≤ B * (E.card : ℝ) ^ ((1 - 2 / q) / 2) :=
    ha_l2.trans (mul_le_mul_of_nonneg_right ha_lq (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hb_bound : (∑ θ ∈ E, b θ ^ 2) ^ (1 / 2 : ℝ) ≤ B * (E.card : ℝ) ^ ((1 - 2 / q) / 2) :=
    hb_l2.trans (mul_le_mul_of_nonneg_right hb_lq (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hcard_mul : (E.card : ℝ) ^ ((1 - 2 / q) / 2) * (E.card : ℝ) ^ ((1 - 2 / q) / 2) =
      (E.card : ℝ) ^ (1 - 2 / q) := by
    by_cases hE0 : E.card = 0
    · rw [hE0, Nat.cast_zero, Real.zero_rpow (by
        have : 0 < 1 - 2 / q := by rw [sub_pos, div_lt_one (by linarith)]; exact hq
        linarith), mul_zero, Real.zero_rpow (by
        have : 0 < 1 - 2 / q := by rw [sub_pos, div_lt_one (by linarith)]; exact hq
        linarith)]
    · have hpos : (0 : ℝ) < E.card := by exact_mod_cast Nat.pos_of_ne_zero hE0
      rw [← Real.rpow_add hpos]; congr 1; ring
  calc
    ∑ θ ∈ E, s ^ 2 * ‖⟪y, (resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖
        ≤ ∑ θ ∈ E, a θ * b θ := Finset.sum_le_sum hpt
    _ ≤ (∑ θ ∈ E, a θ ^ 2) ^ (1 / 2 : ℝ) * (∑ θ ∈ E, b θ ^ 2) ^ (1 / 2 : ℝ) := hcs_sum
    _ ≤ (B * (E.card : ℝ) ^ ((1 - 2 / q) / 2)) * (B * (E.card : ℝ) ^ ((1 - 2 / q) / 2)) :=
          mul_le_mul ha_bound hb_bound
            (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) (by positivity)
    _ = B ^ 2 * ((E.card : ℝ) ^ ((1 - 2 / q) / 2) * (E.card : ℝ) ^ ((1 - 2 / q) / 2)) := by ring
    _ = B ^ 2 * (E.card : ℝ) ^ (1 - 2 / q) := by rw [hcard_mul]

/-- Concavity / Hölder sum bound for `γ ∈ (0, 1)`:
`∑ c : Fin h, (a c) ^ γ ≤ (h : ℝ) ^ (1 - γ) * (∑ c : Fin h, a c) ^ γ`. -/
private theorem sum_rpow_le_card_mul {h : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (a : Fin h → ℝ) (ha : ∀ c, 0 ≤ a c) :
    ∑ c : Fin h, a c ^ γ ≤ (h : ℝ) ^ (1 - γ) * (∑ c : Fin h, a c) ^ γ := by
  set p := 1 / γ
  set q := 1 / (1 - γ)
  have hp1 : 1 < p := by dsimp [p]; rw [one_lt_div hγ0]; exact hγ1
  have hconj : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp [p, q]; field_simp [hγ0.ne', show 1 - γ ≠ 0 by linarith]; ring
  have hhold := Real.inner_le_Lp_mul_Lq Finset.univ (fun c : Fin h => a c ^ γ) (fun _ => (1 : ℝ)) hconj
  have hlhs : ∑ c : Fin h, a c ^ γ * 1 = ∑ c : Fin h, a c ^ γ := by simp
  rw [hlhs] at hhold
  have h1 : (∑ c : Fin h, |a c ^ γ| ^ p) ^ (1 / p) = (∑ c : Fin h, a c) ^ γ := by
    have hsum : ∑ c : Fin h, |a c ^ γ| ^ p = ∑ c : Fin h, a c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (ha c) γ), ← Real.rpow_mul (ha c)]
      dsimp [p]; rw [mul_one_div_cancel hγ0.ne', Real.rpow_one]
    rw [hsum]; congr 1; dsimp [p]; field_simp
  have h2 : (∑ _c : Fin h, |(1 : ℝ)| ^ q) ^ (1 / q) = (h : ℝ) ^ (1 - γ) := by
    simp only [abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    congr 1; dsimp [q]; field_simp
  rw [h1, h2, mul_comm] at hhold
  exact hhold

/-- Equation (8): radial integration from `1 + s` to `2` bounds endpoint values
`∑ θ ∈ E, s * ‖⟪y, resolvent T ((1 + s) u_θ) x⟫_ℂ‖ ≤ (4 / γ + 2 * π * K) * B^2 * (E.card : ℝ)^γ`. -/
theorem value_sum_bound_of_sampling {T : H →L[ℂ] H} {K q B : ℝ}
    (hK0 : 0 ≤ K) (hT : HasKreissBound T K) (hq : 2 < q) (hB1 : 1 ≤ B)
    (hSamp : HasSamplingBound T q B) (hSampAdj : HasSamplingBound (ContinuousLinearMap.adjoint T) q B)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    {E : Finset Real.Angle} (hsep : IsSeparated s E)
    {x y : H} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    let γ := 1 - 2 / q
    ∑ θ ∈ E, s * ‖⟪y, resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) x⟫_ℂ‖ ≤
      (4 / γ + 2 * π * K) * B ^ 2 * (E.card : ℝ) ^ γ := by
  intro γ
  have hq0 : 0 < q := by linarith
  have hγ0 : 0 < γ := by dsimp [γ]; rw [sub_pos, div_lt_one hq0]; exact hq
  have hγ1 : γ < 1 := by
    have h2q : 0 < 2 / q := by positivity
    dsimp [γ]; linarith
  have hB0 : 0 ≤ B := by linarith
  by_cases hE_empty : E = ∅
  · subst hE_empty; simp; positivity
  have hE_ne : E.Nonempty := Finset.ne_empty_iff_nonempty.mp hE_empty
  have hE_card1 : (1 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hE_ne
  -- Radial FTC for each `θ ∈ E`
  have hradial : ∀ θ ∈ E,
      ‖⟪y, resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) x⟫_ℂ‖ ≤
        K + ∫ r in s..1, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ := by
    intro θ _
    let u : ℂ := unitVec θ
    let F : ℝ → ℂ := fun r => ⟪y, resolvent T (((1 + r : ℝ) : ℂ) * u) x⟫_ℂ
    let F' : ℝ → ℂ := fun r => -u * ⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * u) ^ 2) x⟫_ℂ
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (InnerProductSpace.toDual ℂ H y).comp (ContinuousLinearMap.apply ℂ H x)
    have hF_deriv : ∀ r ∈ Set.uIcc s 1, HasDerivAt F (F' r) r := by
      intro r hr
      rw [Set.uIcc_of_le hs1] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hs hr.1
      have hnorm : 1 < ‖((1 + r : ℝ) : ℂ) * u‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_unitVec, mul_one]; linarith
      have hmem : ((1 + r : ℝ) : ℂ) * u ∈ resolventSet ℂ T := hT.mem_resolventSet hnorm
      have hz_d : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ) * u) u r := by
        have h1 : HasDerivAt (fun t : ℝ => ((1 + t : ℝ) : ℂ)) 1 r := by
          have := (Complex.ofRealCLM.hasDerivAt (x := r)).const_add (1 : ℂ)
          simpa [Complex.ofReal_add, Complex.ofReal_one] using this
        simpa using h1.mul_const u
      have hres_d : HasDerivAt (fun w : ℂ => L (resolvent T w))
          (L (-(resolvent T (((1 + r : ℝ) : ℂ) * u) ^ 2))) (((1 + r : ℝ) : ℂ) * u) :=
        L.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_resolvent_const_left hmem)
      have hcomp := hres_d.scomp r hz_d
      refine hcomp.congr_deriv ?_
      rw [map_neg, smul_eq_mul]
      change u * -⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * u) ^ 2) x⟫_ℂ = F' r
      dsimp [F']; ring
    have hF'_cont : ContinuousOn F' (Set.Icc s 1) := by
      have hz_cont : Continuous (fun r : ℝ => ((1 + r : ℝ) : ℂ) * u) :=
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const
      have hres_cont : ContinuousOn (fun r : ℝ => resolvent T (((1 + r : ℝ) : ℂ) * u)) (Set.Icc s 1) := by
        intro r hr
        have hr0 : 0 < r := lt_of_lt_of_le hs hr.1
        have hnorm : 1 < ‖((1 + r : ℝ) : ℂ) * u‖ := by
          rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_unitVec, mul_one]; linarith
        have hmem := hT.mem_resolventSet hnorm
        have hc : ContinuousAt (fun w : ℂ => resolvent T w) (((1 + r : ℝ) : ℂ) * u) :=
          (hasDerivAt_resolvent_const_left hmem).continuousAt
        exact (ContinuousAt.comp (g := fun w : ℂ => resolvent T w)
          (f := fun t : ℝ => ((1 + t : ℝ) : ℂ) * u) hc hz_cont.continuousAt).continuousWithinAt
      have hres2_app : ContinuousOn (fun r : ℝ => (resolvent T (((1 + r : ℝ) : ℂ) * u) ^ 2) x) (Set.Icc s 1) := by
        have h1 : ContinuousOn (fun r : ℝ => resolvent T (((1 + r : ℝ) : ℂ) * u) x) (Set.Icc s 1) :=
          hres_cont.clm_apply continuousOn_const
        have h2 : ContinuousOn (fun r : ℝ => resolvent T (((1 + r : ℝ) : ℂ) * u)
            (resolvent T (((1 + r : ℝ) : ℂ) * u) x)) (Set.Icc s 1) :=
          hres_cont.clm_apply h1
        exact h2.congr fun r _ => by rw [pow_two]; rfl
      exact continuousOn_const.mul ((continuousOn_const (c := y)).inner (𝕜 := ℂ) hres2_app)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hF'_cont.intervalIntegrable_of_Icc hs1)
    have hFs_eq : F s = F 1 - ∫ r in s..1, F' r := by rw [hftc]; ring
    have hF1_le : ‖F 1‖ ≤ K := by
      have h2norm : ‖((1 + 1 : ℝ) : ℂ) * u‖ = 2 := by
        rw [norm_mul, Complex.norm_of_nonneg (by norm_num), norm_unitVec]; norm_num
      have hres := hT.norm_resolvent_le (by rw [h2norm]; norm_num)
      rw [h2norm, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hres
      dsimp [F]
      calc
        ‖⟪y, resolvent T (((1 + 1 : ℝ) : ℂ) * u) x⟫_ℂ‖
            ≤ ‖y‖ * ‖resolvent T (((1 + 1 : ℝ) : ℂ) * u) x‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖resolvent T (((1 + 1 : ℝ) : ℂ) * u)‖ * ‖x‖) :=
              mul_le_mul hy (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (K * 1) := by gcongr
        _ = K := by ring
    have hint_le : ‖∫ r in s..1, F' r‖ ≤
        ∫ r in s..1, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * u) ^ 2) x⟫_ℂ‖ := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hs1 (f := F')
      refine h1.trans_eq ?_
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp [F']
      rw [norm_mul, norm_neg, norm_unitVec, one_mul]
    calc
      ‖F s‖ = ‖F 1 - ∫ r in s..1, F' r‖ := by rw [hFs_eq]
      _ ≤ ‖F 1‖ + ‖∫ r in s..1, F' r‖ := norm_sub_le _ _
      _ ≤ K + ∫ r in s..1, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * u) ^ 2) x⟫_ℂ‖ :=
            add_le_add hF1_le hint_le
  -- Continuity of each integrand on `[s, 1]`
  have hint_each : ∀ θ ∈ E, IntervalIntegrable
      (fun r : ℝ => ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖) volume s 1 := by
    intro θ _
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (InnerProductSpace.toDual ℂ H y).comp (ContinuousLinearMap.apply ℂ H x)
    have hz_cont : Continuous (fun r : ℝ => ((1 + r : ℝ) : ℂ) * unitVec θ) :=
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const
    have hres_cont : ContinuousOn (fun r : ℝ => resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ)) (Set.Icc s 1) := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hs hr.1
      have hnorm : 1 < ‖((1 + r : ℝ) : ℂ) * unitVec θ‖ := by
        rw [norm_mul, Complex.norm_of_nonneg (by linarith), norm_unitVec, mul_one]; linarith
      have hc : ContinuousAt (fun w : ℂ => resolvent T w) (((1 + r : ℝ) : ℂ) * unitVec θ) :=
        (hasDerivAt_resolvent_const_left (hT.mem_resolventSet hnorm)).continuousAt
      exact (ContinuousAt.comp (g := fun w : ℂ => resolvent T w)
        (f := fun t : ℝ => ((1 + t : ℝ) : ℂ) * unitVec θ) hc hz_cont.continuousAt).continuousWithinAt
    have hres2_app : ContinuousOn (fun r : ℝ => (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x) (Set.Icc s 1) := by
      have h1 : ContinuousOn (fun r : ℝ => resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) x) (Set.Icc s 1) :=
        hres_cont.clm_apply continuousOn_const
      have h2 : ContinuousOn (fun r : ℝ => resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ)
          (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) x)) (Set.Icc s 1) :=
        hres_cont.clm_apply h1
      exact h2.congr fun r _ => by rw [pow_two]; rfl
    exact (((continuousOn_const (c := y)).inner (𝕜 := ℂ) hres2_app).norm).intervalIntegrable_of_Icc hs1
  -- Pointwise integrand bound at `r ∈ [s, 1]` via cyclic coloring + (7)
  have hintegrand : ∀ r ∈ Set.Icc s 1,
      s * ∑ θ ∈ E, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ ≤
        B ^ 2 * (E.card : ℝ) ^ γ * (4 ^ (1 - γ) * s ^ γ * r ^ (-1 - γ)) := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hs hr.1
    obtain ⟨h, C, hh1, _, hh_le, hC_sep, hC_disj, hC_cov⟩ :=
      separated_cyclic_coloring hs hr.1 hsep hE_ne
    have hpart_sum : ∀ f : Real.Angle → ℝ, ∑ θ ∈ E, f θ = ∑ c : Fin h, ∑ θ ∈ C c, f θ := by
      intro f
      have hbi : Finset.biUnion Finset.univ C = E := by
        ext θ; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; exact (hC_cov θ).symm
      rw [← hbi, Finset.sum_biUnion (fun c₁ _ c₂ _ hne => hC_disj c₁ c₂ hne)]
    have hcard_sum : ∑ c : Fin h, ((C c).card : ℝ) = (E.card : ℝ) := by
      have h := hpart_sum (fun _ => (1 : ℝ))
      simpa using h.symm
    have hr2_sum : ∑ θ ∈ E, r ^ 2 * ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ ≤
        B ^ 2 * (4 * r / s) ^ (1 - γ) * (E.card : ℝ) ^ γ := by
      rw [hpart_sum]
      calc
        ∑ c : Fin h, ∑ θ ∈ C c, r ^ 2 * ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖
            ≤ ∑ c : Fin h, B ^ 2 * ((C c).card : ℝ) ^ γ :=
              Finset.sum_le_sum fun c _ =>
                deriv_sum_bound_of_sampling hT hq hB0 hSamp hSampAdj hr_pos hr.2 (hC_sep c) hx hy
        _ = B ^ 2 * ∑ c : Fin h, ((C c).card : ℝ) ^ γ := (Finset.mul_sum _ _ _).symm
        _ ≤ B ^ 2 * ((h : ℝ) ^ (1 - γ) * (∑ c : Fin h, ((C c).card : ℝ)) ^ γ) :=
              mul_le_mul_of_nonneg_left (sum_rpow_le_card_mul hγ0 hγ1 _ (fun _ => Nat.cast_nonneg _)) (sq_nonneg B)
        _ = B ^ 2 * (h : ℝ) ^ (1 - γ) * (E.card : ℝ) ^ γ := by rw [hcard_sum]; ring
        _ ≤ B ^ 2 * (4 * r / s) ^ (1 - γ) * (E.card : ℝ) ^ γ := by gcongr
    have hrew : s * ∑ θ ∈ E, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ =
        (s / r ^ 2) * ∑ θ ∈ E, r ^ 2 * ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ := by
      rw [← Finset.mul_sum]; field_simp [hr_pos.ne']
    rw [hrew]
    have hpow_alg : (s / r ^ 2) * (4 * r / s) ^ (1 - γ) = 4 ^ (1 - γ) * s ^ γ * r ^ (-1 - γ) := by
      rw [Real.div_rpow (by positivity) hs.le, Real.mul_rpow (by norm_num) hr_pos.le]
      have hs_eq : s / s ^ (1 - γ) = s ^ γ := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hs _).ne', ← Real.rpow_add hs, add_sub_cancel,
          Real.rpow_one]
      have hr_eq : r ^ (1 - γ) / r ^ 2 = r ^ (-1 - γ) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr_pos]
        congr 1; push_cast; ring
      calc
        (s / r ^ 2) * (4 ^ (1 - γ) * r ^ (1 - γ) / s ^ (1 - γ))
            = 4 ^ (1 - γ) * (s / s ^ (1 - γ)) * (r ^ (1 - γ) / r ^ 2) := by ring
        _ = 4 ^ (1 - γ) * s ^ γ * r ^ (-1 - γ) := by rw [hs_eq, hr_eq]
    calc
      (s / r ^ 2) * ∑ θ ∈ E, r ^ 2 * ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖
          ≤ (s / r ^ 2) * (B ^ 2 * (4 * r / s) ^ (1 - γ) * (E.card : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left hr2_sum (by positivity)
      _ = B ^ 2 * (E.card : ℝ) ^ γ * ((s / r ^ 2) * (4 * r / s) ^ (1 - γ)) := by ring
      _ = B ^ 2 * (E.card : ℝ) ^ γ * (4 ^ (1 - γ) * s ^ γ * r ^ (-1 - γ)) := by rw [hpow_alg]
  -- Evaluate the integral of `r ^ (-1 - γ)` on `[s, 1]`
  have hint_rpow : ∫ r in s..1, r ^ (-1 - γ) ≤ s ^ (-γ) / γ := by
    have hmem : (0 : ℝ) ∉ Set.uIcc s 1 := by
      rw [Set.uIcc_of_le hs1]; rintro ⟨h1, _⟩; linarith
    have hne : -1 - γ ≠ -1 := by linarith
    rw [integral_rpow (Or.inr ⟨hne, hmem⟩)]
    have hexp : -1 - γ + 1 = -γ := by ring
    rw [hexp, Real.one_rpow]
    have hrew : (1 - s ^ (-γ)) / (-γ) = (s ^ (-γ) - 1) / γ := by
      field_simp [hγ0.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hγ0.le
  -- Bound the radial integral sum
  have hrad_total : s * ∑ θ ∈ E, ∫ r in s..1, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ ≤
      (4 / γ) * B ^ 2 * (E.card : ℝ) ^ γ := by
    have hind : ∀ F : Finset Real.Angle,
        (∀ θ ∈ F, IntervalIntegrable
          (fun r : ℝ => ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖) volume s 1) →
        IntervalIntegrable
          (fun r : ℝ => ∑ θ ∈ F, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖) volume s 1 ∧
        ∑ θ ∈ F, ∫ r in s..1, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ =
          ∫ r in s..1, ∑ θ ∈ F, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; simp [intervalIntegrable_const]
      | insert a F ha ih =>
        intro hF
        have ha_int := hF a (Finset.mem_insert_self a F)
        have hF_int : ∀ θ ∈ F, IntervalIntegrable
            (fun r : ℝ => ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖) volume s 1 :=
          fun θ hθ => hF θ (Finset.mem_insert_of_mem hθ)
        obtain ⟨hF_sum_int, hF_sum_eq⟩ := ih hF_int
        have hins_eq : (fun r : ℝ => ∑ θ ∈ insert a F, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖) =
            (fun r : ℝ => ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec a) ^ 2) x⟫_ℂ‖ +
              ∑ θ ∈ F, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖) :=
          funext fun r => Finset.sum_insert ha
        refine ⟨hins_eq ▸ ha_int.add hF_sum_int, ?_⟩
        rw [Finset.sum_insert ha, hF_sum_eq, ← intervalIntegral.integral_add ha_int hF_sum_int, hins_eq]
    obtain ⟨hE_sum_int, hsum_int⟩ := hind E hint_each
    rw [hsum_int, ← intervalIntegral.integral_const_mul]
    have hrpow_int : IntervalIntegrable (fun r : ℝ =>
        B ^ 2 * (E.card : ℝ) ^ γ * (4 ^ (1 - γ) * s ^ γ * r ^ (-1 - γ))) volume s 1 := by
      have hcont : ContinuousOn (fun r : ℝ => r ^ (-1 - γ)) (Set.Icc s 1) := by
        intro r hr
        exact (Real.continuousAt_rpow_const r (-1 - γ) (Or.inl (lt_of_lt_of_le hs hr.1).ne')).continuousWithinAt
      exact ((continuousOn_const.mul (continuousOn_const.mul hcont))).intervalIntegrable_of_Icc hs1
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hs1
      (hE_sum_int.const_mul s) hrpow_int hintegrand
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h4 : (4 : ℝ) ^ (1 - γ) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 4)
    have hss : s ^ γ * s ^ (-γ) = 1 := by rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
    calc
      B ^ 2 * (E.card : ℝ) ^ γ * (4 ^ (1 - γ) * s ^ γ * ∫ r in s..1, r ^ (-1 - γ))
          ≤ B ^ 2 * (E.card : ℝ) ^ γ * (4 ^ (1 - γ) * s ^ γ * (s ^ (-γ) / γ)) := by gcongr
      _ = B ^ 2 * (E.card : ℝ) ^ γ * (4 ^ (1 - γ) * (s ^ γ * s ^ (-γ)) / γ) := by ring
      _ = B ^ 2 * (E.card : ℝ) ^ γ * (4 ^ (1 - γ) / γ) := by rw [hss, mul_one]
      _ ≤ B ^ 2 * (E.card : ℝ) ^ γ * (4 / γ) := by gcongr
      _ = (4 / γ) * B ^ 2 * (E.card : ℝ) ^ γ := by ring
  -- Bound the endpoint sum `s * E.card * K ≤ 2 * π * K * B^2 * (E.card)^γ`
  have hsE_le : (E.card : ℝ) * s ≤ 2 * π := by
    by_cases h2 : 2 ≤ E.card
    · exact separated_card_mul_le hs hsep h2
    · have h1 : E.card = 1 := by have := Finset.card_pos.mpr hE_ne; omega
      rw [h1, Nat.cast_one, one_mul]
      linarith [Real.two_le_pi]
  have hend_total : (E.card : ℝ) * (s * K) ≤ (2 * π * K) * B ^ 2 * (E.card : ℝ) ^ γ := by
    have hB2 : 1 ≤ B ^ 2 := by nlinarith
    have hEγ : 1 ≤ (E.card : ℝ) ^ γ := Real.one_le_rpow hE_card1 hγ0.le
    calc
      (E.card : ℝ) * (s * K) = ((E.card : ℝ) * s) * K := by ring
      _ ≤ (2 * π) * K := mul_le_mul_of_nonneg_right hsE_le hK0
      _ = (2 * π * K) * 1 * 1 := by ring
      _ ≤ (2 * π * K) * B ^ 2 * (E.card : ℝ) ^ γ := by gcongr
  calc
    ∑ θ ∈ E, s * ‖⟪y, resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) x⟫_ℂ‖
        ≤ ∑ θ ∈ E, s * (K + ∫ r in s..1, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖) :=
          Finset.sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (hradial θ hθ) hs.le
    _ = (E.card : ℝ) * (s * K) +
          s * ∑ θ ∈ E, ∫ r in s..1, ‖⟪y, (resolvent T (((1 + r : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖ := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (2 * π * K) * B ^ 2 * (E.card : ℝ) ^ γ + (4 / γ) * B ^ 2 * (E.card : ℝ) ^ γ :=
          add_le_add hend_total hrad_total
    _ = (4 / γ + 2 * π * K) * B ^ 2 * (E.card : ℝ) ^ γ := by ring

/-- Recover operator norm bound on a Hilbert space from bilinear inner-product bounds. -/
private theorem opNorm_le_of_inner_bound {T : H →L[ℂ] H} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x y : H, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖⟪y, T x⟫_ℂ‖ ≤ M) :
    ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound T hM fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hu_def : u = ((‖x‖⁻¹ : ℝ) : ℂ) • x := rfl
    have hu : ‖u‖ ≤ 1 := by
      rw [hu_def, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hTu : ‖T u‖ ≤ M := by
      by_cases hTu0 : T u = 0
      · rw [hTu0, norm_zero]; exact hM
      · have hpos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu0
        set y : H := ((‖T u‖⁻¹ : ℝ) : ℂ) • T u
        have hy_def : y = ((‖T u‖⁻¹ : ℝ) : ℂ) • T u := rfl
        have hy : ‖y‖ ≤ 1 := by
          rw [hy_def, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
        have h1 := h u y hu hy
        have heq : ‖⟪y, T u⟫_ℂ‖ = ‖T u‖ := by
          rw [hy_def, inner_smul_left, Complex.conj_ofReal, norm_mul,
            Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le), inner_self_eq_norm_sq_to_K,
            norm_pow, RCLike.norm_ofReal, abs_of_nonneg hpos.le, sq]
          field_simp [hpos.ne']
        rwa [heq] at h1
    have hscale : ‖T u‖ = ‖x‖⁻¹ * ‖T x‖ := by
      rw [hu_def, T.map_smul, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    rw [hscale, inv_mul_le_iff₀ hx_pos] at hTu
    linarith

/-- **All-arcs power-index bound from `HasSamplingBound`:**
If `T` and `adjoint T` satisfy `HasSamplingBound` at `q > 2` with constant `B ≥ 0`, then for
EVERY `n : ℕ`, with `γ = 1 - 2 / q`:
`‖T ^ n‖ ≤ 28 * Real.exp 1 * B ^ 2 * ((n : ℝ) + 1) ^ γ`.
Used for BOTH the infinite-dimensional upper bound AND Corollary 4's critical exponent! -/
theorem power_bound_of_sampling {T : H →L[ℂ] H} {K q B : ℝ}
    (hT : HasKreissBound T K) (hq : 2 < q) (hB : 0 ≤ B)
    (hSamp : HasSamplingBound T q B) (hSampAdj : HasSamplingBound (ContinuousLinearMap.adjoint T) q B)
    (n : ℕ) :
    ‖T ^ n‖ ≤ 28 * Real.exp 1 * B ^ 2 * ((n : ℝ) + 1) ^ (1 - 2 / q) := by
  set γ : ℝ := 1 - 2 / q
  have hq0 : 0 < q := by linarith
  have hγ0 : 0 < γ := by dsimp [γ]; rw [sub_pos, div_lt_one hq0]; exact hq
  have hγ1 : γ < 1 := by
    have h2q : 0 < 2 / q := by positivity
    dsimp [γ]; linarith
  set s : ℝ := 1 / ((n : ℝ) + 1)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  set Q : ℕ := Nat.floor (2 * π / s)
  have hQ6 : 6 ≤ Q := Nat.le_floor (by rw [le_div_iff₀ hs0]; push_cast; nlinarith [Real.pi_gt_d4])
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  set L : ℝ := 2 * π / (Q : ℝ)
  have hL_pos : 0 < L := div_pos (mul_pos two_pos pi_pos) hQ_pos
  have hL_ge_s : s ≤ L := by
    dsimp [L]; rw [le_div_iff₀ hQ_pos]
    have hfl := (le_div_iff₀ hs0).mp (Nat.floor_le (by positivity : 0 ≤ 2 * π / s))
    linarith
  have hL_le_2s : L ≤ 2 * s := by
    dsimp [L]; rw [div_le_iff₀ hQ_pos]
    have hfl := (div_lt_iff₀ hs0).mp (Nat.lt_floor_add_one (2 * π / s))
    have hQ6r : (6 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ6
    nlinarith
  have hQ_le : (Q : ℝ) ≤ 7 * ((n : ℝ) + 1) := by
    have hfl : (Q : ℝ) ≤ 2 * π / s := Nat.floor_le (by positivity)
    have h2pi : 2 * π / s = 2 * π * ((n : ℝ) + 1) := by dsimp [s]; field_simp
    rw [h2pi] at hfl
    have hpi : π < 3.15 := Real.pi_lt_d2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine opNorm_le_of_inner_bound (by positivity) fun x y hx hy => ?_
  let yD : StrongDual ℂ H := InnerProductSpace.toDual ℂ H y
  have hy_app : yD ((T ^ n) x) = ⟪y, (T ^ n) x⟫_ℂ := rfl
  rw [← hy_app]
  let r1 : ℝ → ℝ := fun θ => ‖scalarResDeriv T s x yD θ‖
  have hr1_cont : Continuous r1 := (continuous_scalarResDeriv hT.finiteK hs0 x yD).norm
  have hr1_per : Function.Periodic r1 (2 * π) := fun θ => by
    dsimp [r1]; rw [scalarResDeriv_periodic T s x yD θ]
  -- Bound separated sums of `r1` using (7)
  have hr1_sep : ∀ E : Finset Real.Angle, IsSeparated s E → E.card ≤ Q →
      ∑ θ ∈ E, r1 θ.toReal ≤ ((1 + s) / s ^ 2) * B ^ 2 * (Q : ℝ) ^ γ := by
    intro E hE_sep hE_card
    have hterm : ∀ θ ∈ E, r1 θ.toReal =
        ((1 + s) / s ^ 2) * (s ^ 2 * ‖⟪y, (resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖) := by
      intro θ _
      dsimp [r1, scalarResDeriv, unitVec, yD]
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, norm_mul,
        Complex.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
      change (1 + s) * ‖⟪y, (resolvent T (((1 + s : ℝ) : ℂ) * Complex.exp ((θ.toReal : ℂ) * Complex.I)) ^ 2) x⟫_ℂ‖ = _
      field_simp [hs0.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h7 := deriv_sum_bound_of_sampling hT hq hB hSamp hSampAdj hs0 hs1 hE_sep hx hy
    have hcard_le : (E.card : ℝ) ^ γ ≤ (Q : ℝ) ^ γ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hE_card) hγ0.le
    calc
      ((1 + s) / s ^ 2) * ∑ θ ∈ E, s ^ 2 * ‖⟪y, (resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖
          ≤ ((1 + s) / s ^ 2) * (B ^ 2 * (E.card : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ ((1 + s) / s ^ 2) * (B ^ 2 * (Q : ℝ) ^ γ) := by gcongr
      _ = ((1 + s) / s ^ 2) * B ^ 2 * (Q : ℝ) ^ γ := by ring
  -- Split `∫_0^{2π} r1` into `Q` arcs of length `L`
  let r1Arc : Fin Q → ℝ := fun k =>
    sSup (r1 '' Set.Icc ((k.val : ℝ) * L) (((k.val : ℝ) + 1) * L))
  have hint_split : ∫ θ in (0 : ℝ)..2 * π, r1 θ ≤ ∑ k : Fin Q, L * r1Arc k := by
    have hQL : (Q : ℝ) * L = 2 * π := mul_div_cancel₀ (2 * π) hQ_pos.ne'
    have hind : ∀ m : ℕ, m ≤ Q →
        ∫ θ in (0 : ℝ)..((m : ℝ) * L), r1 θ =
          ∑ k ∈ Finset.range m, ∫ θ in ((k : ℝ) * L)..(((k : ℝ) + 1) * L), r1 θ := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ← ih (by omega), Nat.cast_succ]
        rw [intervalIntegral.integral_add_adjacent_intervals (hr1_cont.intervalIntegrable _ _)
          (hr1_cont.intervalIntegrable _ _)]
    have hfull := hind Q le_rfl
    rw [hQL] at hfull
    rw [hfull, ← Fin.sum_univ_eq_sum_range (fun k => ∫ θ in ((k : ℝ) * L)..(((k : ℝ) + 1) * L), r1 θ)]
    refine Finset.sum_le_sum fun k _ => ?_
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (k.val : ℝ) * L ≤ ((k.val : ℝ) + 1) * L)
      (hr1_cont.intervalIntegrable _ _) intervalIntegrable_const (fun θ hθ =>
        le_csSup (isCompact_Icc.image hr1_cont).bddAbove ⟨θ, hθ, rfl⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans_eq (by ring)
  have hthree := sum_rArc_le_three_times hQ6 hs0 hL_ge_s (by positivity)
    hr1_cont hr1_per hr1_sep (Occ := Finset.univ) (by simp)
  dsimp only at hthree
  have hint_bound : ∫ θ in (0 : ℝ)..2 * π, r1 θ ≤
      L * (3 * (((1 + s) / s ^ 2) * B ^ 2 * (Q : ℝ) ^ γ)) := by
    calc
      ∫ θ in (0 : ℝ)..2 * π, r1 θ ≤ ∑ k : Fin Q, L * r1Arc k := hint_split
      _ = L * ∑ k : Fin Q, r1Arc k := (Finset.mul_sum _ _ _).symm
      _ ≤ L * (3 * (((1 + s) / s ^ 2) * B ^ 2 * (Q : ℝ) ^ γ)) :=
            mul_le_mul_of_nonneg_left hthree hL_pos.le
  -- Combine with Fourier recovery (9)
  have h9 := fourier_deriv_bound hT.finiteK hs0 n x yD
  have hexp := one_add_inv_pow_le_exp n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hQγ : (Q : ℝ) ^ γ ≤ 7 * ((n : ℝ) + 1) ^ γ := by
    calc
      (Q : ℝ) ^ γ ≤ (7 * ((n : ℝ) + 1)) ^ γ := Real.rpow_le_rpow hQ_pos.le hQ_le hγ0.le
      _ = 7 ^ γ * ((n : ℝ) + 1) ^ γ := Real.mul_rpow (by norm_num) hn1_pos.le
      _ ≤ 7 * ((n : ℝ) + 1) ^ γ := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1.le).trans_eq (Real.rpow_one 7)
  have h1ps : 1 + s ≤ 2 := by linarith
  have hL_s : L / s ≤ 2 := (div_le_iff₀ hs0).mpr hL_le_2s
  have hpi_ge : 3 ≤ π := by linarith [Real.pi_gt_d4]
  have hcore : (1 / ((n : ℝ) + 1)) * ((1 / (2 * π)) *
      (L * (3 * (((1 + s) / s ^ 2) * B ^ 2 * (Q : ℝ) ^ γ)))) ≤
      28 * B ^ 2 * ((n : ℝ) + 1) ^ γ := by
    have hrew : (1 / ((n : ℝ) + 1)) * ((1 / (2 * π)) *
        (L * (3 * (((1 + s) / s ^ 2) * B ^ 2 * (Q : ℝ) ^ γ)))) =
        (3 / (2 * π)) * (L / s) * (1 + s) * B ^ 2 * (Q : ℝ) ^ γ := by
      dsimp [s]; field_simp [hn1_pos.ne', pi_pos.ne']
    rw [hrew]
    have hcoeff : (3 / (2 * π)) * (L / s) * (1 + s) ≤ 4 := by
      have h32pi : 3 / (2 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h1 : (3 / (2 * π)) * (L / s) ≤ 2 := by nlinarith [div_nonneg hL_pos.le hs0.le]
      nlinarith
    calc
      (3 / (2 * π)) * (L / s) * (1 + s) * B ^ 2 * (Q : ℝ) ^ γ
          ≤ 4 * B ^ 2 * (Q : ℝ) ^ γ := by gcongr
      _ ≤ 4 * B ^ 2 * (7 * ((n : ℝ) + 1) ^ γ) := by gcongr
      _ = 28 * B ^ 2 * ((n : ℝ) + 1) ^ γ := by ring
  calc
    ‖yD ((T ^ n) x)‖
        ≤ ((1 + s) ^ (n + 1) / ((n : ℝ) + 1)) * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, r1 θ) := h9
    _ ≤ (Real.exp 1 / ((n : ℝ) + 1)) *
          ((1 / (2 * π)) * (L * (3 * (((1 + s) / s ^ 2) * B ^ 2 * (Q : ℝ) ^ γ)))) := by
          gcongr
          · exact mul_nonneg (by positivity)
              (intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _)
    _ = Real.exp 1 * ((1 / ((n : ℝ) + 1)) * ((1 / (2 * π)) *
          (L * (3 * (((1 + s) / s ^ 2) * B ^ 2 * (Q : ℝ) ^ γ))))) := by ring
    _ ≤ Real.exp 1 * (28 * B ^ 2 * ((n : ℝ) + 1) ^ γ) :=
          mul_le_mul_of_nonneg_left hcore (Real.exp_pos 1).le
    _ = 28 * Real.exp 1 * B ^ 2 * ((n : ℝ) + 1) ^ γ := by ring

end SamplingConsequences

section MainUpperBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Section 4 intermediate bound for algebraic operators at fixed `γ ∈ (b(K), 1)`:
`‖T ^ n‖ ≤ 12 e (2 + 2 / b(K) + π K) B₀² Δ^(-(3 - γ)) m^γ`. -/
private theorem algebraic_gamma_bound {T : H →L[ℂ] H} {K γ : ℝ} {m : ℕ}
    (hK1 : 1 < K) (hT : HasKreissBound T K) (hann : Annihilated T m) (hm : 1 ≤ m)
    (hγ_lo : bVal K < γ) (hγ_hi : γ < 1) (n : ℕ) :
    let Δ := γ - bVal K
    let B₀ := C_prop3 K
    ‖T ^ n‖ ≤ 12 * Real.exp 1 * (2 + 2 / bVal K + π * K) * B₀ ^ 2 *
      Δ ^ (-(3 - γ)) * (m : ℝ) ^ γ := by
  intro Δ B₀
  have hK0 : 0 < K := by linarith
  have hb0 : 0 < bVal K := bVal_pos hK1
  have hγ0 : 0 < γ := hb0.trans hγ_lo
  have hΔ_pos : 0 < Δ := sub_pos.mpr hγ_lo
  have hΔ_lt1 : Δ < 1 := by dsimp [Δ]; linarith
  set q : ℝ := 2 / (1 - γ)
  have hq_gt2 : 2 < q := by dsimp [q]; rw [lt_div_iff₀ (by linarith)]; linarith
  have hγ_eq : 1 - 2 / q = γ := by dsimp [q]; field_simp; ring
  set B : ℝ := B₀ * Δ ^ (-1 - 1 / q)
  have hB0_ge1 : 1 ≤ B₀ := by
    dsimp [B₀, C_prop3]
    have hpi : 2 ≤ π := Real.two_le_pi
    have hpi2 : 1 ≤ π ^ 2 := by nlinarith
    have hK2 : 1 ≤ K * (K + 1) ^ 2 := by nlinarith
    nlinarith
  have hΔ_neg_ge1 : 1 ≤ Δ ^ (-1 - 1 / q) := by
    have hexp : -1 - 1 / q ≤ 0 := by
      have h1q : 0 < 1 / q := by positivity
      linarith
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hΔ_pos hΔ_lt1.le hexp
  have hB_ge1 : 1 ≤ B := by dsimp [B]; nlinarith
  have hB_sq_eq : B ^ 2 = B₀ ^ 2 * Δ ^ (-(3 - γ)) := by
    dsimp [B]
    rw [mul_pow, ← Real.rpow_natCast (Δ ^ (-1 - 1 / q)) 2, ← Real.rpow_mul hΔ_pos.le]
    congr 2
    have : 2 * (1 / q) = 1 - γ := by dsimp [q]; field_simp
    push_cast; linarith
  have hSamp := hasSamplingBound_of_kreiss hK1 hT hγ_lo hγ_hi
  have hSampAdj := hasSamplingBound_of_kreiss hK1 hT.adjoint hγ_lo hγ_hi
  dsimp only at hSamp hSampAdj
  set s : ℝ := 1 / ((n : ℝ) + 1)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  set Q : ℕ := Nat.floor (2 * π / s)
  have hQ6 : 6 ≤ Q := Nat.le_floor (by rw [le_div_iff₀ hs0]; push_cast; nlinarith [Real.pi_gt_d4])
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  set L : ℝ := 2 * π / (Q : ℝ)
  have hL_pos : 0 < L := div_pos (mul_pos two_pos pi_pos) hQ_pos
  have hL_ge_s : s ≤ L := by
    dsimp [L]; rw [le_div_iff₀ hQ_pos]
    have := (le_div_iff₀ hs0).mp (Nat.floor_le (by positivity : 0 ≤ 2 * π / s))
    linarith
  have hL_le_2s : L ≤ 2 * s := by
    dsimp [L]; rw [div_le_iff₀ hQ_pos]
    have hfl := (div_lt_iff₀ hs0).mp (Nat.lt_floor_add_one (2 * π / s))
    have hQ6r : (6 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ6
    nlinarith
  refine opNorm_le_of_inner_bound (by positivity) fun x y hx hy => ?_
  let yD : StrongDual ℂ H := InnerProductSpace.toDual ℂ H y
  have hy_app : yD ((T ^ n) x) = ⟪y, (T ^ n) x⟫_ℂ := rfl
  rw [← hy_app]
  let r0 : ℝ → ℝ := fun θ => ‖scalarRes T s x yD θ‖
  let r1 : ℝ → ℝ := fun θ => ‖scalarResDeriv T s x yD θ‖
  have hr0_cont : Continuous r0 := (continuous_scalarRes hT.finiteK hs0 x yD).norm
  have hr1_cont : Continuous r1 := (continuous_scalarResDeriv hT.finiteK hs0 x yD).norm
  have hr0_per : Function.Periodic r0 (2 * π) := fun θ => by
    dsimp [r0]; rw [scalarRes_periodic T s x yD θ]
  have hr1_per : Function.Periodic r1 (2 * π) := fun θ => by
    dsimp [r1]; rw [scalarResDeriv_periodic T s x yD θ]
  -- Separated sum bounds for `r0` and `r1` with `J = 4 * m`
  have hr0_sep : ∀ E : Finset Real.Angle, IsSeparated s E → E.card ≤ 4 * m →
      ∑ θ ∈ E, r0 θ.toReal ≤ ((4 / γ + 2 * π * K) / s) * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ := by
    intro E hE_sep hE_card
    have hterm : ∀ θ ∈ E, r0 θ.toReal =
        (1 / s) * (s * ‖⟪y, resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) x⟫_ℂ‖) := by
      intro θ _
      dsimp [r0, scalarRes, unitVec, yD]
      change ‖⟪y, resolvent T (((1 + s : ℝ) : ℂ) * Complex.exp ((θ.toReal : ℂ) * Complex.I)) x⟫_ℂ‖ = _
      field_simp [hs0.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h8 := value_sum_bound_of_sampling hK0.le hT hq_gt2 hB_ge1 hSamp hSampAdj hs0 hs1 hE_sep hx hy
    dsimp only at h8; rw [hγ_eq] at h8
    have hcard_le : (E.card : ℝ) ^ γ ≤ ((4 * m : ℕ) : ℝ) ^ γ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hE_card) hγ0.le
    calc
      (1 / s) * ∑ θ ∈ E, s * ‖⟪y, resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) x⟫_ℂ‖
          ≤ (1 / s) * ((4 / γ + 2 * π * K) * B ^ 2 * (E.card : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
      _ ≤ (1 / s) * ((4 / γ + 2 * π * K) * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ) := by gcongr
      _ = ((4 / γ + 2 * π * K) / s) * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ := by ring
  have hr1_sep : ∀ E : Finset Real.Angle, IsSeparated s E → E.card ≤ 4 * m →
      ∑ θ ∈ E, r1 θ.toReal ≤ ((1 + s) / s ^ 2) * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ := by
    intro E hE_sep hE_card
    have hterm : ∀ θ ∈ E, r1 θ.toReal =
        ((1 + s) / s ^ 2) * (s ^ 2 * ‖⟪y, (resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖) := by
      intro θ _
      dsimp [r1, scalarResDeriv, unitVec, yD]
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, norm_mul,
        Complex.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
      change (1 + s) * ‖⟪y, (resolvent T (((1 + s : ℝ) : ℂ) * Complex.exp ((θ.toReal : ℂ) * Complex.I)) ^ 2) x⟫_ℂ‖ = _
      field_simp [hs0.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hB_nn : 0 ≤ B := by linarith [hB_ge1]
    have h7 := deriv_sum_bound_of_sampling hT hq_gt2 hB_nn hSamp hSampAdj hs0 hs1 hE_sep hx hy
    rw [hγ_eq] at h7
    have hcard_le : (E.card : ℝ) ^ γ ≤ ((4 * m : ℕ) : ℝ) ^ γ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hE_card) hγ0.le
    calc
      ((1 + s) / s ^ 2) * ∑ θ ∈ E, s ^ 2 * ‖⟪y, (resolvent T (((1 + s : ℝ) : ℂ) * unitVec θ) ^ 2) x⟫_ℂ‖
          ≤ ((1 + s) / s ^ 2) * (B ^ 2 * (E.card : ℝ) ^ γ) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ ((1 + s) / s ^ 2) * (B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ) := by gcongr
      _ = ((1 + s) / s ^ 2) * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ := by ring
  -- Bound the total variation of every real projection `u_α`
  set M_tv : ℝ := 12 * (2 + 2 / γ + π * K) / s * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ
  have hM_tv_nn : 0 ≤ M_tv := by dsimp [M_tv]; positivity
  have hproj_bound : ∀ α : ℝ,
      ∫ θ in (0 : ℝ)..2 * π,
        |(Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s x yD θ).re| ≤ M_tv := by
    intro α
    let u_α : ℝ → ℝ := fun θ => (Complex.exp (-(α : ℂ) * Complex.I) * scalarRes T s x yD θ).re
    let u'_α : ℝ → ℝ := fun θ => (Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s x yD θ).re
    rcases critical_points_occ_le hT.finiteK hann hm hQ1 hs0 x yD α with hzero | hcard
    · dsimp only at hzero
      have : ∫ θ in (0 : ℝ)..2 * π, |u'_α θ| = 0 := by
        simp_rw [show ∀ θ, |u'_α θ| = 0 from fun θ => by dsimp [u'_α]; rw [hzero θ, abs_zero]]
        simp
      exact this.le.trans hM_tv_nn
    · have hderiv : ∀ θ, HasDerivAt u_α (u'_α θ) θ := fun θ =>
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
          ((hasDerivAt_scalarRes hT.finiteK hs0 x yD θ).const_mul _)
      have hcont_u' : Continuous u'_α :=
        Complex.continuous_re.comp (continuous_const.mul (continuous_scalarResDeriv hT.finiteK hs0 x yD))
      have hper_u : Function.Periodic u_α (2 * π) := fun θ => by
        dsimp [u_α]; rw [scalarRes_periodic T s x yD θ]
      have hper_u' : Function.Periodic u'_α (2 * π) := fun θ => by
        dsimp [u'_α]; rw [scalarResDeriv_periodic T s x yD θ]
      have hu_le : ∀ θ, |u_α θ| ≤ r0 θ := fun θ => by
        have h1 := Complex.abs_re_le_norm (Complex.exp (-(α : ℂ) * Complex.I) * scalarRes T s x yD θ)
        rw [norm_mul, show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul] at h1
        exact h1
      have hu'_le : ∀ θ, |u'_α θ| ≤ r1 θ := fun θ => by
        have h1 := Complex.abs_re_le_norm (Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s x yD θ)
        rw [norm_mul, show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul] at h1
        exact h1
      have hvar := occupied_arc_variation_bound_two hQ1 hderiv hcont_u' hper_u hper_u'
        hr0_cont (fun _ => norm_nonneg _) hr1_cont (fun _ => norm_nonneg _) hu_le hu'_le
      dsimp only at hvar
      let Occ := Finset.univ.filter (fun q : Fin Q =>
        ({θ ∈ Set.Ico ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L) | u'_α θ = 0}).Nonempty)
      let r0Arc : Fin Q → ℝ := fun q =>
        sSup (r0 '' Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L))
      let r1Arc : Fin Q → ℝ := fun q =>
        sSup (r1 '' Set.Icc ((q.val : ℝ) * L) (((q.val : ℝ) + 1) * L))
      have h3_0 := sum_rArc_le_three_times hQ6 hs0 hL_ge_s (by positivity)
        hr0_cont hr0_per hr0_sep hcard
      have h3_1 := sum_rArc_le_three_times hQ6 hs0 hL_ge_s (by positivity)
        hr1_cont hr1_per hr1_sep hcard
      dsimp only at h3_0 h3_1
      have hL1 : L * ((1 + s) / s ^ 2) ≤ 4 / s := by
        have h1 : L * ((1 + s) / s ^ 2) = (L / s) * (1 + s) / s := by field_simp [hs0.ne']
        rw [h1]
        have hLs : L / s ≤ 2 := (div_le_iff₀ hs0).mpr hL_le_2s
        have h1s : 1 + s ≤ 2 := by linarith
        have hnum : (L / s) * (1 + s) ≤ 4 := by nlinarith [div_nonneg hL_pos.le hs0.le]
        exact div_le_div_of_nonneg_right hnum hs0.le
      calc
        ∫ θ in (0 : ℝ)..2 * π, |u'_α θ|
            ≤ ∑ q ∈ Occ, (L * r1Arc q + 2 * r0Arc q) := hvar
        _ = L * (∑ q ∈ Occ, r1Arc q) + 2 * (∑ q ∈ Occ, r0Arc q) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ L * (3 * (((1 + s) / s ^ 2) * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ)) +
              2 * (3 * (((4 / γ + 2 * π * K) / s) * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ)) :=
              add_le_add (mul_le_mul_of_nonneg_left h3_1 hL_pos.le)
                (mul_le_mul_of_nonneg_left h3_0 (by norm_num))
        _ = (3 * (L * ((1 + s) / s ^ 2)) + 6 * ((4 / γ + 2 * π * K) / s)) *
              B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ := by ring
        _ ≤ (3 * (4 / s) + 6 * ((4 / γ + 2 * π * K) / s)) *
              B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ := by gcongr
        _ ≤ M_tv := by
              have hdiff : M_tv = (3 * (4 / s) + 6 * ((4 / γ + 2 * π * K) / s)) *
                  B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ + 12 / s * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ := by
                dsimp [M_tv]; ring
              have hextra : 0 ≤ 12 / s * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ := by positivity
              linarith
  -- Integrate over `α ∈ [0, 2π]` via projection identity
  have hnorm_int : ∫ θ in (0 : ℝ)..2 * π, r1 θ ≤ (π / 2) * M_tv := by
    rw [show (fun θ => r1 θ) = (fun θ => ‖scalarResDeriv T s x yD θ‖) from rfl,
      integral_norm_eq_quarter_projection (continuous_scalarResDeriv hT.finiteK hs0 x yD)]
    have hcont_outer : Continuous (fun α : ℝ =>
        ∫ θ in (0 : ℝ)..2 * π, |(Complex.exp (-(α : ℂ) * Complex.I) * scalarResDeriv T s x yD θ).re|) := by
      have hF : Continuous (fun p : ℝ × ℝ =>
          |(Complex.exp (-(p.1 : ℂ) * Complex.I) * scalarResDeriv T s x yD p.2).re|) :=
        (Complex.continuous_re.comp
          ((Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp continuous_fst).neg).mul continuous_const)).mul
            ((continuous_scalarResDeriv hT.finiteK hs0 x yD).comp continuous_snd))).abs
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 (2 * π)
    have hle := intervalIntegral.integral_mono_on (μ := volume) (by positivity : (0 : ℝ) ≤ 2 * π)
      (hcont_outer.intervalIntegrable 0 (2 * π)) intervalIntegrable_const (fun α _ => hproj_bound α)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    linarith
  have h9 := fourier_deriv_bound hT.finiteK hs0 n x yD
  have hexp := one_add_inv_pow_le_exp n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h4m_rpow : ((4 * m : ℕ) : ℝ) ^ γ ≤ 4 * (m : ℝ) ^ γ := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)]
    have h4 : (4 : ℝ) ^ γ ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_hi.le).trans_eq (Real.rpow_one 4)
    exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (Nat.cast_nonneg m) γ)
  have hinvγ : 1 / γ ≤ 1 / bVal K := one_div_le_one_div_of_le hb0 hγ_lo.le
  calc
    ‖yD ((T ^ n) x)‖
        ≤ ((1 + s) ^ (n + 1) / ((n : ℝ) + 1)) * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, r1 θ) := h9
    _ ≤ (Real.exp 1 / ((n : ℝ) + 1)) * ((1 / (2 * π)) * ((π / 2) * M_tv)) := by
          gcongr
          · exact mul_nonneg (by positivity)
              (intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _)
    _ = 3 * Real.exp 1 * (2 + 2 / γ + π * K) * B ^ 2 * ((4 * m : ℕ) : ℝ) ^ γ := by
          dsimp [M_tv, s]
          field_simp [hn1_pos.ne', pi_pos.ne']
          ring
    _ ≤ 3 * Real.exp 1 * (2 + 2 / bVal K + π * K) * B ^ 2 * (4 * (m : ℝ) ^ γ) := by
          gcongr
    _ = 12 * Real.exp 1 * (2 + 2 / bVal K + π * K) * B₀ ^ 2 * Δ ^ (-(3 - γ)) * (m : ℝ) ^ γ := by
          rw [hB_sq_eq]; ring

/-- Optimization step in Section 4: given `∀ γ ∈ (b(K), 1), X ≤ A * (γ - b(K))^(-(3 - γ)) * L^γ`
for `L ≥ 1`, choosing `Δ = (1 - b(K)) / (2 * (1 + log L))` gives
`X ≤ A * Real.exp 1 * (2 / (1 - b(K))) ^ (3 - b(K)) * L^(b(K)) * (1 + log L)^(3 - b(K))`. -/
private theorem optimize_delta {K A X : ℝ} {L : ℕ} (hK1 : 1 < K) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hbound : ∀ γ : ℝ, bVal K < γ → γ < 1 →
      X ≤ A * (γ - bVal K) ^ (-(3 - γ)) * (L : ℝ) ^ γ) :
    X ≤ (A * Real.exp 1 * (2 / (1 - bVal K)) ^ (3 - bVal K)) *
      (L : ℝ) ^ (bVal K) * (1 + Real.log (L : ℝ)) ^ (3 - bVal K) := by
  have hb0 : 0 < bVal K := bVal_pos hK1
  have hb1 : bVal K < 1 := bVal_lt_one hK1.le
  have h1mb : 0 < 1 - bVal K := sub_pos.mpr hb1
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL_ge1
  have h1log_ge1 : 1 ≤ 1 + Real.log (L : ℝ) := by linarith
  have h1log_pos : 0 < 1 + Real.log (L : ℝ) := by linarith
  set Δ : ℝ := (1 - bVal K) / (2 * (1 + Real.log (L : ℝ)))
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le1 : Δ ≤ 1 := by
    dsimp [Δ]; rw [div_le_one (by positivity)]; nlinarith
  have hΔ_lt : Δ < 1 - bVal K := by
    dsimp [Δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  set γ : ℝ := bVal K + Δ
  have hγ_lo : bVal K < γ := by dsimp [γ]; linarith
  have hγ_hi : γ < 1 := by dsimp [γ]; linarith
  have h1 := hbound γ hγ_lo hγ_hi
  rw [show γ - bVal K = Δ by dsimp [γ]; ring] at h1
  -- `L ^ γ = L ^ (bVal K) * L ^ Δ` and `L ^ Δ ≤ exp 1`
  have hL_split : (L : ℝ) ^ γ = (L : ℝ) ^ (bVal K) * (L : ℝ) ^ Δ := by
    dsimp [γ]; exact Real.rpow_add hL_pos (bVal K) Δ
  have hL_Δ : (L : ℝ) ^ Δ ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hL_pos]
    apply Real.exp_le_exp.mpr
    have hΔ_le_inv : Δ ≤ 1 / (1 + Real.log (L : ℝ)) := by
      dsimp [Δ]
      rw [div_le_div_iff₀ (by positivity) h1log_pos]
      nlinarith
    calc
      Real.log (L : ℝ) * Δ ≤ Real.log (L : ℝ) * (1 / (1 + Real.log (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hΔ_le_inv hlog_nn
      _ = Real.log (L : ℝ) / (1 + Real.log (L : ℝ)) := by ring
      _ ≤ 1 := (div_le_one h1log_pos).mpr (by linarith)
  -- `Δ ^ (-(3 - γ)) ≤ Δ ^ (-(3 - bVal K))` since `0 < Δ ≤ 1` and `-(3 - bVal K) ≤ -(3 - γ)`
  have hΔ_pow : Δ ^ (-(3 - γ)) ≤ Δ ^ (-(3 - bVal K)) :=
    Real.rpow_le_rpow_of_exponent_ge hΔ_pos hΔ_le1 (by dsimp [γ]; linarith)
  have hΔ_inv : Δ ^ (-(3 - bVal K)) =
      (2 / (1 - bVal K)) ^ (3 - bVal K) * (1 + Real.log (L : ℝ)) ^ (3 - bVal K) := by
    rw [Real.rpow_neg hΔ_pos.le, ← Real.inv_rpow hΔ_pos.le]
    have hinv : Δ⁻¹ = (2 / (1 - bVal K)) * (1 + Real.log (L : ℝ)) := by
      dsimp [Δ]; field_simp [h1mb.ne', h1log_pos.ne']
    rw [hinv, Real.mul_rpow (by positivity) h1log_pos.le]
  calc
    X ≤ A * Δ ^ (-(3 - γ)) * (L : ℝ) ^ γ := h1
    _ ≤ A * Δ ^ (-(3 - bVal K)) * ((L : ℝ) ^ (bVal K) * Real.exp 1) := by
          rw [hL_split]
          gcongr
    _ = (A * Real.exp 1 * (2 / (1 - bVal K)) ^ (3 - bVal K)) *
          (L : ℝ) ^ (bVal K) * (1 + Real.log (L : ℝ)) ^ (3 - bVal K) := by
          rw [hΔ_inv]; ring

/-- Explicit uniform upper-bound constant `C_upper K > 0` for Section 4 (equations (1) and (2)). -/
def C_upper (K : ℝ) : ℝ :=
  (28 * Real.exp 1 * (2 + 2 / bVal K + π * K) * C_prop3 K ^ 2) *
    Real.exp 1 * (2 / (1 - bVal K)) ^ (3 - bVal K)

theorem C_upper_pos {K : ℝ} (hK1 : 1 < K) : 0 < C_upper K := by
  have hb0 := bVal_pos hK1
  have hb1 := bVal_lt_one hK1.le
  have hC3 := C_prop3_pos hK1
  unfold C_upper
  have h1 : 0 < 2 / (1 - bVal K) := div_pos two_pos (sub_pos.mpr hb1)
  have h2 : 0 < (2 / (1 - bVal K)) ^ (3 - bVal K) := Real.rpow_pos_of_pos h1 _
  positivity

/-- **Main Upper Bound Theorem — Power-Index Form (Section 4):**
For every `K > 1`, every complex Hilbert space `H`, every `T : H →L[ℂ] H` with `HasKreissBound T K`,
and every `n : ℕ`:
`‖T ^ n‖ ≤ C_upper K * ((n : ℝ) + 1) ^ (bVal K) * (1 + Real.log ((n : ℝ) + 1)) ^ (3 - bVal K)`. -/
theorem upper_bound_power_index {K : ℝ} (hK1 : 1 < K)
    {T : H →L[ℂ] H} (hT : HasKreissBound T K) (n : ℕ) :
    ‖T ^ n‖ ≤ C_upper K * ((n : ℝ) + 1) ^ (bVal K) *
      (1 + Real.log ((n : ℝ) + 1)) ^ (3 - bVal K) := by
  have hA : 0 ≤ 28 * Real.exp 1 * (2 + 2 / bVal K + π * K) * C_prop3 K ^ 2 := by
    have := bVal_pos hK1; have := C_prop3_pos hK1; positivity
  have hopt := optimize_delta hK1 hA (Nat.succ_pos n) fun γ hγ_lo hγ_hi => by
    set Δ := γ - bVal K
    set q := 2 / (1 - γ)
    have hΔ_pos : 0 < Δ := sub_pos.mpr hγ_lo
    have hq_gt2 : 2 < q := by dsimp [q]; rw [lt_div_iff₀ (by linarith)]; linarith [bVal_pos hK1]
    have hγ_eq : 1 - 2 / q = γ := by dsimp [q]; field_simp; ring
    have hSamp := hasSamplingBound_of_kreiss hK1 hT hγ_lo hγ_hi
    have hSampAdj := hasSamplingBound_of_kreiss hK1 hT.adjoint hγ_lo hγ_hi
    dsimp only at hSamp hSampAdj
    have hpow := power_bound_of_sampling hT hq_gt2
      (mul_nonneg (C_prop3_pos hK1).le (Real.rpow_nonneg hΔ_pos.le _)) hSamp hSampAdj n
    rw [hγ_eq] at hpow
    have hB_sq : (C_prop3 K * Δ ^ (-1 - 1 / q)) ^ 2 = C_prop3 K ^ 2 * Δ ^ (-(3 - γ)) := by
      rw [mul_pow, ← Real.rpow_natCast (Δ ^ (-1 - 1 / q)) 2, ← Real.rpow_mul hΔ_pos.le]
      congr 2
      have : 2 * (1 / q) = 1 - γ := by dsimp [q]; field_simp
      push_cast; linarith
    rw [hB_sq] at hpow
    have hfac : (1 : ℝ) ≤ 2 + 2 / bVal K + π * K := by
      have := bVal_pos hK1; linarith [show 0 ≤ 2 / bVal K + π * K by positivity]
    have h1 : 28 * Real.exp 1 * (C_prop3 K ^ 2 * Δ ^ (-(3 - γ))) * ((n : ℝ) + 1) ^ γ ≤
        28 * Real.exp 1 * (2 + 2 / bVal K + π * K) * C_prop3 K ^ 2 * Δ ^ (-(3 - γ)) * ((n : ℝ) + 1) ^ γ := by
      have : 28 * Real.exp 1 * (C_prop3 K ^ 2 * Δ ^ (-(3 - γ))) * ((n : ℝ) + 1) ^ γ =
          (28 * Real.exp 1 * C_prop3 K ^ 2 * Δ ^ (-(3 - γ)) * ((n : ℝ) + 1) ^ γ) * 1 := by ring
      rw [this]
      calc
        (28 * Real.exp 1 * C_prop3 K ^ 2 * Δ ^ (-(3 - γ)) * ((n : ℝ) + 1) ^ γ) * 1
            ≤ (28 * Real.exp 1 * C_prop3 K ^ 2 * Δ ^ (-(3 - γ)) * ((n : ℝ) + 1) ^ γ) *
                (2 + 2 / bVal K + π * K) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = 28 * Real.exp 1 * (2 + 2 / bVal K + π * K) * C_prop3 K ^ 2 *
              Δ ^ (-(3 - γ)) * ((n : ℝ) + 1) ^ γ := by ring
    exact hpow.trans (by push_cast; exact h1)
  simpa [C_upper] using hopt

/-- **Main Upper Bound Theorem — Minimal-Polynomial Form (Section 4, equation (2)):**
If `HasKreissBound T K` (`K > 1`) and `Annihilated T m` (`m ≥ 1`), then with `L = min m (n + 1)`:
`‖T ^ n‖ ≤ C_upper K * (L : ℝ) ^ (bVal K) * (1 + Real.log (L : ℝ)) ^ (3 - bVal K)`. -/
theorem upper_bound_minimal_poly {K : ℝ} (hK1 : 1 < K)
    {T : H →L[ℂ] H} (hT : HasKreissBound T K) {m : ℕ} (hm : 1 ≤ m) (hann : Annihilated T m)
    (n : ℕ) :
    let L := min m (n + 1)
    ‖T ^ n‖ ≤ C_upper K * (L : ℝ) ^ (bVal K) * (1 + Real.log (L : ℝ)) ^ (3 - bVal K) := by
  intro L
  by_cases hle : m ≤ n + 1
  · have hL_eq : L = m := min_eq_left hle
    rw [hL_eq]
    have hA : 0 ≤ 28 * Real.exp 1 * (2 + 2 / bVal K + π * K) * C_prop3 K ^ 2 := by
      have := bVal_pos hK1; have := C_prop3_pos hK1; positivity
    have hopt := optimize_delta hK1 hA hm fun γ hγ_lo hγ_hi => by
      have halg := algebraic_gamma_bound hK1 hT hann hm hγ_lo hγ_hi n
      dsimp only at halg
      refine halg.trans ?_
      have hnonneg : 0 ≤ Real.exp 1 * (2 + 2 / bVal K + π * K) * C_prop3 K ^ 2 *
          (γ - bVal K) ^ (-(3 - γ)) * (m : ℝ) ^ γ := by
        have := bVal_pos hK1; have := sub_pos.mpr hγ_lo; positivity
      nlinarith
    simpa [C_upper] using hopt
  · have hL_eq : L = n + 1 := min_eq_right (by omega)
    rw [hL_eq]
    simpa [Nat.cast_add, Nat.cast_one] using upper_bound_power_index hK1 hT n

/-- **Main Upper Bound Theorem — Finite-Dimensional `N × N` Form (Section 1, upper half of (1)):**
For every `K > 1`, every `N ≥ 1`, every `T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)`
with `HasKreissBound T K`, and every `n : ℕ`:
`‖T ^ n‖ ≤ C_upper K * (N : ℝ) ^ (bVal K) * (1 + Real.log (N : ℝ)) ^ (3 - bVal K)`. -/
theorem upper_bound_fin_dim {K : ℝ} (hK1 : 1 < K) {N : ℕ} (hN : 1 ≤ N)
    {T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)} (hT : HasKreissBound T K) (n : ℕ) :
    ‖T ^ n‖ ≤ C_upper K * (N : ℝ) ^ (bVal K) * (1 + Real.log (N : ℝ)) ^ (3 - bVal K) := by
  have hann : Annihilated T N := by
    have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := by
      simp [finrank_euclideanSpace]
    obtain ⟨p, hp0, hdeg, haeval⟩ := finite_annihilated T
    exact ⟨p, hp0, hdim ▸ hdeg, haeval⟩
  have h1 := upper_bound_minimal_poly hK1 hT hN hann n
  dsimp only at h1
  set L := min N (n + 1)
  have hL_le_N : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast min_le_left N (n + 1)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_min hN (Nat.succ_pos n)
  have hb0 : 0 < bVal K := bVal_pos hK1
  have hb1 : bVal K < 1 := bVal_lt_one hK1.le
  have hlog_le : 1 + Real.log (L : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    linarith [Real.log_le_log (by linarith : (0 : ℝ) < (L : ℝ)) hL_le_N]
  have hpow1 : (L : ℝ) ^ (bVal K) ≤ (N : ℝ) ^ (bVal K) :=
    Real.rpow_le_rpow (by linarith) hL_le_N hb0.le
  have hpow2 : (1 + Real.log (L : ℝ)) ^ (3 - bVal K) ≤ (1 + Real.log (N : ℝ)) ^ (3 - bVal K) :=
    Real.rpow_le_rpow (by linarith [Real.log_nonneg hL_ge1]) hlog_le (by linarith)
  have hC := C_upper_pos hK1
  exact h1.trans (by gcongr)

end MainUpperBounds

end ExactKreiss

