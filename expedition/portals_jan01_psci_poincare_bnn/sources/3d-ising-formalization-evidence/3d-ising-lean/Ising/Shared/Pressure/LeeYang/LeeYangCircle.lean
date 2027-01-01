import Ising.Shared.Pressure.LeeYang.LeeYangDefs
import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Graphs.EvenDirCount
import Ising.Shared.Foundations.BoxSplit

/-!
# The Lee–Yang theorem for the ferromagnetic lattice gas

Multivariate form: for bond weights `a ∈ [0, 1]`, the multi-affine polynomial
`Σ_{S ⊆ Λ} (Π_{x ∈ S} z_x) a^{|∂S|}` does not vanish when all `|z_x| < 1`
(Asano contraction, one bond at a time).
-/

open scoped Polynomial

namespace Ising3D

/-- The multivariate lattice-gas polynomial of the graph `(Λ, G)` with bond weight `a`. -/
noncomputable def gasMv (Λ : Finset Site) (G : Finset Bond) (a : ℝ) (z : Site → ℂ) : ℂ :=
  ∑ S ∈ Λ.powerset, (∏ x ∈ S, z x) *
    (a : ℂ) ^ (G.filter fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)).card

/-- The edge polynomial `1 + a z + a w + z w` has no zero in the open bidisc when `|a| ≤ 1`. -/
theorem edge_poly_ne_zero {a : ℝ} (ha : |a| ≤ 1) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 + a * z + a * w + z * w ≠ 0 := by
  intro h
  have h1 : w * (a + z) = -(1 + a * z) := by linear_combination h
  have hn : Complex.normSq w * Complex.normSq (a + z) = Complex.normSq (1 + a * z) := by
    rw [← map_mul, h1, Complex.normSq_neg]
  have hid : Complex.normSq (1 + a * z) - Complex.normSq (a + z) =
      (1 - a ^ 2) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  have hnz : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hnw : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_nonneg a, sq_abs a]
  have hN2 : 0 ≤ Complex.normSq (a + z) := Complex.normSq_nonneg _
  have hN0 : Complex.normSq (a + z) = 0 := by nlinarith
  have ha1 : a ^ 2 = 1 := by nlinarith
  have hza : z = -a := by
    rw [Complex.normSq_eq_zero] at hN0; linear_combination hN0
  rw [hza, Complex.normSq_neg, Complex.normSq_ofReal] at hnz
  nlinarith

/-- **Asano contraction.** If `α + β z + γ w + δ z w` has no zero in the open bidisc, then
`α + δ z` has no zero in the open disc. -/
theorem asano_contraction {α β γ δ : ℂ}
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → α + β * z + γ * w + δ * (z * w) ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) : α + δ * z ≠ 0 := by
  have hα : α ≠ 0 := by simpa using h 0 0 (by simp) (by simp)
  intro hz0
  have hδ : δ ≠ 0 := by
    rintro rfl
    exact hα (by simpa using hz0)
  have hroot : ∀ w : ℂ, δ * (w * w) + (β + γ) * w + α = 0 → 1 ≤ ‖w‖ := by
    intro w hw
    by_contra hlt
    exact h w w (not_le.1 hlt) (not_le.1 hlt) (by linear_combination hw)
  obtain ⟨w₁, hw₁⟩ := exists_quadratic_eq_zero hδ (IsAlgClosed.isSquare (discrim δ (β + γ) α))
  have hw₁0 : w₁ ≠ 0 := by
    rintro rfl
    exact hα (by simpa using hw₁)
  have hw₂ : δ * (α / (δ * w₁) * (α / (δ * w₁))) + (β + γ) * (α / (δ * w₁)) + α = 0 := by
    field_simp
    linear_combination α * hw₁
  have h12 : w₁ * (α / (δ * w₁)) = -z := by
    field_simp
    linear_combination hz0
  have hzn : 1 ≤ ‖z‖ := by
    rw [← norm_neg, ← h12, norm_mul]
    nlinarith [hroot w₁ hw₁, hroot _ hw₂]
  linarith

/-- **Asano step.** Multiplying the coefficients of `z_u` and `z_v` (but not those of `1` and
`z_u z_v`) by `a ∈ [-1, 1]` preserves nonvanishing on the open bidisc. -/
theorem asano_step {A B C D : ℂ} {a : ℝ} (ha : |a| ≤ 1)
    (h : ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → A + B * s + C * t + D * s * t ≠ 0)
    {s t : ℂ} (hs : ‖s‖ < 1) (ht : ‖t‖ < 1) :
    A + a * B * s + a * C * t + D * s * t ≠ 0 := by
  have h1 : ∀ t t' : ℂ, ‖t‖ < 1 → ‖t'‖ < 1 → ∀ s : ℂ, ‖s‖ < 1 →
      (A + C * t) * (1 + a * t') + (B + D * t) * (a + t') * s ≠ 0 := by
    intro t t' ht ht' s hs
    have key := asano_contraction (α := (A + C * t) * (1 + a * t'))
      (β := (B + D * t) * (1 + a * t')) (γ := (A + C * t) * (a + t'))
      (δ := (B + D * t) * (a + t')) ?_ hs
    · exact key
    intro z w hz hw
    have e := mul_ne_zero (h z t hz ht) (edge_poly_ne_zero ha ht' hw)
    convert e using 1
    ring
  have key := asano_contraction (α := A + a * B * s) (β := C + a * D * s)
    (γ := a * A + B * s) (δ := a * C + D * s) ?_ ht
  · convert key using 1
    ring
  intro z w hz hw
  convert h1 z w hz hw s hs using 1
  ring

/-- Splitting a sum of terms that are affine in two parameters `s`, `t`, where the cross
coefficient is weighted by `k` exactly when one of the two parameters occurs. -/
theorem exists_biaffine_form {ι : Type*} (T : Finset ι) (e : ι → ℂ) (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q] :
    ∃ A B C D : ℂ, ∀ s t k : ℂ, ∑ i ∈ T, e i * (if p i then s else 1) *
      (if q i then t else 1) * (if (p i ↔ q i) then 1 else k) =
      A + k * B * s + k * C * t + D * s * t := by
  refine ⟨∑ i ∈ T, if ¬p i ∧ ¬q i then e i else 0, ∑ i ∈ T, if p i ∧ ¬q i then e i else 0,
    ∑ i ∈ T, if ¬p i ∧ q i then e i else 0, ∑ i ∈ T, if p i ∧ q i then e i else 0,
    fun s t k ↦ ?_⟩
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp, hq] <;> ring

/-- Pulling the factors at two distinct sites `u`, `v` out of a product over a finite set. -/
theorem prod_eq_ite_mul_ite_mul (S : Finset Site) (w : Site → ℂ) {u v : Site} (huv : u ≠ v) :
    ∏ x ∈ S, w x = (if u ∈ S then w u else 1) * (if v ∈ S then w v else 1) *
      ∏ x ∈ S, (if x = u ∨ x = v then 1 else w x) := by
  rw [← Finset.prod_ite_eq' S u w, ← Finset.prod_ite_eq' S v w, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  by_cases hu : x = u
  · subst hu
    simp [huv]
  · by_cases hv : x = v
    · simp [hv, Ne.symm huv]
    · simp [hu, hv]

/-- **Lee–Yang, multivariate form.** -/
theorem gasMv_ne_zero (Λ : Finset Site) (G : Finset Bond) (hG : G ⊆ bonds Λ) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z : Site → ℂ) (hz : ∀ x ∈ Λ, ‖z x‖ < 1) :
    gasMv Λ G a z ≠ 0 := by
  have ha : |a| ≤ 1 := abs_le.2 ⟨by linarith, ha1⟩
  induction G using Finset.induction_on generalizing z with
  | empty =>
    simp only [gasMv, Finset.filter_empty, Finset.card_empty, pow_zero, mul_one,
      ← Finset.prod_one_add]
    refine Finset.prod_ne_zero_iff.2 fun x hx h0 ↦ ?_
    have : z x = -1 := by linear_combination h0
    have := hz x hx
    simp_all
  | insert b G hb ih =>
    have hbΛ := mem_bonds_iff.1 (hG (Finset.mem_insert_self b G))
    have ih' := ih ((Finset.subset_insert b G).trans hG)
    have huv : b.1 ≠ b.1 + unitVec b.2 := bond_fst_ne_snd b
    obtain ⟨A, B, C, D, hABCD⟩ := exists_biaffine_form Λ.powerset
      (fun S ↦ (∏ x ∈ S, if x = b.1 ∨ x = b.1 + unitVec b.2 then 1 else z x) *
        (a : ℂ) ^ (G.filter fun c ↦ ¬(c.1 ∈ S ↔ c.1 + unitVec c.2 ∈ S)).card)
      (fun S ↦ b.1 ∈ S) (fun S ↦ b.1 + unitVec b.2 ∈ S)
    have key : ∀ s t : ℂ, gasMv Λ G a
        (Function.update (Function.update z b.1 s) (b.1 + unitVec b.2) t) =
        A + B * s + C * t + D * s * t := by
      intro s t
      have := hABCD s t 1
      simp only [ite_self, mul_one, one_mul] at this
      rw [← this, gasMv]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [prod_eq_ite_mul_ite_mul S _ huv, Function.update_self,
        Function.update_of_ne huv, Function.update_self]
      have hp : (∏ x ∈ S, if x = b.1 ∨ x = b.1 + unitVec b.2 then 1 else
          Function.update (Function.update z b.1 s) (b.1 + unitVec b.2) t x) =
          ∏ x ∈ S, if x = b.1 ∨ x = b.1 + unitVec b.2 then 1 else z x := by
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        split_ifs with hx
        · rfl
        · rw [Function.update_of_ne (not_or.1 hx).2, Function.update_of_ne (not_or.1 hx).1]
      rw [hp]
      ring
    have key' : gasMv Λ (insert b G) a z =
        A + a * B * z b.1 + a * C * z (b.1 + unitVec b.2) +
          D * z b.1 * z (b.1 + unitVec b.2) := by
      rw [← hABCD, gasMv]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [prod_eq_ite_mul_ite_mul S _ huv, Finset.filter_insert]
      by_cases h : b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S
      · rw [ite_eq_right (not_not.2 h), ite_eq_left h]
        ring
      · rw [ite_eq_left h, ite_eq_right h,
          Finset.card_insert_of_notMem fun hm ↦ hb (Finset.mem_filter.1 hm).1, pow_succ]
        ring
    rw [key']
    refine asano_step ha (fun s t hs ht ↦ ?_) (hz _ hbΛ.1) (hz _ hbΛ.2)
    rw [← key]
    refine ih' _ fun x hx ↦ ?_
    simp only [Function.update_apply]
    split_ifs
    · exact ht
    · exact hs
    · exact hz x hx

/-- The lattice-gas polynomial of a ferromagnet has no zero in the open unit disc. -/
theorem latticeGasPoly_aeval_ne_zero (Λ : Finset Site) (K : ℝ) (hK : 0 ≤ K) (z : ℂ)
    (hz : ‖z‖ < 1) : Polynomial.aeval z (latticeGasPoly Λ K) ≠ 0 := by
  have h0 : 0 ≤ Real.exp (-2 * K) := (Real.exp_pos _).le
  have h1 : Real.exp (-2 * K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  convert gasMv_ne_zero Λ (bonds Λ) subset_rfl _ h0 h1 (fun _ ↦ z) (fun _ _ ↦ hz) using 1
  rw [latticeGasPoly, map_sum, gasMv]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.aeval_monomial, Finset.prod_const, ← Complex.ofReal_pow, ← Real.exp_natCast_mul,
    Complex.coe_algebraMap, mul_comm, mul_comm (-2 * K)]

end Ising3D
