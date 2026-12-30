import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ExplicitConstants
import AbcConjecture.NumberFields.HeightInequalities.Vojta.OnePlace.LogarithmicProductFormula
import AbcConjecture.NumberFields.HeightInequalities.Vojta.OnePlace.HeightLemmas
import AbcConjecture.NumberFields.Vojta.RationalFunctions.Houses
import AbcConjecture.NumberFields.AllDegrees.ElementaryBounds.ThresholdLaws

noncomputable section
namespace AbcNumberFields.Extra.AllPoints
open NumberField Module AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.UniformInequality (lh)
open AbcVojtaHyperbolicity (ht)

namespace MergeWithOf

variable {F : Type} [Field F] [NumberField F]

theorem one_le_fieldError (F : Type) [Field F] [NumberField F] : 1 ≤ fieldError F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h1 : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg hd
  have h2 := logRootDisc_nonneg F
  unfold fieldError
  nlinarith

theorem ht_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h := Height.logHeight₁_mul_le x y
  rw [← Vojta.Merge.HeightFacts.finrank_mul_ht, ← Vojta.Merge.HeightFacts.finrank_mul_ht,
    ← Vojta.Merge.HeightFacts.finrank_mul_ht, ← mul_add] at h
  exact le_of_mul_le_mul_left h hd

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h := Height.logHeight₁_pow x n
  rw [← Vojta.Merge.HeightFacts.finrank_mul_ht, ← Vojta.Merge.HeightFacts.finrank_mul_ht] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (ht_mul_le x y⁻¹).trans_eq (by rw [(Vojta.Merge.heightFacts F).1 y])

theorem logHouse_mul_le₅ (x y : 𝓞 F) : lh (x * y) ≤ lh x + lh y := ((AbcNumberFields.V.Rational.houseLaws F).2 x y).1

theorem logHouse_nonneg₅ (x : 𝓞 F) : 0 ≤ lh x := ((AbcNumberFields.V.Rational.houseLaws F).2 x x).2.2.2.1

theorem logHouse_pow_le₃ (x : 𝓞 F) (n : ℕ) : lh (x ^ n) ≤ n * lh x := by
  induction n with
  | zero =>
    have h := ((AbcNumberFields.V.Rational.houseLaws F).2 x x).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one] at h
    simp [h, AbcNumberFields.lp]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [logHouse_mul_le₅ (x ^ n) x]

theorem logHouse_sum_le₃ {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, lh (g i) ≤ B) :
    lh (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((AbcNumberFields.V.Rational.houseLaws F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, AbcNumberFields.lp, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((AbcNumberFields.V.Rational.houseLaws F).2 (g a) (∑ i ∈ s, g i)).2.1
    push_cast
    have h4 : max (lh (g a)) (lh (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith [s.card.cast_nonneg (α := ℝ)]) h2
    linarith

theorem support_log_finite {x : F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h
  apply hw
  simp only at h ⊢
  rw [h, Real.log_one]

theorem mul_four_le {a b e g A' s c' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A') (hb : 0 ≤ b) (hb' : b ≤ s) (he : 0 ≤ e)
    (he' : e ≤ s) (hg : 0 ≤ g) (hg' : g ≤ c') : a * b * e * g ≤ A' * s ^ 2 * c' := by
  have h1 : a * b ≤ A' * s := mul_le_mul ha' hb' hb (ha.trans ha')
  have h2 : a * b * e ≤ A' * s * s := mul_le_mul h1 he' he (by nlinarith)
  have h3 : a * b * e * g ≤ A' * s * s * c' :=
    mul_le_mul h2 hg' hg (mul_nonneg (mul_nonneg (ha.trans ha') (hb.trans hb')) (hb.trans hb'))
  linarith


theorem finitePlace_pos (w : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < w x :=
  (by positivity : 0 ≤ w x).lt_of_ne (Ne.symm (by simpa using hx))

omit [NumberField F] in
theorem infinitePlace_pos (v : InfinitePlace F) {x : F} (hx : x ≠ 0) : 0 < v x :=
  (by positivity : 0 ≤ v x).lt_of_ne (Ne.symm (by simpa using hx))

theorem finsum_log_le {φ : Type} [Fintype φ] (A : ℕ) (R : ℝ) {U Θ : F} {n β : φ → F} (b : FinitePlace F → φ)
    (hU : U ≠ 0) (hΘ : Θ ≠ 0) (hn : ∀ f, n f ≠ 0) (hβ : ∀ f, β f ≠ 0)
    (hdiv : ∀ w : FinitePlace F, w (U * (n (b w) ^ A / (β (b w) * Θ))) ≤ 1)
    (hfin : ∀ f (S : Finset (FinitePlace F)), (∀ w ∈ S, b w = f) → ∑ w ∈ S, -Real.log (w (n f)) ≤ R) :
    ∑ᶠ w : FinitePlace F, Real.log (w U) ≤
      A * (Fintype.card φ * R) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) +
        ∑ᶠ w : FinitePlace F, Real.log (w Θ) := by
  classical
  set S : Finset (FinitePlace F) := (support_log_finite hU).toFinset ∪ (support_log_finite hΘ).toFinset ∪
    Finset.univ.biUnion fun f => (support_log_finite (hβ f)).toFinset with hS
  have hsU : Function.support (fun w : FinitePlace F => Real.log (w U)) ⊆ S := fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)))
  have hsΘ : Function.support (fun w : FinitePlace F => Real.log (w Θ)) ⊆ S := fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw)))
  have hsβ : Function.support (fun w : FinitePlace F => Real.log (w (β (b w)))) ⊆ S := fun w hw =>
    Finset.mem_coe.2 (by
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b w, Finset.mem_univ _,
        (Set.Finite.mem_toFinset (support_log_finite (hβ (b w)))).2 hw⟩))
  rw [finsum_eq_sum_of_support_subset _ hsU, finsum_eq_sum_of_support_subset _ hsβ,
    finsum_eq_sum_of_support_subset _ hsΘ]
  have hpt : ∀ w : FinitePlace F, Real.log (w U) ≤
      -(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ) := fun w => by
    have h1 := hdiv w
    have hU' := finitePlace_pos w hU
    have hn' := finitePlace_pos w (hn (b w))
    have hβ' := finitePlace_pos w (hβ (b w))
    have hΘ' := finitePlace_pos w hΘ
    simp only [map_mul, map_div₀, map_pow] at h1
    have h2 : Real.log (w U * (w (n (b w)) ^ A / (w (β (b w)) * w Θ))) ≤ 0 :=
      Real.log_nonpos (by positivity) h1
    rw [Real.log_mul hU'.ne' (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hβ'.ne' hΘ'.ne'] at h2
    linarith
  have hsum : -∑ w ∈ S, Real.log (w (n (b w))) ≤ Fintype.card φ * R := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_fiberwise S b]
    calc ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n (b w)))
        = ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n f)) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2]
      _ ≤ ∑ _f : φ, R := Finset.sum_le_sum fun f _ => hfin f _ fun w hw => (Finset.mem_filter.1 hw).2
      _ = Fintype.card φ * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc ∑ w ∈ S, Real.log (w U)
      ≤ ∑ w ∈ S, (-(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ)) :=
        Finset.sum_le_sum fun w _ => hpt w
    _ = A * -∑ w ∈ S, Real.log (w (n (b w))) + ∑ w ∈ S, Real.log (w (β (b w))) +
        ∑ w ∈ S, Real.log (w Θ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    _ ≤ A * (Fintype.card φ * R) + ∑ w ∈ S, Real.log (w (β (b w))) + ∑ w ∈ S, Real.log (w Θ) := by
        gcongr

theorem constants_le {A k p c E J : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hp : 0 ≤ p) (hc : 0 ≤ c) (hE : 1 ≤ E)
    (hEJ : E ≤ J) :
    p * (A * ((k * c + 2) * J) + c * J + ((p + 2) * E + A * ((k * c + 2) * J) + (p * c + 2) * J + p) +
        (p * c + 2) * J) + (p + 5) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (k * c + 2) * J ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (p + 2) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      4 * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E ∧
      (p + 2) * E + 2 * A * p * E + 2 * A ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E := by
  set K := (A + 2) * (k + p + 2) ^ 2 * (c + 1) with hK
  have hJ0 : 0 ≤ J := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hA' : A ≤ A + 2 := by linarith
  have h1A : (1 : ℝ) ≤ A + 2 := by linarith
  have hks : k ≤ k + p + 2 := by linarith
  have hps : p ≤ k + p + 2 := by linarith
  have h1s : (1 : ℝ) ≤ k + p + 2 := by linarith
  have hcc : c ≤ c + 1 := by linarith
  have h1c : (1 : ℝ) ≤ c + 1 := by linarith
  have m1 := mul_four_le hA hA' hp hps hk hks hc hcc
  have m2 := mul_four_le hA hA' hp hps zero_le_one h1s zero_le_one h1c
  have m3 := mul_four_le zero_le_one h1A hp hps zero_le_one h1s hc hcc
  have m4 := mul_four_le zero_le_one h1A hp hps hp hps zero_le_one h1c
  have m5 := mul_four_le zero_le_one h1A hp hps hp hps hc hcc
  have m6 := mul_four_le zero_le_one h1A hp hps zero_le_one h1s zero_le_one h1c
  have m7 := mul_four_le zero_le_one h1A zero_le_one h1s zero_le_one h1s zero_le_one h1c
  have m8 := mul_four_le zero_le_one h1A hk hks zero_le_one h1s hc hcc
  rw [← hK] at m1 m2 m3 m4 m5 m6 m7 m8
  have e1 : p * (p + 2) * E ≤ p * (p + 2) * J := mul_le_mul_of_nonneg_left hEJ (by positivity)
  have e2 : (p + 5) * E ≤ (p + 5) * J := mul_le_mul_of_nonneg_left hEJ (by positivity)
  have e3 : p * p ≤ p * p * J := le_mul_of_one_le_right (by positivity) (by linarith)
  have e4 : (p + 2) * E ≤ (p + 2) * J := mul_le_mul_of_nonneg_left hEJ (by positivity)
  have e5 : 2 * A ≤ 2 * A * E := le_mul_of_one_le_right (by positivity) hE
  have j1 := mul_le_mul_of_nonneg_right m1 hJ0
  have j2 := mul_le_mul_of_nonneg_right m2 hJ0
  have j3 := mul_le_mul_of_nonneg_right m3 hJ0
  have j4 := mul_le_mul_of_nonneg_right m4 hJ0
  have j5 := mul_le_mul_of_nonneg_right m5 hJ0
  have j6 := mul_le_mul_of_nonneg_right m6 hJ0
  have j7 := mul_le_mul_of_nonneg_right m7 hJ0
  have j8 := mul_le_mul_of_nonneg_right m8 hJ0
  have f2 := mul_le_mul_of_nonneg_right m2 hE0
  have f6 := mul_le_mul_of_nonneg_right m6 hE0
  have f7 := mul_le_mul_of_nonneg_right m7 hE0
  have g2 : A * 1 * 1 * 1 ≤ K := mul_four_le hA hA' zero_le_one h1s zero_le_one h1s zero_le_one h1c
  have g2' := mul_le_mul_of_nonneg_right g2 hE0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end MergeWithOf

open MergeWithOf in
theorem mergeWithOf : MergeWithOf := by
  classical
  intro hden hdom hcom ζ φ _ _ A C F _ _ J z β a b hJ hz hβ hzb hza
  have hE1 := one_le_fieldError F
  have hJ1 : 1 ≤ J := hE1.trans hJ
  have hJ0 : 0 ≤ J := by linarith
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have hCc : C ≤ max C 0 := le_max_left _ _
  have hd0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hzc : ∀ f i, ht (z f i) ≤ max C 0 * J := fun f i => (hz f i).trans (mul_le_mul_of_nonneg_right hCc hJ0)
  have hβc : ∀ f, ht (β f) ≤ max C 0 * J := fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right hCc hJ0)
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = ((Fintype.card ζ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have hνz : ∀ f, ∑ i, ht (z f i) + 2 * fieldError F ≤ ν := fun f => by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hzc f i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν]; nlinarith
  choose n w hnw hninf hnfin using fun f => hden F ζ (z f) ν (hνz f)
  have hn0 : ∀ f s, (n f s : F) ≠ 0 := fun f s h => (hnw f s).1 (by exact_mod_cast h)
  obtain ⟨y, hy, hydom⟩ := hdom F φ fun f => (n f true : F) ^ A / β f
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * n f true ^ A / β f := ⟨_, rfl⟩
  have hΘx : ∑ f', (y f' : F) * ((n f' true : F) ^ A / β f') = Θ := by
    rw [hΘ]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hx0 : ∀ f, (n f true : F) ^ A / β f ≠ 0 := fun f => div_ne_zero (pow_ne_zero _ (hn0 f true)) (hβ f).1
  have hΘ0 : Θ ≠ 0 := by
    intro h0
    have h := hydom v₀ (a v₀)
    rw [hΘx, h0, map_zero] at h
    exact (infinitePlace_pos v₀ (hx0 (a v₀))).not_ge h
  obtain ⟨g, U, M, μ, hU0, hM0, hMlh, hlist, hMeq, hUdiv⟩ :=
    hcom F φ fun f => (n f false : F) ^ A / (β f * Θ)
  have hU0' : (U : F) ≠ 0 := fun h => hU0 (by exact_mod_cast h)
  obtain ⟨ν₀, hν₀⟩ : ∃ x : ℝ, x = ((Fintype.card φ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have hν₀β : ∑ f, ht ((β f)⁻¹) + 2 * fieldError F ≤ ν₀ := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((Vojta.Merge.heightFacts F).1 (β f)).trans_le (hβc f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν₀]; nlinarith
  obtain ⟨D, q, hDq, -, -⟩ := hden F φ (fun f => (β f)⁻¹) ν₀ hν₀β
  have hD0 : (D true : F) ≠ 0 := fun h => (hDq true).1 (by exact_mod_cast h)
  have hNum : ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) = D true * Θ := by
    rw [hΘ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    have hqf : ((q true f : 𝓞 F) : F) = D true * (β f)⁻¹ := ((hDq true).2.2 f).1
    show (y f : F) * (n f true : F) ^ A * (q true f : F) = _
    rw [hqf]
    field_simp [(hβ f).1]
  have hνν₀ : 0 ≤ (Fintype.card φ + 2 : ℝ) * fieldError F + A * ν + ν₀ := by
    have : 0 ≤ ν₀ := by rw [hν₀]; positivity
    have : 0 ≤ ν := by rw [hν]; positivity
    have : 0 ≤ fieldError F := by linarith
    positivity
  have hlhNum : lh (∑ f, y f * n f true ^ A * q true f) ≤
      ((Fintype.card φ + 2 : ℝ) * fieldError F + A * ν + ν₀) + Fintype.card φ := by
    have h := logHouse_sum_le₃ Finset.univ (fun f => y f * n f true ^ A * q true f) hνν₀ fun f _ => by
      have h1 := logHouse_mul_le₅ (y f * n f true ^ A) (q true f)
      have h2 := logHouse_mul_le₅ (y f) (n f true ^ A)
      have h3 := logHouse_pow_le₃ (n f true) A
      have h4 : (A : ℝ) * lh (n f true) ≤ A * ν := mul_le_mul_of_nonneg_left (hnw f true).2.1 (Nat.cast_nonneg A)
      linarith [(hy f), ((hDq true).2.2 f).2]
    rwa [Finset.card_univ] at h
  have hhtΘ : ht Θ ≤ ((Fintype.card φ + 2 : ℝ) * fieldError F + A * ν + ν₀ + Fintype.card φ) + ν₀ := by
    have hq : Θ = ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) / D true := by
      rw [hNum]; field_simp
    rw [hq]
    have h1 := ht_div_le ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) (D true : F)
    have h2 := AbcNumberFields.V.Rational.height_le_logHouse (∑ f, y f * n f true ^ A * q true f)
    have h3 := AbcNumberFields.V.Rational.height_le_logHouse (D true)
    linarith [(hDq true).2.1]
  have hhtx : ∀ f, ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + ht Θ := fun f => by
    have h1 := ht_div_le ((n f false : F) ^ A) (β f * Θ)
    have h2 := ht_mul_le (β f) Θ
    rw [ht_pow] at h1
    have h3 : (A : ℝ) * ht (n f false : F) ≤ A * ν := mul_le_mul_of_nonneg_left
      ((AbcNumberFields.V.Rational.height_le_logHouse _).trans (hnw f false).2.1) (Nat.cast_nonneg A)
    linarith [hβc f]
  have hsumx : ∑ f, ht ((n f false : F) ^ A / (β f * Θ)) + (Fintype.card φ + 5) * fieldError F ≤
      Fintype.card φ * (A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * fieldError F + A * ν + ν₀ +
        Fintype.card φ) + ν₀)) + (Fintype.card φ + 5) * fieldError F := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      (show ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * fieldError F +
        A * ν + ν₀ + Fintype.card φ) + ν₀) by linarith [hhtx f, hhtΘ])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨hK1, hK2, hK3, hK4, hK5⟩ := constants_le (Nat.cast_nonneg A) (Nat.cast_nonneg (Fintype.card ζ))
    (Nat.cast_nonneg (Fintype.card φ)) hc0 hE1 hJ
  have hNK : 100 * ((A + 2) * ((Fintype.card ζ : ℝ) + Fintype.card φ + 2) ^ 2 * (max C 0 + 1)) ≤
      (mergeConstant ζ φ A C : ℝ) := by
    unfold mergeConstant
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  have hNJ := mul_le_mul_of_nonneg_right hNK hJ0
  have hNE := mul_le_mul_of_nonneg_right hNK (by linarith : (0 : ℝ) ≤ fieldError F)
  have hlistJ : ∀ x ∈ U :: μ :: (Finset.univ.toList.map g), lh x ≤ mergeConstant ζ φ A C * J := fun x hx => by
    have h := hlist x hx
    rw [hν, hν₀] at hsumx
    linarith
  have hlhU := hlistJ U List.mem_cons_self
  have hlhμ := hlistJ μ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hlhg : ∀ f, lh (g f) ≤ mergeConstant ζ φ A C * J := fun f => hlistJ (g f)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, Finset.mem_toList.2 (Finset.mem_univ f), rfl⟩)))
  have hinf : ∀ v : InfinitePlace F, A * (ν - 2) - Real.log (v (β (a v))) ≤ Real.log (v Θ) := fun v => by
    have h := hydom v (a v)
    rw [hΘx] at h
    have hnv := infinitePlace_pos v (hn0 (a v) true)
    have hβv := infinitePlace_pos v (hβ (a v)).1
    simp only [map_div₀, map_pow] at h
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) hβv.ne', Real.log_pow] at h1
    have h2 : (A : ℝ) * (ν - 2) ≤ A * Real.log (v (n (a v) true : F)) :=
      mul_le_mul_of_nonneg_left (hninf (a v) v fun i => hza v i) (Nat.cast_nonneg A)
    linarith
  have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hsumΘ : (finrank ℚ F : ℝ) * (A * (ν - 2)) - ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) ≤
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg (v.mult))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult] at h
    linarith
  have hfinU := finsum_log_le A (finrank ℚ F * (2 * fieldError F)) b hU0' hΘ0 (fun f => hn0 f false)
    (fun f => (hβ f).1) (fun w => hUdiv w (b w))
    (fun f S hS => hnfin f S fun w hw i => by have h := hzb w i; rwa [hS w hw] at h)
  have hPU := Vojta.Merge.productFormulaLog F (U : F) hU0'
  have hPΘ := Vojta.Merge.productFormulaLog F Θ hΘ0
  have hlp : AbcNumberFields.lp (Algebra.norm ℤ U) = ∑ v : InfinitePlace F, v.mult * Real.log (v (U : F)) :=
    ((AbcNumberFields.V.Rational.houseLaws F).2 U U).2.2.2.2.2.2.2.1 hU0
  have hkey : AbcNumberFields.V.orderSum β a b ≤ AbcNumberFields.lp (Algebra.norm ℤ U) - finrank ℚ F * A * ν + 2 * finrank ℚ F * A +
      2 * A * Fintype.card φ * finrank ℚ F * fieldError F := by
    unfold AbcNumberFields.V.orderSum
    linarith
  have hdivd : AbcNumberFields.V.orderSum β a b / finrank ℚ F ≤ AbcNumberFields.lp (Algebra.norm ℤ U) / finrank ℚ F - A * ν + 2 * A +
      2 * A * Fintype.card φ * fieldError F := by
    rw [div_le_iff₀ hd0]
    have e : AbcNumberFields.lp (Algebra.norm ℤ U) / finrank ℚ F * finrank ℚ F = AbcNumberFields.lp (Algebra.norm ℤ U) :=
      div_mul_cancel₀ _ hd0.ne'
    linarith
  refine ⟨n, w, y, g, U, M, μ, ν, (Fintype.card φ + 2) * fieldError F, fun f s => hnw f s,
    fun f => ⟨hy f, hlhg f⟩, ?_, ?_, hU0, hlhU, hM0, ?_, hlhμ, ?_, ?_, ?_⟩
  · rw [hν]; linarith
  · linarith
  · linarith
  · rw [← hΘ]; exact hΘ0
  · rw [← hΘ, hMeq]
    have h : (∑ f, (g f : F) * ((n f false : F) ^ A / (β f * Θ))) * Θ = ∑ f, (g f : F) * n f false ^ A / β f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp [(hβ f).1, hΘ0]
    rw [← h]; ring
  · unfold AbcNumberFields.DegreeFree.logNorm
    linarith

end AbcNumberFields.Extra.AllPoints
