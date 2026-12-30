module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.TowerRelations
public import AbcConjecture.NumberFields.HeightInequalities.Effective.Size.CompanionMatrices
public import AbcConjecture.NumberFields.HeightInequalities.Effective.VojtaInequality.Hypersurface

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Gate
open MvPolynomial AbcNumberFields.V.Rational AbcNumberFields.V.Rational.StagesRelations
open Size.AddMulMatrices (bounded_add bounded_mul bounded_mono)
open FrameVojtaInequalities.HypersurfaceWith (bounded_rename bounded_neg)

namespace StagesWithOfParts

abbrev DegreeMonomials (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (DegreeMonomials σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (DegreeMonomials σ κ) := Fintype.ofFinite _

theorem card_degreeMonomials_le (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (DegreeMonomials σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : DegreeMonomials σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem bounded_monomial {τ : Type} (s : τ →₀ ℕ) : Bounded s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem bounded_X {τ : Type} (i : τ) : Bounded 1 (X i : MvPolynomial τ ℤ) := by
  have h := bounded_monomial (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem bounded_sub {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add hP (bounded_neg hQ)

theorem bounded_liftedRel {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : Bounded g den)
    (hnum : ∀ l, Bounded g (num l)) (ha : a ≤ g) (hE : E ≤ g) (hmon : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : Bounded (2 * g + 4) (liftedRel den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [liftedRel]
    exact bounded_mono (by omega) (bounded_sub (bounded_mul (bounded_rename _ hden) (bounded_X _))
      (bounded_mono (by omega) (bounded_rename _ (hnum l))))
  · cases b
    · simp only [liftedRel]
      exact bounded_mono (by omega) (bounded_sub (bounded_mono (by omega : 1 ≤ 1 + g) (bounded_X _))
        (bounded_mul (bounded_X _) (bounded_rename _ hden)))
    · simp only [liftedRel]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := bounded_monomial ((Finsupp.single (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ Extended α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact bounded_mono (by omega) (bounded_sub (bounded_mono (by omega : 1 ≤ 2 * g + 3) (bounded_X _))
        (bounded_mono (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [liftedRel]
    have h1 := bounded_mul (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ Extended α β μ))
      (bounded_rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_monomial (mon i)))
    have h2 := bounded_mul (bounded_X (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ Extended α β μ))
      (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ Extended α β μ))
    have h3 := bounded_add (bounded_mono (by have := hmon i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (bounded_mono (by omega : 1 + 1 ≤ g + 1) h2)
    exact bounded_mono (by omega) (bounded_sub (bounded_mono (by omega : 1 ≤ g + 1 + 1) (bounded_X _)) h3)

section Levels
variable {G : ℕ → ℕ} {b i j x y : ℕ}

theorem add_le_level (h : Good G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.add_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem mul_le_level (h : Good G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.mul_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem pow_le_level (h : Good G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.pow_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem apply_le_level (h : Good G) (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := h.apply_le hx

end Levels

theorem exponents_le (A W r : ℝ) (d B Q : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j)
    (hB : A ≤ r / 4 * B) (hQ : W * d ≤ r / 4 * ((Q : ℝ) - 1)) (j : ℕ) :
    A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j := by
  simp only [hΓ]
  have hgeom : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have hBnn : (0 : ℝ) ≤ B := by positivity
  have hX : 0 ≤ (B : ℝ) * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        have := mul_le_mul_of_nonneg_right hQ hX
        linarith
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, hgeom]
        ring

theorem sum_exponents_le (B Q d : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j) (hQ : 1 ≤ Q) :
    ∑ j ∈ Finset.range d, Γ j ≤ d * (B * Q ^ d) := by
  calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ j ∈ Finset.range d, B * Q ^ d :=
        Finset.sum_le_sum fun j hj => by
          rw [hΓ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (Finset.mem_range.mp hj).le)
    _ = d * (B * Q ^ d) := by simp

theorem one_le_mul_min {c x y : ℝ} (hx : 1 ≤ c * x) (hy : 1 ≤ c * y) : 1 ≤ c * min x y := by
  rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

theorem one_le_mul_ratio {b g C E d N G : ℕ} {r ρ' : ℝ} (f1 : 1 ≤ b) (f2 : g * (4 * (C + 1)) ≤ b)
    (f3 : 8 * E * d ^ 2 + 1 ≤ b) (f4 : G * (N + 1) ≤ b) (hr : 1 ≤ g * r) (hr0 : 0 < r) (hρ' : 1 ≤ G * ρ')
    (hρ'0 : 0 < ρ') :
    1 ≤ (b : ℝ) * min (min 1 (r / (4 * (C + 1)))) (min (1 / (8 * E * d ^ 2 + 1)) (ρ' / (N + 1))) := by
  refine one_le_mul_min (one_le_mul_min ?_ ?_) (one_le_mul_min ?_ ?_)
  · have : (1 : ℝ) ≤ b := by exact_mod_cast f1
    linarith
  · have h2 : (g : ℝ) * (4 * (C + 1)) ≤ b := by exact_mod_cast f2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 hr0.le
    have h4 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 4 * (C + 1))
    linarith
  · rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast f3
  · have h2 : (G : ℝ) * (N + 1) ≤ b := by exact_mod_cast f4
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    have h5 := mul_le_mul_of_nonneg_right h2 hρ'0.le
    have h6 := mul_le_mul_of_nonneg_left hρ' (by positivity : (0 : ℝ) ≤ N + 1)
    linarith

end StagesWithOfParts

end AbcNumberFields.V.EffectiveHeightInequalities.Gate
