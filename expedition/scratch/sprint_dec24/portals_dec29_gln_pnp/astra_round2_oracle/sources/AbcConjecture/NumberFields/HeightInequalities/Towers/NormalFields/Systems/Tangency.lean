module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Statements
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Homogenisation
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Slopes
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Systems
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.Extra.Towers.Normal.ThetaSize AbcNumberFields.Extra.Towers.Normal.Homog
  AbcNumberFields.Extra.Towers.Normal.Slopes
open Fintype (card)

namespace Tangency

section Eval
variable {κ K : Type} {s : ℕ} [CommRing K] (c : κ → K) (t : Fin s → K) (ϑ : K)

theorem evalRoot_mul (p q : Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalRoot c t ϑ (p * q) = evalRoot c t ϑ p * evalRoot c t ϑ q := Polynomial.eval₂_mul _ _

theorem evalRoot_sum {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalRoot c t ϑ (∑ j ∈ u, p j) = ∑ j ∈ u, evalRoot c t ϑ (p j) := Polynomial.eval₂_finsetSum _ _ _ _

theorem evalRoot_prod {ι : Type} (u : Finset ι) (p : ι → Polynomial (MvPolynomial (κ ⊕ Fin s) ℤ)) :
    evalRoot c t ϑ (∏ j ∈ u, p j) = ∏ j ∈ u, evalRoot c t ϑ (p j) := Polynomial.eval₂_finsetProd _ _ _ _

end Eval

variable {γ σ π : Type} [Fintype γ] [Fintype σ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r)) (emb : γ → π)

def denominator : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  Slopes.lift emb (Polynomial.derivative 𝒮.W * 𝒮.B * ∏ l, 𝒮.A l)

def numerator (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (D : ℕ) (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ l, Slopes.lift emb (homog (pderiv l ρ) 𝒮.A 𝒮.B D) * logNum 𝒮 emb Z l

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (ϑ : K)

omit [Fintype γ] in
theorem evalRoot_denominator : evalRoot p t ϑ (denominator 𝒮 emb) = evalRoot (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) *
    evalRoot (p ∘ emb) t ϑ 𝒮.B * ∏ l, evalRoot (p ∘ emb) t ϑ (𝒮.A l) := by
  rw [denominator, Slopes.evalRoot_lift, evalRoot_mul, evalRoot_mul, evalRoot_prod]

theorem evalRoot_numerator (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hB : evalRoot (p ∘ emb) t ϑ 𝒮.B ≠ 0)
    (hW : evalRoot (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) (hA : ∀ l, evalRoot (p ∘ emb) t ϑ (𝒮.A l) ≠ 0) :
    evalRoot p t ϑ (numerator 𝒮 emb ρ D Z) = evalRoot (p ∘ emb) t ϑ 𝒮.B ^ (D + 2) *
      evalRoot (p ∘ emb) t ϑ (Polynomial.derivative 𝒮.W) * ∑ l, aeval (𝒮.coord (p ∘ emb) t ϑ) (pderiv l ρ) *
        (𝒮.coord (p ∘ emb) t ϑ l * 𝒮.logSlope (p ∘ emb) t ϑ (fun k => evalAt p t (Z k)) l) := by
  rw [numerator, evalRoot_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hH : evalRoot (p ∘ emb) t ϑ (homog (pderiv l ρ) 𝒮.A 𝒮.B D) =
      evalRoot (p ∘ emb) t ϑ 𝒮.B ^ D * aeval (𝒮.coord (p ∘ emb) t ϑ) (pderiv l ρ) :=
    eval₂_homog (evalAt (p ∘ emb) t) ϑ _ _ _ (hD l) hB
  rw [evalRoot_mul, Slopes.evalRoot_lift, hH, eval_logNum 𝒮 emb p t ϑ Z l hW (hA l) hB, Sheet.coord]
  field_simp
  ring


theorem tangential_iff (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) {D : ℕ} (hD : ∀ l, (pderiv l ρ).totalDegree ≤ D)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) :
    (𝒮.Regular (p ∘ emb) t ϑ → ∑ l, aeval (𝒮.coord (p ∘ emb) t ϑ) (pderiv l ρ) *
      (𝒮.coord (p ∘ emb) t ϑ l * 𝒮.logSlope (p ∘ emb) t ϑ (fun k => evalAt p t (Z k)) l) = 0) ↔
    (evalRoot (p ∘ emb) t ϑ 𝒮.W = 0 → evalRoot p t ϑ (denominator 𝒮 emb) ≠ 0 →
      evalRoot p t ϑ (numerator 𝒮 emb ρ D Z) = 0) := by
  constructor
  · intro h hW0 hden
    rw [evalRoot_denominator] at hden
    obtain ⟨hWB, hA⟩ := mul_ne_zero_iff.mp hden
    obtain ⟨hW, hB⟩ := mul_ne_zero_iff.mp hWB
    rw [Finset.prod_ne_zero_iff] at hA
    rw [evalRoot_numerator 𝒮 emb p t ϑ ρ hD Z hB hW fun l => hA l (Finset.mem_univ l),
      h ⟨hW0, hW, fun l => div_ne_zero (hA l (Finset.mem_univ l)) hB⟩, mul_zero]
  · rintro h ⟨hW0, hW, hc⟩
    by_cases hB : evalRoot (p ∘ emb) t ϑ 𝒮.B = 0
    · exact Finset.sum_eq_zero fun l _ => absurd (by rw [Sheet.coord, hB, div_zero]) (hc l)
    have hA : ∀ l, evalRoot (p ∘ emb) t ϑ (𝒮.A l) ≠ 0 := fun l => (div_ne_zero_iff.mp (hc l)).1
    have hnum := h hW0 (by
      rw [evalRoot_denominator]
      exact mul_ne_zero (mul_ne_zero hW hB) (Finset.prod_ne_zero_iff.mpr fun l _ => hA l))
    rw [evalRoot_numerator 𝒮 emb p t ϑ ρ hD Z hB hW hA] at hnum
    exact (mul_eq_zero.mp hnum).resolve_left (mul_ne_zero (pow_ne_zero _ hB) hW)

theorem cube_facts {x k : ℕ} (hx : 1 ≤ x) (hk : k ≤ x) :
    1 ≤ x ^ 3 ∧ x ≤ x ^ 3 ∧ x * x ≤ x ^ 3 ∧ k * x ≤ x ^ 3 ∧ k * (k * x) ≤ x ^ 3 ∧ x * (x * x) = x ^ 3 := by
  have h2 : x * x ≤ x ^ 3 :=
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := Nat.mul_le_mul_left _ hx
      _ = x ^ 3 := by ring
  have h1 : x ≤ x * x := Nat.le_mul_of_pos_right _ hx
  have hkx : k * x ≤ x * x := Nat.mul_le_mul_right _ hk
  refine ⟨hx.trans (h1.trans h2), h1.trans h2, h2, hkx.trans h2, ?_, by ring⟩
  calc k * (k * x) ≤ x * (x * x) := Nat.mul_le_mul hk hkx
    _ = x ^ 3 := by ring

omit [Fintype γ] in
theorem sized_denominator (hemb : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (hW : Sized x x 𝒮.W) (hB : Sized x x 𝒮.B) (hA : ∀ l, Sized x x (𝒮.A l)) :
    Sized (128 * x ^ 3) (128 * x ^ 3) (denominator 𝒮 emb) := by
  have hprod : Sized (card (σ ⊕ Fin r) * x) (card (σ ⊕ Fin r) * (x + card (σ ⊕ Fin r) * x + 1))
      (∏ l, 𝒮.A l) := by
    have h := many_prod_pow 𝒮.A hA (fun _ => 1) Finset.univ
    simp only [pow_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
    exact h
  have h := Slopes.sized_lift hemb (sized_mul (sized_mul (sized_derivative hW) hB) hprod)
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := cube_facts (by omega) hl
  refine sized_mono h ?_ ?_
  · linarith
  · nlinarith

theorem sized_numerator (hemb : Function.Injective emb) {x : ℕ} (hx : 2 ≤ x) (hγ : card γ ≤ x) (hs : s ≤ x)
    (hl : card (σ ⊕ Fin r) ≤ x) (ρ : MvPolynomial (σ ⊕ Fin r) ℤ) (hρ : Bounded x ρ)
    (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (hZ : ∀ k, Bounded x (Z k)) (hW : Sized x x 𝒮.W)
    (hB : Sized x x 𝒮.B) (hA : ∀ l, Sized x x (𝒮.A l)) :
    Sized (128 * x ^ 3) (128 * x ^ 3) (numerator 𝒮 emb ρ (2 * x) Z) := by
  have hterm : ∀ l ∈ (Finset.univ : Finset (σ ⊕ Fin r)), Sized (2 * x * x + 3 * x)
      (2 * x * (x + 2 * x * x + 1) + 2 * x + (9 * x + 5 + (card γ + s)) + (2 * x * x + 1))
      (Slopes.lift emb (homog (pderiv l ρ) 𝒮.A 𝒮.B (2 * x)) * logNum 𝒮 emb Z l) := fun l _ =>
    sized_mul (Slopes.sized_lift hemb (sized_homog (pderiv l ρ) (BoundedLaws.bounded_pderiv hρ l) 𝒮.A 𝒮.B hA hB))
      (sized_logNum 𝒮 hemb hZ hW hB l (hA l))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cube_facts (by omega) hl
  refine sized_mono (sized_sum _ _ hterm) ?_ ?_
  · nlinarith
  · rw [Finset.card_univ]
    nlinarith

theorem mul_cube_le_of_fair {a g : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) : 128 * (a + g + 2) ^ 3 ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  have hx : 2 ≤ a + g + 2 := by omega
  calc 128 * (a + g + 2) ^ 3 ≤ (a + g + 2) ^ 7 * (a + g + 2) ^ 3 :=
        Nat.mul_le_mul_right _ ((show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_left hx 7))
    _ = (a + g + 2) ^ 10 := by ring
    _ ≤ (a + g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end Tangency

open Tangency in
theorem tangentialNumerator : TangentialNumerator := by
  intro a G hG γ σ _ _ _ s r n g 𝒮 ρ hs ha hn hS b i
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := hS
  have hl : card (σ ⊕ Fin r) ≤ a := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (Nat.succ_ne_zero _) _).trans ha)
  have hσ : card σ ≤ a := by
    rw [Fintype.card_sum] at hl
    omega
  have hemb : Function.Injective (Sum.inl : γ → γ ⊕ WitnessIdx γ σ s r n) := Sum.inl_injective
  let Z : γ ⊕ Fin s → MvPolynomial ((γ ⊕ WitnessIdx γ σ s r n) ⊕ Fin s) ℤ :=
    Sum.elim (fun k => X (Sum.inl (Sum.inr (Sum.inl (b, k))))) 0
  have hZ : ∀ k, Bounded (a + g + 2) (Z k) := by
    rintro (k | k)
    · exact BoundedLaws.bounded_mono (by omega) (BoundedLaws.bounded_X _)
    · exact BoundedLaws.bounded_zero _
  have hx : 2 ≤ a + g + 2 := by omega
  have hW' : Sized (a + g + 2) (a + g + 2) 𝒮.W := sized_mono hW (by omega) (by omega)
  have hB' : Sized (a + g + 2) (a + g + 2) 𝒮.B := sized_mono hB (by omega) (by omega)
  have hA' : ∀ l, Sized (a + g + 2) (a + g + 2) (𝒮.A l) := fun l => sized_mono (hA l) (by omega) (by omega)
  have hG' := mul_cube_le_of_fair (g := g) hG
  refine ⟨denominator 𝒮 Sum.inl, numerator 𝒮 Sum.inl (ρ i) (2 * (a + g + 2)) Z,
    sized_mono (sized_denominator 𝒮 Sum.inl hemb hx (by omega) hW' hB' hA') hG' hG',
    sized_mono (sized_numerator 𝒮 Sum.inl hemb hx (by omega) (by omega) (by omega) (ρ i)
      (BoundedLaws.bounded_mono (by omega) (hρ i)) Z hZ hW' hB' hA') hG' hG', ?_⟩
  intro S _ S' _ _ c u t ϑ
  have hD : ∀ l, (pderiv l (ρ i)).totalDegree ≤ 2 * (a + g + 2) := fun l =>
    (BoundedLaws.totalDegree_pderiv_le _ _).trans ((hρ i).1.trans (by omega))
  have hz : (fun k => evalAt (algebraMap S S' ∘ Sum.elim c u) t (Z k)) = Sum.elim (algebraMap S S' ∘ dirOf u b) 0 := by
    funext k
    rcases k with k | k <;> simp [Z, evalAt, dirOf]
  have h := tangential_iff 𝒮 Sum.inl (algebraMap S S' ∘ Sum.elim c u) t ϑ (ρ i) hD Z
  rw [hz] at h
  exact h

end AbcNumberFields.Extra.Towers.Normal.Systems
