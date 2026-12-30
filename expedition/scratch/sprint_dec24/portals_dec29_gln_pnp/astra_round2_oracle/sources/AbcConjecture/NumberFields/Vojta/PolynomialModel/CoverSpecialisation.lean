module
public import AbcConjecture.NumberFields.Vojta.PolynomialModel.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.FrameModel
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def Clears (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, evalAt c x dl * v f = evalRoot c x Θ (el f)) →
      evalAt c x dl ^ N * aeval (allValues c x Θ v) g = evalRoot c x Θ a

theorem clears_C (n : ℤ) : Clears dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [evalRoot, Polynomial.eval₂_C]; simp [evalAt]⟩

theorem clears_X (n : (γ ⊕ ι) ⊕ Option Φ) : Clears dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [allValues, evalRoot, evalAt]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [allValues, evalRoot]⟩
  · exact ⟨1, el f, fun S _ c x Θ v hv => by simpa [allValues] using hv f⟩

theorem clears_add {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : Clears dl el g) (hh : Clears dl el h) :
    Clears dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hv => ?_⟩
  have h1 := ha S c x Θ v hv
  have h2 := hb S c x Θ v hv
  simp only [evalRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem clears_mul {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : Clears dl el g) (hh : Clears dl el h) :
    Clears dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hv => ?_⟩
  have h1 := ha S c x Θ v hv
  have h2 := hb S c x Θ v hv
  simp only [evalRoot, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem clears (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Clears dl el g :=
  MvPolynomial.induction_on g (clears_C dl el) (fun _ _ => clears_add dl el)
    (fun _ n hp => clears_mul dl el hp (clears_X dl el n))

theorem evalRoot_modByMonic {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : evalRoot c x Θ W = 0) :
    evalRoot c x Θ (a %ₘ W) = evalRoot c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [evalRoot, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem evalRoot_eq_zero {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, evalAt c x (r.coeff k) = 0) : evalRoot c x Θ r = 0 := by
  have hmap : r.map (evalAt c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [evalRoot, ← Polynomial.eval_map, hmap, Polynomial.eval_zero]

theorem coverSpecialises : CoverSpecialises := by
  unfold CoverSpecialises Satisfies
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hmin hϑ hv hrel hunit hΘ hv' g hg
  rw [relations, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := clears dl el g
  have hK := ha K c x ϑ v hv
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : evalRoot c x ϑ (a %ₘ W) = 0 := (evalRoot_modByMonic c x ϑ a W hϑ).trans hK.symm
  have hcoef := hmin (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : evalRoot c' x' Θ (a %ₘ W) = 0 := evalRoot_eq_zero c' x' Θ _ fun k => hrel _ (hcoef k)
  rw [evalRoot_modByMonic c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end AbcNumberFields.V.FrameModel
