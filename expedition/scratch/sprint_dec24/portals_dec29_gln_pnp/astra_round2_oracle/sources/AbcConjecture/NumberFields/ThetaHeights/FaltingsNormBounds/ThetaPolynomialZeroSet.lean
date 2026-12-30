module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Charts

public section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

private theorem analyticOnNhd_eval₂_univ {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (hf : ∀ c, AnalyticOnNhd ℂ (f c) Set.univ)
    (Q : MvPolynomial σ L) :
    AnalyticOnNhd ℂ (fun z => eval₂ i (fun c => f c z) Q) Set.univ := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq =>
    simp only [eval₂_add]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p n hp =>
    simp only [eval₂_mul, eval₂_X]
    exact fun z hz => (hp z hz).mul (hf n z hz)

private theorem eval₂Hom_apply_point {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (Q : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q z = eval₂ i (fun c => f c z) Q :=
  eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q

theorem thetaDenominatorsAeOf_holds : ThetaDenominatorsAeOf := by
  intro hAn hNull g M τ hτ L _ i Q hQ
  have hana := analyticOnNhd_eval₂_univ i (fun c z => thetaFunction M τ z c)
    (fun c => hAn g M τ hτ c) Q
  have hne : ∃ z, eval₂ i (fun c => thetaFunction M τ z c) Q ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hQ
    rw [thetaRelations, RingHom.mem_ker]
    funext z
    rw [eval₂Hom_apply_point]
    exact hcon z
  have hzero := hNull g _ hana hne
  rw [ae_iff]
  simpa using hzero

end AbcNumberFields.ThetaHeights
