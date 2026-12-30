import PCurvature.Frobenius.Semistability.ShortRows

namespace PCurvatureTheory.Frob
open Polynomial Filter

variable {R ι κ : Type} [CommRing R] [IsDomain R] [Algebra.IsAlgebraic ℤ R] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b : ℕ}

theorem eventually_det_ne_zero (T' : Framed R ι κ m b)
    (h : ∃ᶠ p in atTop, ∃ (k : Type) (_ : Field k) (_ : CharP k p) (f : R →+* k) (T : _) (G : _), Cartier p T (T'.map f) G ∧ G.det ≠ 0) :
    ∃ D, ∀ᶠ p in atTop, ∀ (k : Type) [Field k] [CharP k p] (f : R →+* k) (T : Framed k ι κ m b) G W,
      IrredBelow T.toSys D W → Cartier p T (T'.map f) G → G.det ≠ 0 := by
  use Fintype.card ι * (b * (Fintype.card κ + 1))
  filter_upwards [eventually_ne_atTop 0, (Set.finite_le_nat (Fintype.card ι)).eventually_all.2 fun n _ =>
    Stable.eventually_semistable T' h n (n * ((b + 1) * (2 * b + 1)))] with p hp ss k _ _ f T G W irr hG z
  obtain ⟨u, hu, deg, e⟩ := Stable.exists_row hp hG z fun n hn => ss n hn k f
  exact hu (Stable.eq_zero_of_irred irr hG.ne_zero hG.horizontal deg e)

end PCurvatureTheory.Frob
