import PCurvature.Basic.Denominators.DividedDerivatives
import PCurvature.Basic.Denominators.IntegralityByValuations

namespace PCurvatureTheory.Zero.Large
open Polynomial Filter IsLocalRing
variable {F R ι : Type*} [Field F] [CommRing R] [Fintype ι] [DecidableEq ι] {p : ℕ}

theorem inv_mem (O : ValuationSubring F) [CharP (ResidueField O) p] {m : ℕ} (h : ¬ p ∣ m) : (m : F)⁻¹ ∈ O := by
  obtain ⟨u, hu⟩ := ((residue_ne_zero_iff_isUnit (m : O)).1 (by rwa [map_natCast, Ne, CharP.cast_eq_zero_iff _ p])).exists_right_inv
  rw [inv_eq_of_mul_eq_one_right (b := (u : F)) (by simpa using congr(($hu : F)))]
  exact u.2

theorem mem_of_integral [CharZero F] (O : ValuationSubring F) [CharP (ResidueField O) p] {m : ℕ} (h : ¬ p ∣ m) {x : F}
    (hx : IsIntegral ℤ (m * x)) : x ∈ O := by
  have m0 : m ≠ 0 := by rintro rfl; simp at h
  simpa [m0] using mul_mem (inv_mem O h) (Den.int_iff.1 hx O)

theorem eventually_mem [NumberField F] (f : F[X]) :
    ∀ᶠ p : ℕ in atTop, ∀ O : ValuationSubring F, CharP (ResidueField O) p → ∀ j, f.coeff j ∈ O := by
  obtain ⟨M, pos, h⟩ := Den.exists_int_poly (f := f) fun _ => (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic _)
  filter_upwards [eventually_gt_atTop M] with p hp O _ j
  exact mem_of_integral O (Nat.not_dvd_of_pos_of_lt pos hp) (h j)

theorem factorial_eq (hp : p.Prime) {i : ℕ} (hi : i < p ^ 2) : ∃ m, ¬ p ∣ m ∧ i.factorial = p ^ (i / p) * m := by
  have : i.factorial.factorization p = i / p := by
    simpa using Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' two_ne_zero hi)
  exact ⟨_, Nat.not_dvd_ordCompl hp i.factorial_ne_zero, by rw [← this, Nat.ordProj_mul_ordCompl_eq_self]⟩

theorem higher_mem (S : Sys R ι) (Λ : Subring R) (hu : ∃ u ∈ Λ, S.q.coeff 0 * u = 1) (hq : ∀ j, S.q.coeff j ∈ Λ)
    (hA : ∀ a b j, (S.A a b).coeff j ∈ Λ) (hp : p.Prime) (h : ∀ a b j, ∃ c ∈ Λ, (higher S.q S.A p a b).coeff j = p * c) (i a b j) :
    ∃ c ∈ Λ, (higher S.q S.A i a b).coeff j = p ^ (i / p) * c := by
  have lift (f : R[X]) (h : ∀ j, f.coeff j ∈ Λ) : ∃ g : Λ[X], g.map Λ.subtype = f :=
    (mem_lifts f).1 ((lifts_iff_coeff_lifts f).2 fun j => ⟨⟨_, h j⟩, rfl⟩)
  obtain ⟨q, eq⟩ := lift _ hq
  choose A eA using fun a b => lift _ (hA a b)
  obtain ⟨u, hu, e⟩ := hu
  let T : Sys Λ ι := ⟨q, .of A, isUnit_iff_exists_inv.2 ⟨⟨u, hu⟩, Subtype.ext (by simpa [← eq] using e)⟩⟩
  have e (i a b j) : (higher S.q S.A i a b).coeff j = ((higher T.q T.A i a b).coeff j).1 := by
    rw [← eq, ← show T.A.map (Polynomial.map Λ.subtype) = S.A from Matrix.ext eA, higher_map]; simp [T]
  obtain ⟨c, hc⟩ := Den.pow_dvd_higher T hp (fun a b j => by
    obtain ⟨c, hc, h⟩ := h a b j
    exact ⟨⟨c, hc⟩, Subtype.ext (by simpa [e] using h)⟩) i a b j
  exact ⟨c, c.2, by simp [e, hc]⟩

end PCurvatureTheory.Zero.Large
