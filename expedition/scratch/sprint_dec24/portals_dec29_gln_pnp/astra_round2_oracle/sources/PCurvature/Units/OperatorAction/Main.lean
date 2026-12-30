import PCurvature.Units.OperatorAction.LaxMatrixTalalaev
import PCurvature.Units.OperatorAction.TaylorCorner
import PCurvature.Units.LaxMatrix.Main
import PCurvature.Units.WickMacMahon.Main

namespace PCurvatureTheory.Diag
open Action PowerSeries
variable {p : ℕ} [Fact p.Prime] [Fact (p ≠ 2)] {s : ℕ}

open scoped IsMulCommutative in
theorem Action.exists_algHom (K : Type*) {E ι : Type*} [CommRing K] [Ring E] [Algebra K E] (T : ι → E) (h : ∀ i j, Commute (T i) (T j)) :
    ∃ ρ : MvPolynomial ι K →ₐ[K] E, ∀ i, ρ (.X i) = T i := by
  have := Algebra.isMulCommutative_adjoin K (s := Set.range T) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; intros; exact h i j)
  exact ⟨(Algebra.adjoin K (Set.range T)).val.comp (MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), by simp⟩

theorem Action.map_high {K R : Type*} [Field K] [CharZero K] [CommRing R] {k : ℕ} (ρ : R →+* Module.End K (MvPolynomial (Fin (k + 1) × Fin s) K))
    {π : K} {γ} {B : Matrix (Fin s) (Fin s) K} (hB : IsUnit B.det) {H : Fin (k + 1) → R⟦X⟧} {L} (hL : L = lax (k + 1) π γ (res B))
    (hH : ∀ b, (H b).map ρ = ops (-L.charpoly.coeff b.rev)) (N b) : (high (companion H) N 0 b).map ρ = ops ((rem L N).coeff b) := by
  have d {f : R⟦X⟧} {g} (h : f.map ρ = ops g) : (derivative f).map ρ = ops (derivative g) := by
    ext1 n
    have := congr(coeff (n + 1) $h)
    simp only [coeff_map, coeff_ops] at this ⊢
    simp only [coeff_derivative, ← Nat.cast_succ, ← nsmul_eq_mul', map_nsmul, this]
  induction N generalizing b with
  | zero => cases b using Fin.cases <;> simp [high, rem, Polynomial.coeff_one, (left (k + 1) π γ).one, (Fin.succ_ne_zero _).symm]
  | succ N ih =>
    rw [high_succ, ops_rem hB hL (mem_rankOne L), map_add, map_add, map_mul, ih, d (ih b), hH, Fin.rev_rev, ops_neg_mul, ← sub_eq_add_neg]
    cases b using Fin.cases <;> simp [ih]

theorem exists_action (D : Nodes p s) (k : ℕ) :
    ∃ ρ : MvPolynomial (Fin k × Fin s) ℂ_[p] →ₐ[ℂ_[p]] Module.End ℂ_[p] (MvPolynomial (Fin k × Fin s) ℂ_[p]),
      (∀ ν, Raises wt ν (dworkPi p ^ wt ν) (ρ (.X ν))) ∧
      ∀ j Y, IsFund (D.system (MvPolynomial.X (R := ℂ_[p]) (σ := Fin k × Fin s)) j) Y → ∀ a b,
        (GeoOp fun n : ℕ => ρ (PowerSeries.coeff n (Y a b))) ∧ GeoOp fun n : ℕ => ρ (PowerSeries.coeff n (Y⁻¹ a b)) := by
  obtain ⟨γ, B, unit, shift, raises, shape⟩ := exists_shape D k (dworkPi p)
  have u (j) : IsUnit ((B j).map (algebraMap _ ℂ_[p])).det := RingHom.map_det (algebraMap _ ℂ_[p]) (B j) ▸ (unit j).map _
  obtain ⟨ρ, hρ⟩ := exists_algHom ℂ_[p]
    (fun ν : Fin k × Fin s => op (ham (dworkPi p) (algebraMap _ ℂ_[p] ∘ γ) ((B ν.2).map (algebraMap _ ℂ_[p])) ν.1)) fun ν μ => by
      cases k
      · exact ν.1.elim0
      refine commute_hamiltonian (u μ.2) (u ν.2) (c := algebraMap _ _ (D.c ν.2 - D.c μ.2)) ?_ (mem_rankOne _) _ _
      rw [shift ν.2 μ.2]; ext a b; by_cases h : a = b <;> simp [h]
  refine ⟨ρ, fun ν => hρ ν ▸ raises ν, fun j Y hY a b => ?_⟩
  cases k
  · exact a.elim0
  refine geo_of_corner _ ρ ((geo_top γ (unit j)).congr fun z => ?_) hY a b
  refine congrArg _ (.trans (coeff_ops _ _).symm (.trans (congrArg _ (map_high ρ.toRingHom (u j) rfl (fun b => ?_) z.1 (.last _)).symm) (coeff_map _ _ _)))
  rw [shape]; ext1
  simp [hρ, mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul', Algebra.algebraMap_eq_smul_one (A := Module.End _ _)]

end PCurvatureTheory.Diag
