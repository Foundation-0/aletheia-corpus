import PCurvature.ZeroEstimate.Generic.Main
import PCurvature.ZeroEstimate.Ultraproduct.LimitFamily

namespace PCurvatureTheory.Zero
open Polynomial Filter Module IsLocalRing
open scoped PowerSeries
variable (ι : Type) [Fintype ι] [DecidableEq ι]

theorem bounded_estimate (C : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ c > (0 : ℝ), ∀ᶠ u : ℕ in atTop, ∀ ω : ℕ → ℕ, ∃ k : ℕ,
      ∀ (κ R : Type) [Field κ] [CommRing R] [Algebra κ R] [Module.Finite κ R] (V : Frame κ R ι C),
        (k.factorial : κ) ≠ 0 → IsNilpotent (RingHom.ker V.point) →
        (∀ i ≤ k, V.Solves i (.span {PowerSeries.X ^ k}) ∧ V.Good i (ω i) ∧ V.Thick (2 * n - 1) i) → c * u ^ n ≤ jetRank κ n u V.Z := by
  obtain ⟨c, hc, h⟩ := formal_estimate ι C hn
  refine ⟨c, hc, h.mono fun u hu ω => ?_⟩
  have key e : ∃ k : ℕ, ∀ (κ R : Type) [Field κ] [CommRing R] [Algebra κ R] (V : Frame κ R ι C) (_ : Limit.Coords V.point e),
      (k.factorial : κ) ≠ 0 → IsNilpotent (RingHom.ker V.point) →
      (∀ i ≤ k, V.Solves i (.span {PowerSeries.X ^ k}) ∧ V.Good i (ω i) ∧ V.Thick (2 * n - 1) i) → c * u ^ n ≤ jetRank κ n u V.Z := by
    by_contra! H
    choose κ R _ _ _ V E hκ hR hV hlt using H
    obtain ⟨K, S, _, _, _, ⟨L⟩⟩ := Limit.exists_separatedUltraproduct fun k => (V k).point
    obtain ⟨F, hF⟩ := Limit.exists_frame L
    obtain ⟨π, h1, h2, h3⟩ := L.exists_presentation E hR
    obtain ⟨k, hk⟩ := hF.jetRank_le n u
    have := L.ultra.charZero hκ
    refine (hlt k).not_ge ((hu K S F e π h1 (hF.point ▸ h2) h3 fun i => ?_).trans (Nat.cast_le.2 hk))
    have H := (Limit.large i).mono (hV · i)
    exact ⟨hF.solves (H.mono fun _ h => h.1), ⟨_, hF.good E (H.mono fun _ h => h.2.1)⟩, hF.thick E (H.mono fun _ h => h.2.2)⟩
  choose k hk using key
  refine ⟨(Finset.Iic (Fintype.card (Fin (ω 0) × ι × ι))).sup k, fun κ R _ _ _ _ V hκ hR hV => ?_⟩
  obtain ⟨e, ⟨E⟩⟩ := Limit.exists_coords hR
  have le := Finset.le_sup (f := k) (Finset.mem_Iic.2 (E.le (hV 0 (Nat.zero_le _)).2.1))
  refine hk e κ R V E (ne_zero_of_dvd_ne_zero hκ (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial le))) hR fun i hi => ?_
  exact (hV i (hi.trans le)).imp_left <| .imp fun A hA a b =>
    ⟨(hA a b).1, Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ le) (hA a b).2⟩

end PCurvatureTheory.Zero
