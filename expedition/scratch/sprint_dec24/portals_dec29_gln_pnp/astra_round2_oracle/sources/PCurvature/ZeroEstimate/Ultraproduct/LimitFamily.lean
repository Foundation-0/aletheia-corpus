import PCurvature.ZeroEstimate.Ultraproduct.SeparatedUltraproduct

noncomputable section

namespace PCurvatureTheory.Zero.Limit

open Polynomial Filter Function Module
open scoped PowerSeries

variable {κ R : ℕ → Type} [∀ k, Field (κ k)] [∀ k, CommRing (R k)] [∀ k, Algebra (κ k) (R k)]
  {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι] [DecidableEq ι] {C e i : ℕ}
  {V : ∀ k, Frame (κ k) (R k) ι C} (L : SeparatedUltraproduct (fun k => (V k).point) K S)

structure IsLimit (F : Frame K S ι C) : Prop where
  point : F.point = L.point
  Z a b : F.Z a b = series L.ψ fun k => (V k).Z a b
  q : F.q = series L.φ fun k => (V k).q
  Δ : F.Δ = series L.ψ fun k => (V k).Δ

theorem exists_frame : ∃ F, IsLimit L F := by
  obtain ⟨q, hq, eq⟩ := exists_limit L.φ _ fun k => (V k).q_le
  obtain ⟨Δ, hΔ, eΔ⟩ := exists_limit L.ψ _ fun k => (V k).Δ_le
  refine ⟨⟨L.point, .of fun a b => series L.ψ fun k => (V k).Z a b, q, Δ, Matrix.ext fun a b => ?_, ?_, ?_, hq, hΔ⟩, rfl, fun _ _ => rfl, eq.symm, eΔ.symm⟩
  · have (k : ℕ) := congrFun₂ (V k).Z_zero a b
    simp only [Matrix.map_apply, Matrix.of_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_series, Matrix.one_apply] at this ⊢
    simp only [this]
    split_ifs
    exacts [L.ψ.map_one, L.ψ.map_zero]
  · rw [← coeff_coe, ← eq, coeff_series]
    simp only [coeff_coe, Frame.q_zero]
    exact L.φ.map_one
  · rw [← coeff_coe, ← eΔ, coeff_series]
    simp only [coeff_coe, Frame.Δ_zero]
    exact L.ψ.map_one

namespace IsLimit

variable {L} {F : Frame K S ι C} (hF : IsLimit L F) (E : ∀ k, Coords (V k).point e)
include hF

theorem solves (h : ∀ᶠ k in hyperfilter ℕ, (V k).Solves i (.span {PowerSeries.X ^ k})) : F.Solves i ⊥ := by
  let θ k (y : (R k)⟦X⟧) := ((V k).q.map (algebraMap _ (R k)) : (R k)⟦X⟧) * PowerSeries.derivative y
  have (k : ℕ) : ∃ A : Matrix ι ι (R k)[X], ∀ a b, (A a b).natDegree ≤ C * (i + 1) ∧ ((V k).Solves i (.span {PowerSeries.X ^ k}) →
      PowerSeries.X ^ k ∣ ((V k).Δ : (R k)⟦X⟧) * (θ k)^[i] ((V k).Z a b) - ∑ j, (A a j : (R k)⟦X⟧) * (V k).Z j b) := by
    by_cases hk : (V k).Solves i (.span {PowerSeries.X ^ k})
    · exact hk.imp fun A hA a b => ⟨(hA a b).1, fun _ => Ideal.mem_span_singleton.1 (hA a b).2⟩
    · exact ⟨0, by simp [hk]⟩
  choose A hA hd using this
  choose B hB eB using fun a b => exists_limit L.ψ _ (hA · a b)
  have hq : (F.q.map (algebraMap K S) : S⟦X⟧) = series L.ψ fun k => (V k).q.map (algebraMap _ (R k)) := by
    ext n
    rw [coeff_coe, coeff_map, ← coeff_coe, hF.q]
    simp only [coeff_series, coeff_coe, coeff_map, L.algebraMap_φ]
  have : Semiconj (series L.ψ) (Pi.map θ) fun y => (F.q.map (algebraMap K S) : S⟦X⟧) * PowerSeries.derivative y := fun y => by
    simp only [hq, ← series_derivative, ← series_mul]
    rfl
  refine ⟨.of B, fun a b => ⟨hB a b, Ideal.mem_bot.2 (PowerSeries.ext fun n => ?_)⟩⟩
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hF.Z, hF.Δ, ← eB, ← (this.iterate_right i).eq, ← series_mul, ← series_sum,
    ← series_sub, coeff_series, map_zero, Pi.map_iterate]
  exact L.zero ((h.and (large (n + 1))).mono fun k hk => PowerSeries.X_pow_dvd_iff.1 (hd k a b hk.1) n hk.2)

theorem termwise_eq {t : S → K} {s : ∀ k, R k → κ k} (h : ∀ y, t (L.ψ y) = L.φ fun k => s k (y k)) :
    F.Z.map (termwise t) = .of fun a b => series L.φ fun k => (V k).Z.map (termwise (s k)) a b := by
  ext a b n
  simp [termwise, hF.Z, coeff_series, h]

theorem jetRank_le (n u : ℕ) : ∃ k, jetRank K n u F.Z ≤ jetRank (κ k) n u (V k).Z := by
  let v k (β : Fin n → Fin u) (a b : Fin n → ι) := ∏ i, PowerSeries.coeff (β i) ((V k).Z (a i) (b i))
  let w (β : Fin n → Fin u) (a b : Fin n → ι) := ∏ i, PowerSeries.coeff (β i) (F.Z (a i) (b i))
  have hw β a b : w β a b = L.ψ (v · β a b) := by simp only [w, v, hF.Z, coeff_series, ← map_prod, Finset.prod_fn]
  obtain ⟨J, j, hj, hs, hi⟩ := exists_linearIndependent' K w
  have := Fintype.ofInjective j hj
  obtain ⟨k, hk⟩ : ∃ k, LinearIndependent (κ k) (v k ∘ j) := by
    by_contra! h
    choose c hc t ht using fun k => Fintype.not_linearIndependent_iff.1 (h k)
    have := Fintype.linearIndependent_iff.1 hi (fun t => L.φ (c · t)) <| funext₂ fun a b => by
      simp only [Finset.sum_apply, Pi.smul_apply, comp_apply, hw, L.sum_smul]
      exact L.zero (.of_forall fun k => by simpa using congrFun₂ (hc k) a b)
    obtain ⟨k, hk⟩ := (eventually_all.2 fun t => L.ultra.eq_zero.1 (this t)).exists
    exact ht k (hk _)
  have := Module.Finite.span_of_finite (κ k) (Set.finite_range (v k))
  refine ⟨k, show finrank K (Submodule.span K (Set.range w)) ≤ _ from ?_⟩
  rw [← hs, finrank_span_eq_card hi, ← finrank_span_eq_card hk]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range j (v k)))

include E

theorem good {W : ℕ} (h : ∀ᶠ k in hyperfilter ℕ, (V k).Good i W) : F.Good i W := by
  rw [Frame.Good, hF.point, hF.termwise_eq (s := fun k => (V k).point) L.point_ψ]
  refine ⟨L.ultra.independent (h.mono fun _ => And.left), fun t h0 ht => ?_⟩
  obtain ⟨s, hs, e⟩ := L.exists_tangent E ht
  have : ∀ᶠ k in hyperfilter ℕ, s k ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 <| LinearMap.ext <|
    L.onto.forall.2 fun y => (e y).trans (L.ultra.eq_zero.2 (h.mono fun k hk => by simp [hk]))
  rw [hF.termwise_eq (s := fun k => s k) e]
  exact L.ultra.moves ((h.and this).mono fun k hk => hk.1.2 _ hk.2 (hs k))

theorem thick {d : ℕ} (h : ∀ᶠ k in hyperfilter ℕ, (V k).Thick d i) : F.Thick d i := by
  rw [Frame.Thick, hF.point]
  by_contra! hn
  exact Nat.not_succ_le_self _ (L.le_finrank E (h.mono fun k hk => Nat.lt_of_mul_lt_mul_left (hn.trans_le hk)))

end IsLimit

end PCurvatureTheory.Zero.Limit
