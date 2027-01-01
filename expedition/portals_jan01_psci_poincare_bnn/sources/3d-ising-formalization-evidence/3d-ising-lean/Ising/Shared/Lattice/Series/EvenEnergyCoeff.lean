import Ising.Shared.Lattice.Series.OccDivisibility
import Ising.Shared.Lattice.Series.TendstoIsoCoeff
import Ising.Shared.Foundations.BondsDensity

/-!
# `n a_n` is an even integer

For the isotropic high-temperature series `p(t) = Σ a_n t^n` of the simple cubic lattice,
`n a_n ∈ 2ℤ` for every `n`.  (New in this development; together with the `S₃` symmetry this
gives `6 ∣ n a_n`.)
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-- Membership in a translate of a bond set. -/
theorem mem_shift_iff_sub {a : Site} {G : Finset Bond} {b : Bond} :
    b ∈ shift a G ↔ (b.1 - a, b.2) ∈ G := by
  simp only [shift, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    simpa using hc
  · intro h
    exact ⟨_, h, by simp⟩

/-- The `n`-th coefficients of the bond-occupation series are uniformly bounded. -/
theorem exists_abs_coeff_occSeries_le (n : ℕ) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ (G : Finset Bond) (e : Bond), e ∈ G →
      |PowerSeries.coeff n (occSeries G e)| ≤ C := by
  classical
  set B : Finset Bond := Fintype.piFinset (fun _ : Fin 3 ↦
    Finset.Icc (-(2 * (n : ℤ) + 1)) (2 * (n : ℤ) + 1)) ×ˢ Finset.univ with hB
  refine ⟨∑ H ∈ B.powerset, ∑ k : Fin 3, |PowerSeries.coeff n (occSeries H ((0 : Site), k))|,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun G e he ↦ ?_⟩
  set G₁ := G.filter fun b ↦ ∀ d, |b.1 d - e.1 d| ≤ 2 * (n : ℤ) + 1 with hG₁
  have he₁ : e ∈ G₁ := Finset.mem_filter.2 ⟨he, fun d ↦ by
    rw [sub_self, abs_zero]
    positivity⟩
  have h1 : PowerSeries.coeff n (occSeries G e) = PowerSeries.coeff n (occSeries G₁ e) :=
    coeff_occSeries_congr n G G₁ e he he₁ fun b hb ↦ by simp [hG₁, hb]
  have h2 : occSeries G₁ e = occSeries (shift (-e.1) G₁) ((0 : Site), e.2) := by
    rw [← occSeries_shift (-e.1) G₁ e, add_neg_cancel]
  have hsub : shift (-e.1) G₁ ⊆ B := by
    intro b hb
    rw [mem_shift_iff_sub] at hb
    have hb' := (Finset.mem_filter.1 hb).2
    rw [hB, Finset.mem_product, Fintype.mem_piFinset]
    refine ⟨fun d ↦ ?_, Finset.mem_univ _⟩
    have h := hb' d
    simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, add_sub_cancel_right] at h
    exact Finset.mem_Icc.2 (abs_le.1 h)
  rw [h1, h2]
  calc |PowerSeries.coeff n (occSeries (shift (-e.1) G₁) ((0 : Site), e.2))|
      ≤ ∑ k : Fin 3, |PowerSeries.coeff n (occSeries (shift (-e.1) G₁) ((0 : Site), k))| :=
        Finset.single_le_sum (f := fun k ↦
          |PowerSeries.coeff n (occSeries (shift (-e.1) G₁) ((0 : Site), k))|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e.2)
    _ ≤ _ := Finset.single_le_sum (f := fun H ↦
          ∑ k : Fin 3, |PowerSeries.coeff n (occSeries H ((0 : Site), k))|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_powerset.2 hsub)

/-- Bonds near the translate `s + (R, R, R)` of the origin, with `s` in the box shrunk by
`2R + 2` (`R = 2n + 2`), are bonds both of the box and of the translated symmetric cube. -/
theorem mem_bonds_box_and_shift_axisCube (n : ℕ) (L : Fin 3 → ℕ) (s : Site)
    (hs : s ∈ box fun d ↦ L d - (4 * n + 6)) (k : Fin 3) (b : Bond)
    (hb : ∀ d, |b.1 d - (s d + (2 * n + 2))| ≤ 2 * (n : ℤ) + 1) :
    b ∈ bonds (box L) ∧
      b ∈ shift (s + fun _ ↦ 2 * (n : ℤ) + 2) (bonds (axisCube k (2 * n + 2))) := by
  have hs' := mem_box.1 hs
  refine ⟨?_, ?_⟩
  · simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, mem_box]
    refine ⟨fun d ↦ ?_, fun d ↦ ?_⟩
    · have h1 := abs_le.1 (hb d)
      have h2 := hs' d
      omega
    · rw [add_unitVec_apply]
      have h1 := abs_le.1 (hb d)
      have h2 := hs' d
      split_ifs <;> omega
  · rw [mem_shift_iff_sub]
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      axisCube, Fintype.mem_piFinset]
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · have h1 := abs_le.1 (hb c)
      split_ifs <;> simp only [Finset.mem_Icc, Pi.sub_apply, Pi.add_apply] <;> omega
    · have h1 := abs_le.1 (hb c)
      simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_apply]
      split_ifs <;> simp only [Finset.mem_Icc] <;> omega

/-- At a bond far from the boundary of a box, the `n`-th coefficient of the bond-occupation
series equals its value at the centre of the symmetric cube. -/
theorem coeff_occSeries_bonds_box_interior (n : ℕ) (L : Fin 3 → ℕ) (s : Site)
    (hs : s ∈ box fun d ↦ L d - (4 * n + 6)) (k : Fin 3) :
    PowerSeries.coeff n (occSeries (bonds (box L)) (s + fun _ ↦ 2 * (n : ℤ) + 2, k)) =
      PowerSeries.coeff n (occSeries (bonds (axisCube k (2 * n + 2))) ((0 : Site), k)) := by
  set a : Site := s + fun _ ↦ 2 * (n : ℤ) + 2 with ha
  have hmem := mem_bonds_box_and_shift_axisCube n L s hs k
  have he := hmem (a, k) fun d ↦ by
    simp only [ha, Pi.add_apply, sub_self, abs_zero]
    positivity
  rw [coeff_occSeries_congr n (bonds (box L)) (shift a (bonds (axisCube k (2 * n + 2)))) (a, k)
    he.1 he.2 fun b hb ↦ iff_of_true (hmem b hb).1 (hmem b hb).2]
  have h2 := occSeries_shift a (bonds (axisCube k (2 * n + 2))) ((0 : Site), k)
  rw [zero_add] at h2
  rw [h2]

/-- Finite-volume estimate: in the sum of the bond-occupation coefficients over the bonds of a
box, every bond away from the boundary contributes the central value. -/
theorem abs_sum_coeff_occSeries_sub_le (n : ℕ) (C : ℤ) (hC0 : 0 ≤ C)
    (hC : ∀ (G : Finset Bond) (e : Bond), e ∈ G → |PowerSeries.coeff n (occSeries G e)| ≤ C)
    (L : Fin 3 → ℕ) :
    |∑ e ∈ bonds (box L), PowerSeries.coeff n (occSeries (bonds (box L)) e) -
      ((box fun d ↦ L d - (4 * n + 6)).card : ℤ) * ∑ k : Fin 3,
        PowerSeries.coeff n (occSeries (bonds (axisCube k (2 * n + 2))) ((0 : Site), k))| ≤
      C * (3 * ((L 0 * L 1 * L 2 : ℕ) : ℤ) - 3 * ((box fun d ↦ L d - (4 * n + 6)).card : ℤ)) := by
  classical
  set T := box fun d ↦ L d - (4 * n + 6) with hT
  set a : Site := fun _ ↦ 2 * (n : ℤ) + 2 with ha
  set good : Finset Bond := shift a (T ×ˢ Finset.univ) with hgood
  set c : Bond → ℤ := fun e ↦ PowerSeries.coeff n (occSeries (bonds (box L)) e) with hc
  have hsub : good ⊆ bonds (box L) := by
    intro b hb
    rw [hgood, mem_shift_iff_sub, Finset.mem_product] at hb
    have h := (mem_bonds_box_and_shift_axisCube n L _ hb.1 b.2 b fun d ↦ by
      simp only [Pi.sub_apply, ha]
      rw [sub_add_cancel, sub_self, abs_zero]
      positivity).1
    exact h
  have hgood_sum : ∑ e ∈ good, c e = (T.card : ℤ) * ∑ k : Fin 3,
      PowerSeries.coeff n (occSeries (bonds (axisCube k (2 * n + 2))) ((0 : Site), k)) := by
    rw [hgood, shift, Finset.sum_image fun x _ y _ h ↦ shiftBond_injective a h,
      Finset.sum_product, Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun k _ ↦
        coeff_occSeries_bonds_box_interior n L s hs k, Finset.sum_const, nsmul_eq_mul]
  have hgood_card : good.card = 3 * T.card := by
    rw [hgood, shift, Finset.card_image_of_injective _ (shiftBond_injective a),
      Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hbonds := card_bonds_box_le_three_mul L
  have hrest : |∑ e ∈ bonds (box L) \ good, c e| ≤ ((bonds (box L) \ good).card : ℤ) * C := by
    calc |∑ e ∈ bonds (box L) \ good, c e| ≤ ∑ e ∈ bonds (box L) \ good, |c e| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ bonds (box L) \ good, C :=
          Finset.sum_le_sum fun e he ↦ hC _ e (Finset.mem_sdiff.1 he).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_sdiff hsub, ← hgood_sum, add_sub_cancel_right]
  refine hrest.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have h3 : ((bonds (box L) \ good).card : ℤ) + 3 * (T.card : ℤ) = (bonds (box L)).card := by
    rw [← hcard, hgood_card]
    push_cast
    ring
  have h4 : ((bonds (box L)).card : ℤ) ≤ 3 * ((L 0 * L 1 * L 2 : ℕ) : ℤ) := by
    exact_mod_cast hbonds
  linarith

/-- `2 n a_n` is the sum over the three bond directions of the `n`-th coefficients of the
bond-occupation series at the centre of the symmetric cube. -/
theorem two_mul_natCast_mul_coeff_isotropicSeries_eq_sum (n : ℕ) :
    2 * (n : ℚ) * PowerSeries.coeff n isotropicSeries =
      ((∑ k : Fin 3, PowerSeries.coeff n
        (occSeries (bonds (axisCube k (2 * n + 2))) ((0 : Site), k)) : ℤ) : ℚ) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_coeff_occSeries_le n
  set Q : ℤ := ∑ k : Fin 3,
    PowerSeries.coeff n (occSeries (bonds (axisCube k (2 * n + 2))) ((0 : Site), k)) with hQ
  set N : (Fin 3 → ℕ) → ℝ := fun L ↦ ((L 0 * L 1 * L 2 : ℕ) : ℝ) with hN
  set t : (Fin 3 → ℕ) → ℕ := fun L ↦ (box fun d ↦ L d - (4 * n + 6)).card with ht
  set x : (Fin 3 → ℕ) → ℝ := fun L ↦ ((PowerSeries.coeff n (MvPowerSeries.rename
    (fun _ : Fin 3 ↦ ()) (logSeries (bonds (box L))) : PowerSeries ℚ) : ℚ) : ℝ) with hx
  have hS : ∀ L, 2 * (n : ℝ) * x L =
      ((∑ e ∈ bonds (box L), PowerSeries.coeff n (occSeries (bonds (box L)) e) : ℤ) : ℝ) := by
    intro L
    have h := congrArg (Rat.cast : ℚ → ℝ)
      (two_mul_natCast_mul_coeff_rename_logSeries (bonds (box L)) n)
    push_cast at h ⊢
    exact h
  have hxlim : Tendsto (fun L ↦ x L / N L) atTop
      (𝓝 ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)) :=
    tendsto_coeff_rename_logSeries_box n
  have htlim : Tendsto (fun L ↦ (t L : ℝ) / N L) atTop (𝓝 1) := by
    have h := (Rat.continuous_coe_real.tendsto _).comp
      (tendsto_prod_sub_div_box fun _ ↦ 4 * n + 6)
    rw [Rat.cast_one] at h
    refine h.congr fun L ↦ ?_
    simp only [Function.comp_apply, ht, hN, card_box_eq_prod, Rat.cast_div, Rat.cast_prod,
      Rat.cast_natCast, Nat.cast_prod]
  have hf : Tendsto (fun L ↦ 2 * (n : ℝ) * (x L / N L) - (t L : ℝ) / N L * Q) atTop
      (𝓝 (2 * (n : ℝ) * ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) - 1 * Q)) :=
    (hxlim.const_mul _).sub (htlim.mul_const _)
  have hg : Tendsto (fun L ↦ (C : ℝ) * (3 - 3 * ((t L : ℝ) / N L))) atTop (𝓝 0) := by
    have h := ((htlim.const_mul 3).const_sub 3).const_mul (C : ℝ)
    rwa [mul_one, sub_self, mul_zero] at h
  have hbound : ∀ᶠ L in atTop, ‖2 * (n : ℝ) * (x L / N L) - (t L : ℝ) / N L * Q‖ ≤
      (C : ℝ) * (3 - 3 * ((t L : ℝ) / N L)) := by
    filter_upwards [eventually_ge_atTop (fun _ : Fin 3 ↦ 1)] with L hL
    have hNpos : 0 < N L := by
      simp only [hN]
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (hL 0) (hL 1)) (hL 2)
    have hint := abs_sum_coeff_occSeries_sub_le n C hC0 hC L
    have hreal : |2 * (n : ℝ) * x L - (t L : ℝ) * Q| ≤ (C : ℝ) * (3 * N L - 3 * (t L : ℝ)) := by
      rw [hS L]
      have h := (Int.cast_le (R := ℝ)).2 hint
      simp only [hN, ht, hQ]
      push_cast at h ⊢
      exact h
    have e1 : 2 * (n : ℝ) * (x L / N L) - (t L : ℝ) / N L * Q =
        (2 * (n : ℝ) * x L - (t L : ℝ) * Q) / N L := by ring
    have e2 : (C : ℝ) * (3 - 3 * ((t L : ℝ) / N L)) =
        (C : ℝ) * (3 * N L - 3 * (t L : ℝ)) / N L := by
      field_simp
    rw [e1, e2, Real.norm_eq_abs, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right hreal hNpos.le
  have hlim := tendsto_nhds_unique hf (squeeze_zero_norm' hbound hg)
  have h : 2 * (n : ℝ) * ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) = (Q : ℝ) := by
    linarith
  exact_mod_cast h

/-- `n a_n` is an even integer for every `n`. -/
theorem exists_int_natCast_mul_coeff_isotropicSeries_eq_two_mul (n : ℕ) :
    ∃ k : ℤ, (n : ℚ) * PowerSeries.coeff n isotropicSeries = 2 * k := by
  have key := two_mul_natCast_mul_coeff_isotropicSeries_eq_sum n
  obtain ⟨m, hm⟩ : (4 : ℤ) ∣ ∑ k : Fin 3,
      PowerSeries.coeff n (occSeries (bonds (axisCube k (2 * n + 2))) ((0 : Site), k)) :=
    Finset.dvd_sum fun k _ ↦ four_dvd_coeff_occSeries_axisCube k _ n
  refine ⟨m, ?_⟩
  rw [hm] at key
  push_cast at key
  linarith

end Ising3D
