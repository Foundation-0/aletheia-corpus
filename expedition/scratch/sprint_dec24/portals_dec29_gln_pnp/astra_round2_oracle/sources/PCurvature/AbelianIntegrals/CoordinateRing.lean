import PCurvature.AbelianIntegrals.CoordinateRing.PisotElements

noncomputable section
namespace PCurvatureTheory.Abel
open scoped LaurentSeries PowerSeries Polynomial
open HahnSeries
variable {K : Type} [Field K] [CharZero K]

structure IsCurve (w : K⟦X⟧) (O : Subring K⸨X⸩) : Prop where
  const (c : K) : single 0 c ∈ O
  order_le : ∀ f ∈ O, f.order ≤ 0
  gaps : ∃ g : ℕ, ∀ n : ℕ, g < n → ∃ f ∈ O, f.order = -n
  frac : ∃ f ∈ O, f ≠ 0 ∧ single 1 1 * f ∈ O
  res : ∀ f ∈ O, (f * (w : K⸨X⸩)).coeff (-1) = 0
  finite : ∃ η : K⟦X⟧, IsAlgebraic K[X] η ∧ ∀ f ∈ O, ∃ n : ℤ, ∃ y ∈ Algebra.adjoin K {PowerSeries.X, η}, f = single n 1 * (y : K⸨X⸩)

theorem exists_isCurve {w : K⟦X⟧} (h : IsAlgebraic K[X] w) : ∃ O, IsCurve w O := by
  wlog w0 : (w : K⸨X⸩) ≠ 0 generalizing w
  · obtain ⟨O, hO⟩ := this isAlgebraic_one (by simp)
    exact ⟨O, hO.const, hO.order_le, hO.gaps, hO.frac, by simp [not_not.1 w0], hO.finite⟩
  obtain ⟨f, hf, hpole, hres⟩ := Ring.exists_pisot h
  have f0 : f ≠ 0 := fun h => hpole (h ▸ zero_mem _)
  let Λ : AddSubgroup K⸨X⸩ :=
    { carrier := {g : K⸨X⸩ | ∀ m n : ℕ, (f ^ m * ((single 1 1 : K⸨X⸩) * f) ^ n * g).coeff (-1) = (0 : K)}
      zero_mem' := by simp
      add_mem' := fun ha hb m n => by simp [mul_add, ha m n, hb m n]
      neg_mem' := fun ha m n => by simp [ha m n] }
  let O : Subring K⸨X⸩ := Ring.laurentAdjoin w ⊓
    { carrier := {u | ∀ g ∈ Λ, u * g ∈ Λ}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun ha hb g hg => by simpa [add_mul] using add_mem (ha g hg) (hb g hg)
      mul_mem' := fun ha hb g hg => by simpa [mul_assoc] using ha _ (hb g hg)
      neg_mem' := fun ha g hg => by simpa using ha g hg }
  have h1 : f ∈ O := ⟨hf, fun g hg m n => by rw [← hg (m + 1) n]; congr 1; ring⟩
  have h2 : single 1 1 * f ∈ O :=
    ⟨(Ring.laurentAdjoin w).mul_mem (Ring.single_mem_laurent w 1 1) hf, fun g hg m n => by rw [← hg m (n + 1)]; congr 1; ring⟩
  have res : ∀ u ∈ O, (u * (w : K⸨X⸩)).coeff (-1) = 0 := fun u hu => by simpa using hu.2 _ hres 0 0
  obtain ⟨a, ha⟩ := Int.eq_negSucc_of_lt_zero (not_le.1 (mt Ring.mem_reg.2 hpole))
  have gaps (n : ℕ) (hn : a * a < n) : ∃ u ∈ O, u.order = -n := by
    obtain ⟨i, j, rfl⟩ : ∃ i j, n = i * (a + 1) + j * a := by
      obtain rfl | a0 := a.eq_zero_or_pos
      · exact ⟨n, 0, by simp⟩
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ((Nat.mod_lt n a0).le.trans ((Nat.le_div_iff_mul_le a0).2 hn.le))
      exact ⟨n % a, j, by have := Nat.div_add_mod n a; rw [hj] at this; linarith⟩
    have x0 : (single 1 1 : K⸨X⸩) ≠ 0 := by simp
    refine ⟨_, mul_mem (pow_mem h1 i) (pow_mem h2 j), ?_⟩
    rw [order_mul (pow_ne_zero _ f0) (pow_ne_zero _ (mul_ne_zero x0 f0)), order_pow, order_pow, order_mul x0 f0,
      order_single one_ne_zero, ha, Int.negSucc_eq]
    push_cast [nsmul_eq_mul]
    ring
  refine ⟨O, fun c => ⟨Ring.single_mem_laurent w 0 c, fun g hg m n => ?_⟩, fun u hu => not_lt.1 fun hpos => ?_, ⟨_, gaps⟩,
    ⟨f, h1, f0, h2⟩, res, w, h, fun u hu => hu.1⟩
  · rw [mul_left_comm, coeff_single_zero_mul, hg, mul_zero]
  have u0 : u ^ (a * a) ≠ 0 := pow_ne_zero _ fun h => by simp [h] at hpos
  have hle : (a * a : ℕ) ≤ (u ^ (a * a) * (w : K⸨X⸩)).order := by
    have := Ring.mem_reg.1 (Ring.coe_mem_reg w)
    rw [order_mul u0 w0, order_pow, nsmul_eq_mul]
    nlinarith
  obtain ⟨v, hv, e⟩ := gaps ((u ^ (a * a) * (w : K⸨X⸩)).order + 1).toNat (by omega)
  have v0 : v ≠ 0 := fun h => by rw [h, order_zero] at e; omega
  have : (v * (u ^ (a * a) * (w : K⸨X⸩))).order = -1 := by rw [order_mul v0 (mul_ne_zero u0 w0)]; omega
  refine mul_ne_zero v0 (mul_ne_zero u0 w0) (coeff_order_eq_zero.1 ?_)
  rw [this, ← mul_assoc]
  exact res _ (mul_mem hv (pow_mem hu _))

end PCurvatureTheory.Abel
