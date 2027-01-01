import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Counting lemma, part 1: coefficient windows

A series `h ∈ onsager_Ser n m` has coefficients `(coeff e h).coeff b` indexed by a coupling
exponent `e ∈ ℕ^n` and an angle exponent `b ∈ ℤ^m`. The window `W(d, L)` is the `ℂ`-subspace of
series all of whose nonzero coefficients satisfy `e_i ≤ d` and `|b_j| ≤ L`. This file shows:

* `W(d₁, L₁) · W(d₂, L₂) ⊆ W(d₁ + d₂, L₁ + L₂)`, so powers of window elements stay in windows;
* every polynomial (in particular `A` and `B` of a rational series) lies in some window, and so
  does the monomial `t^α` with `α_i ≤ N`;
* the restriction of a series to the `(d + 1)^n (2L + 1)^m` window coefficients is a linear map
  which is injective on `W(d, L)`.
-/

open scoped Pointwise

namespace Ising3D

/-- The window `W(d, L)`: series whose nonzero coefficients `t^e z^b` all satisfy `e_i ≤ d` for
every coupling `i` and `|b_j| ≤ L` for every angle `j`. It is a `ℂ`-subspace. -/
noncomputable def onsager_cnt_win {n m : ℕ} (d L : ℕ) : Submodule ℂ (onsager_Ser n m) where
  carrier := {h | ∀ e b, (MvPowerSeries.coeff e h).coeff b ≠ 0 →
    (∀ i, e i ≤ d) ∧ ∀ j, |b j| ≤ (L : ℤ)}
  add_mem' := by
    intro x y hx hy e b hb
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hb
    by_cases h : (MvPowerSeries.coeff e x).coeff b = 0
    · rw [h, zero_add] at hb
      exact hy e b hb
    · exact hx e b h
  zero_mem' := by
    intro e b hb
    simp at hb
  smul_mem' := by
    intro c x hx e b hb
    refine hx e b fun h0 ↦ hb ?_
    change (c • MvPowerSeries.coeff e x).coeff b = 0
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, h0, smul_zero]

/-- Membership in the window `W(d, L)` unfolded. -/
theorem onsager_cnt_mem_win {n m d L : ℕ} {h : onsager_Ser n m} :
    h ∈ onsager_cnt_win d L ↔ ∀ e b, (MvPowerSeries.coeff e h).coeff b ≠ 0 →
      (∀ i, e i ≤ d) ∧ ∀ j, |b j| ≤ (L : ℤ) :=
  Iff.rfl

/-- Windows grow with their parameters: `W(d, L) ⊆ W(d', L')` for `d ≤ d'`, `L ≤ L'`. -/
theorem onsager_cnt_win_mono {n m d L d' L' : ℕ} (hd : d ≤ d') (hL : L ≤ L') :
    (onsager_cnt_win d L : Submodule ℂ (onsager_Ser n m)) ≤ onsager_cnt_win d' L' := by
  intro h hh e b hb
  obtain ⟨h1, h2⟩ := hh e b hb
  exact ⟨fun i ↦ (h1 i).trans hd, fun j ↦ (h2 j).trans (by exact_mod_cast hL)⟩

/-- Products of window elements: `W(d₁, L₁) · W(d₂, L₂) ⊆ W(d₁ + d₂, L₁ + L₂)`. -/
theorem onsager_cnt_mul_mem {n m d₁ L₁ d₂ L₂ : ℕ} {x y : onsager_Ser n m}
    (hx : x ∈ onsager_cnt_win d₁ L₁) (hy : y ∈ onsager_cnt_win d₂ L₂) :
    x * y ∈ onsager_cnt_win (d₁ + d₂) (L₁ + L₂) := by
  classical
  intro e b hb
  rw [MvPowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hb
  obtain ⟨p, hp, hpb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hmem : b ∈ (MvPowerSeries.coeff p.1 x * MvPowerSeries.coeff p.2 y).coeff.support :=
    Finsupp.mem_support_iff.2 hpb
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ :=
    Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ hmem)
  obtain ⟨hx1, hx2⟩ := hx p.1 b₁ (Finsupp.mem_support_iff.1 hb₁)
  obtain ⟨hy1, hy2⟩ := hy p.2 b₂ (Finsupp.mem_support_iff.1 hb₂)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [← hp, Finsupp.add_apply]
    exact Nat.add_le_add (hx1 i) (hy1 i)
  · rw [Finsupp.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (hx2 j) (hy2 j))

/-- A nonzero coefficient of the unit Laurent polynomial `1 = z^0` sits at the exponent `0`. -/
theorem onsager_cnt_one_coeff {m : ℕ} {b : Fin m →₀ ℤ}
    (hb : (1 : onsager_Angle m).coeff b ≠ 0) : b = 0 := by
  by_contra hb0
  apply hb
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [Ne.symm hb0]

/-- The monomial `t^α` with all `α_i ≤ N` lies in the window `W(N, 0)`. -/
theorem onsager_cnt_monomial_mem {n m N : ℕ} {α : Fin n →₀ ℕ} (hα : ∀ i, α i ≤ N) :
    (MvPowerSeries.monomial α (1 : onsager_Angle m) : onsager_Ser n m) ∈
      onsager_cnt_win N 0 := by
  classical
  intro e b hb
  rw [MvPowerSeries.coeff_monomial] at hb
  by_cases he : e = α
  · subst he
    simp only [↓reduceIte] at hb
    refine ⟨hα, fun j ↦ ?_⟩
    simp [onsager_cnt_one_coeff hb]
  · simp [he] at hb

/-- The unit series `1` lies in the window `W(0, 0)`. -/
theorem onsager_cnt_one_mem {n m : ℕ} : (1 : onsager_Ser n m) ∈ onsager_cnt_win 0 0 := by
  have h := onsager_cnt_monomial_mem (n := n) (m := m) (N := 0) (α := 0) (fun _ ↦ le_rfl)
  rwa [MvPowerSeries.monomial_zero_one] at h

/-- Powers of window elements: `x ∈ W(d, L)` gives `x^k ∈ W(k d, k L)`. -/
theorem onsager_cnt_pow_mem {n m d L : ℕ} {x : onsager_Ser n m}
    (hx : x ∈ onsager_cnt_win d L) (k : ℕ) : x ^ k ∈ onsager_cnt_win (k * d) (k * L) := by
  induction k with
  | zero => simpa using onsager_cnt_one_mem
  | succ k ih =>
    rw [pow_succ, add_mul, add_mul, one_mul, one_mul]
    exact onsager_cnt_mul_mem ih hx

/-- Every polynomial in the couplings with Laurent-polynomial coefficients lies in some
window. -/
theorem onsager_cnt_poly_mem {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m)) :
    ∃ d L : ℕ, (P : onsager_Ser n m) ∈ onsager_cnt_win d L := by
  classical
  refine ⟨∑ e ∈ P.support, ∑ i, e i,
    ∑ e ∈ P.support, ∑ b ∈ (P.coeff e).coeff.support, ∑ j, (b j).natAbs, ?_⟩
  intro e b hb
  rw [MvPolynomial.coeff_coe] at hb
  have he : e ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    simp [h0] at hb
  have hb' : b ∈ (P.coeff e).coeff.support := Finsupp.mem_support_iff.2 hb
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · calc e i ≤ ∑ i, e i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun e : Fin n →₀ ℕ ↦ ∑ i, e i)
          (fun _ _ ↦ Nat.zero_le _) he
  · rw [← Int.natCast_natAbs]
    have h1 : (b j).natAbs ≤ ∑ j, (b j).natAbs :=
      Finset.single_le_sum (f := fun j ↦ (b j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    have h2 : ∑ j, (b j).natAbs ≤ ∑ b ∈ (P.coeff e).coeff.support, ∑ j, (b j).natAbs :=
      Finset.single_le_sum (f := fun b : Fin m →₀ ℤ ↦ ∑ j, (b j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) hb'
    have h3 : ∑ b ∈ (P.coeff e).coeff.support, ∑ j, (b j).natAbs ≤
        ∑ e ∈ P.support, ∑ b ∈ (P.coeff e).coeff.support, ∑ j, (b j).natAbs :=
      Finset.single_le_sum
        (f := fun e ↦ ∑ b ∈ (P.coeff e).coeff.support, ∑ j, (b j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) he
    exact_mod_cast h1.trans (h2.trans h3)

/-- The exponent vector with coordinates `u_i`, for `u : Fin k → Fin (N + 1)`. -/
noncomputable def onsager_cnt_ofFin {k N : ℕ} (u : Fin k → Fin (N + 1)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (u i : ℕ)

/-- The coordinates of `onsager_cnt_ofFin u` are the values `u_i`. -/
@[simp] theorem onsager_cnt_ofFin_apply {k N : ℕ} (u : Fin k → Fin (N + 1)) (i : Fin k) :
    onsager_cnt_ofFin u i = u i :=
  rfl

/-- The map `u ↦ (u_i)_i` from `Fin k → Fin (N + 1)` to exponent vectors is injective. -/
theorem onsager_cnt_ofFin_injective {k N : ℕ} :
    Function.Injective (onsager_cnt_ofFin : (Fin k → Fin (N + 1)) → Fin k →₀ ℕ) := by
  intro u u' h
  funext i
  exact Fin.ext (by simpa using DFunLike.congr_fun h i)

/-- The coordinates of `onsager_cnt_ofFin u` are at most `N`. -/
theorem onsager_cnt_ofFin_le {k N : ℕ} (u : Fin k → Fin (N + 1)) (i : Fin k) :
    onsager_cnt_ofFin u i ≤ N :=
  Fin.is_le (u i)

/-- The angle exponent with coordinates `v_j - L`, for `v : Fin m → Fin (2L + 1)`. -/
noncomputable def onsager_cnt_toB {m L : ℕ} (v : Fin m → Fin (2 * L + 1)) : Fin m →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ ((v j : ℕ) : ℤ) - L

/-- Restriction of a series to its `(d + 1)^n (2L + 1)^m` coefficients in the window
`W(d, L)`: the value at `(u, v)` is the coefficient of `t^u z^{v - L}`. -/
noncomputable def onsager_cnt_restrict {n m : ℕ} (d L : ℕ) :
    onsager_Ser n m →ₗ[ℂ] ((Fin n → Fin (d + 1)) × (Fin m → Fin (2 * L + 1)) → ℂ) where
  toFun h w := (MvPowerSeries.coeff (onsager_cnt_ofFin w.1) h).coeff (onsager_cnt_toB w.2)
  map_add' x y := by
    funext w
    simp [map_add]
  map_smul' c x := by
    funext w
    rfl

/-- A series in the window `W(d, L)` whose window coefficients all vanish is zero. -/
theorem onsager_cnt_eq_zero_of_restrict {n m d L : ℕ} {h : onsager_Ser n m}
    (hh : h ∈ onsager_cnt_win d L) (h0 : onsager_cnt_restrict d L h = 0) : h = 0 := by
  ext e : 1
  apply AddMonoidAlgebra.ext
  ext b
  by_contra hne
  obtain ⟨h1, h2⟩ := hh e b hne
  have hb := fun j ↦ abs_le.1 (h2 j)
  let u : Fin n → Fin (d + 1) := fun i ↦ ⟨e i, Nat.lt_succ_of_le (h1 i)⟩
  let v : Fin m → Fin (2 * L + 1) := fun j ↦
    ⟨(b j + L).toNat, by have := hb j; omega⟩
  have hu : onsager_cnt_ofFin u = e := by
    ext i
    simp [u]
  have hv : onsager_cnt_toB v = b := by
    ext j
    show (((b j + L).toNat : ℕ) : ℤ) - L = b j
    have := hb j
    omega
  have := congrFun h0 (u, v)
  apply hne
  simpa [onsager_cnt_restrict, hu, hv] using this

end Ising3D
