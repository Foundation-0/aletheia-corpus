import Ising.PaperII.MagneticField.NormalForms.PeriodAux
import Ising.PaperII.MagneticField.NormalForms.Hat

/-!
# Stage ExAM: finite propagation and windings (tex l.4081-4082)

The local Green coefficients `g_{αβ}(r; ν, κ) = exAM_gam α β ν κ r` (the coefficient of
`v^ν q^κ X^r` of the inverse of the symbol `𝓑(v, q, X)`) and the periodization of `B_L⁻¹`.

* `exAM_pd_rho`: the ring homomorphism `ℤ[q, X₁, X₂, X₃] → ℤ[q][X₁^{±1}, X₂^{±1}, X₃^{±1}]`; it
  sends `N₀` to a left inverse `N` of `A₀ - q E_{ss}`, `M₁` to `X₁X₂X₃ 𝒜₁` and
  `(-N₀ M₁)^ν N₀` to `(X₁X₂X₃)^ν (-N 𝒜₁)^ν N`, so that `g_{αβ}(r; ν, κ)` is the coefficient of
  `q^κ X^r` in the entry `(α, β)` of `(-N 𝒜₁)^ν N` (`exAM_pd_gam_eq`).
* `exAM_gam_eq_zero`: finite propagation, `g_{αβ}(r; ν, κ) = 0` for `‖r‖₁ > ν` (light cone).
* `exAM_BL_inv_coeff`: periodization, the coefficient of `v^ν q^κ` of the entry of `B_L⁻¹` from
  `(u, α)` to `(t, β)` is the finite sum of `g_{αβ}(t - u + L w; ν, κ)` over `w ∈ ℤ³`. The
  matrix `B_L` is inverted over `ℤ[q]⟦v⟧` by the geometric expansion (`exAM_pd_BL_inv_coeffMat`)
  and transferred to `ℤ⟦v, q⟧` by the slice homomorphism (`exAM_pd_BL_inv_slice`).
* `exAM_windings`, `exAM_BL_inv_coeff_box`, `exAM_BLp_inv_coeff_box`: for `L = 2m + 5` and
  `ν ≤ m` only the 27 windings `w ∈ {-1, 0, 1}³` contribute, over `ℤ` and over `ℤ/2^p`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The polynomial matrices in the Laurent ring over `ℤ[q]` -/

/-- The ring homomorphism `ℤ[q, X₁, X₂, X₃] → ℤ[q][X₁^{±1}, X₂^{±1}, X₃^{±1}]` sending `q` to the
constant `q` and `X_i` to the Laurent monomial `X_i`. -/
noncomputable def exAM_pd_rho :
    MvPolynomial (Fin 4) ℤ →+* exAM_Lau (MvPolynomial (Fin 1) ℤ) :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Fin.cons (AddMonoidAlgebra.single 0 (MvPolynomial.X 0))
      fun i : Fin 3 ↦ AddMonoidAlgebra.single (cubAK_unit i) 1)

/-- The image of `q`. -/
theorem exAM_pd_rho_X_zero :
    exAM_pd_rho (MvPolynomial.X 0) = AddMonoidAlgebra.single 0 (MvPolynomial.X 0) := by
  simp [exAM_pd_rho]

/-- The image of `X_{i+1}`. -/
theorem exAM_pd_rho_X_succ (i : Fin 3) :
    exAM_pd_rho (MvPolynomial.X i.succ) = AddMonoidAlgebra.single (cubAK_unit i) 1 := by
  simp [exAM_pd_rho]

/-- The image of a monomial `c q^{m₀} X^{m'}` is the term `(c q^{m₀}) X^{m'}`. -/
theorem exAM_pd_rho_monomial (m : Fin 4 →₀ ℕ) (c : ℤ) :
    exAM_pd_rho (MvPolynomial.monomial m c) =
      AddMonoidAlgebra.single (fun i : Fin 3 ↦ (m i.succ : ℤ))
        (MvPolynomial.monomial (Finsupp.single 0 (m 0)) c) := by
  rw [exAM_pd_rho, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.prod_single, Finset.prod_const_one, eq_intCast,
    AddMonoidAlgebra.intCast_def, AddMonoidAlgebra.single_mul_single, smul_zero, zero_add,
    mul_one]
  congr 1
  · funext i
    fin_cases i <;> simp [Fin.sum_univ_three, cubAK_unit]
  · rw [← MvPolynomial.C_mul_X_pow_eq_monomial, eq_intCast]
    rfl

/-- The coefficient of `q^e X^s` in the image of a polynomial `f` is the coefficient of
`q^e X^s` in `f` if all `s_i ≥ 0`, and `0` otherwise. -/
theorem exAM_pd_rho_coeff (f : MvPolynomial (Fin 4) ℤ) (s : Fin 3 → ℤ) (e : Fin 1 →₀ ℕ) :
    ((exAM_pd_rho f).coeff s).coeff e =
      if ∀ i, 0 ≤ s i then
        f.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons (e 0) fun i ↦ (s i).toNat))
      else 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [exAM_pd_rho_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      MvPolynomial.coeff_monomial]
    have hiff : ((fun i : Fin 3 ↦ (m i.succ : ℤ)) = s ∧ Finsupp.single 0 (m 0) = e) ↔
        ((∀ i, 0 ≤ s i) ∧
          m = Finsupp.equivFunOnFinite.symm (Fin.cons (e 0) fun i ↦ (s i).toNat)) := by
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨fun i ↦ Nat.cast_nonneg _, Finsupp.ext fun j ↦ ?_⟩
        refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
      · rintro ⟨h1, rfl⟩
        refine ⟨?_, ?_⟩
        · funext i
          simp [Int.toNat_of_nonneg (h1 i)]
        · refine Finsupp.ext fun j ↦ ?_
          fin_cases j
          simp
    by_cases h1 : (fun i : Fin 3 ↦ (m i.succ : ℤ)) = s
    · by_cases h2 : Finsupp.single 0 (m 0) = e
      · obtain ⟨h3, h4⟩ := hiff.mp ⟨h1, h2⟩
        simp only [h1, h2, h3, ↓reduceIte, MvPolynomial.coeff_monomial, implies_true, ← h4]
      · have h5 : ¬((∀ i, 0 ≤ s i) ∧
            m = Finsupp.equivFunOnFinite.symm (Fin.cons (e 0) fun i ↦ (s i).toNat)) :=
          fun hc ↦ h2 (hiff.mpr hc).2
        simp only [h1, h2, ↓reduceIte, MvPolynomial.coeff_monomial]
        split_ifs with h6 h7
        · exact absurd ⟨h6, h7⟩ h5
        · rfl
        · rfl
    · have h5 : ¬((∀ i, 0 ≤ s i) ∧
          m = Finsupp.equivFunOnFinite.symm (Fin.cons (e 0) fun i ↦ (s i).toNat)) :=
        fun hc ↦ h1 (hiff.mpr hc).1
      simp only [h1, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with h6 h7
      · exact absurd ⟨h6, h7⟩ h5
      · rfl
      · rfl
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> simp

/-- The image `N` of `N₀ = a₀ + q a₀ E_{ss} a₀` in the Laurent ring over `ℤ[q]`. -/
noncomputable def exAM_pd_N : Matrix (Fin 22) (Fin 22) (exAM_Lau (MvPolynomial (Fin 1) ℤ)) :=
  exAM_pd_rho.mapMatrix exAM_N0

/-- The image of `A₀ - q E_{ss}` in the Laurent ring over `ℤ[q]`. -/
theorem exAM_pd_rho_M0 :
    exAM_pd_rho.mapMatrix exAM_M0 =
      exAL_A0 (exAM_Lau (MvPolynomial (Fin 1) ℤ)) -
        Matrix.single 13 13 (AddMonoidAlgebra.single 0 (MvPolynomial.X 0)) := by
  rw [exAM_M0, map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, exAL_A0_map,
    Matrix.map_single, exAM_pd_rho_X_zero]

/-- `N` is a left inverse of `A₀ - q E_{ss}` over the Laurent ring. -/
theorem exAM_pd_N_mul :
    exAM_pd_N * (exAL_A0 (exAM_Lau (MvPolynomial (Fin 1) ℤ)) -
      Matrix.single 13 13 (AddMonoidAlgebra.single 0 (MvPolynomial.X 0))) = 1 := by
  rw [exAM_pd_N, ← exAM_pd_rho_M0, ← map_mul, exAM_N0_mul_M0.1, map_one]

/-- The entries of `N` have displacement zero. -/
theorem exAM_pd_cone_N (α β : Fin 22) :
    exAM_pd_cone (MvPolynomial (Fin 1) ℤ) 0 (exAM_pd_N α β) := by
  have hint : ∀ z : ℤ, exAM_pd_cone (MvPolynomial (Fin 1) ℤ) 0
      (exAM_pd_rho (Int.castRingHom (MvPolynomial (Fin 4) ℤ) z)) := by
    intro z
    rw [eq_intCast, map_intCast, AddMonoidAlgebra.intCast_def]
    exact exAM_pd_cone_const _
  have hE : ∀ γ δ : Fin 22, exAM_pd_cone (MvPolynomial (Fin 1) ℤ) 0
      (exAM_pd_rho ((Matrix.single 13 13 1 :
        Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 4) ℤ)) γ δ)) := by
    intro γ δ
    rw [Matrix.single_apply]
    split_ifs
    · rw [map_one]
      exact exAM_pd_cone_const 1
    · rw [map_zero]
      exact exAM_pd_cone_zero 0
  rw [exAM_pd_N, RingHom.mapMatrix_apply, Matrix.map_apply, exAM_N0, Matrix.add_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_mul, exAM_pd_rho_X_zero,
    Matrix.mul_apply, map_sum]
  refine exAM_pd_cone_add (hint _) (exAM_pd_cone_mul_zero (exAM_pd_cone_const _)
    (exAM_pd_cone_sum _ _ fun γ _ ↦ ?_))
  rw [map_mul, Matrix.mul_apply, map_sum, Matrix.map_apply]
  refine exAM_pd_cone_mul_zero (exAM_pd_cone_sum _ _ fun δ _ ↦ ?_) (hint _)
  rw [map_mul, Matrix.map_apply]
  exact exAM_pd_cone_mul_zero (hint _) (hE δ γ)

/-- The image of `X₁X₂X₃`. -/
theorem exAM_pd_rho_prod :
    exAM_pd_rho (∏ j : Fin 3, MvPolynomial.X j.succ) =
      exAM_mono (MvPolynomial (Fin 1) ℤ) (fun _ ↦ 1) := by
  rw [map_prod]
  simp only [exAM_pd_rho_X_succ, AddMonoidAlgebra.prod_single, Finset.prod_const_one, exAM_mono]
  congr 1
  funext i
  fin_cases i <;> simp [cubAK_unit]

/-- The image of `M₁` is `X₁X₂X₃` times the intercell part of the symbol. -/
theorem exAM_pd_rho_M1 :
    exAM_pd_rho.mapMatrix exAM_M1 =
      exAM_mono (MvPolynomial (Fin 1) ℤ) (fun _ ↦ 1) •
        exAM_pd_hopLau (MvPolynomial (Fin 1) ℤ) := by
  have he : ∀ i : Fin 3, exAM_pd_rho (∏ j ∈ univ.erase i, MvPolynomial.X j.succ) =
      exAM_mono (MvPolynomial (Fin 1) ℤ) (fun _ ↦ 1) *
        exAM_mono (MvPolynomial (Fin 1) ℤ) (-cubAK_unit i) := by
    intro i
    have h1 : exAM_pd_rho (∏ j ∈ univ.erase i, MvPolynomial.X j.succ) *
        exAM_mono (MvPolynomial (Fin 1) ℤ) (cubAK_unit i) =
        exAM_mono (MvPolynomial (Fin 1) ℤ) (fun _ ↦ 1) := by
      rw [exAM_mono, ← exAM_pd_rho_X_succ, ← map_mul,
        Finset.prod_erase_mul _ _ (Finset.mem_univ i), exAM_pd_rho_prod]
    rw [← h1, mul_assoc, exAM_mono, exAM_mono, AddMonoidAlgebra.single_mul_single,
      add_neg_cancel, mul_one]
    exact (mul_one _).symm
  rw [exAM_M1, exAM_pd_hopLau, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_single, Matrix.map_single, smul_sub,
    Matrix.smul_single, Matrix.smul_single, smul_eq_mul, smul_eq_mul, map_mul,
    exAM_pd_rho_prod, he, exAM_pd_rho_X_succ]
  rfl

/-- The Laurent matrix `(-N 𝒜₁)^ν N`: the coefficient of `v^ν` of the inverse of the symbol. -/
noncomputable def exAM_pd_G (ν : ℕ) :
    Matrix (Fin 22) (Fin 22) (exAM_Lau (MvPolynomial (Fin 1) ℤ)) :=
  (-(exAM_pd_N * exAM_pd_hopLau (MvPolynomial (Fin 1) ℤ))) ^ ν * exAM_pd_N

/-- The image of `(-N₀ M₁)^ν N₀` is `(X₁X₂X₃)^ν (-N 𝒜₁)^ν N`. -/
theorem exAM_pd_rho_Mhat (ν : ℕ) (α β : Fin 22) :
    exAM_pd_rho (exAM_Mhat ν α β) =
      AddMonoidAlgebra.single (fun _ ↦ (ν : ℤ)) 1 * exAM_pd_G ν α β := by
  have h : exAM_pd_rho.mapMatrix (exAM_Mhat ν) =
      exAM_mono (MvPolynomial (Fin 1) ℤ) (fun _ ↦ 1) ^ ν • exAM_pd_G ν := by
    rw [exAM_Mhat, map_mul, map_pow, map_neg, map_mul, exAM_pd_rho_M1, Matrix.mul_smul,
      ← smul_neg, smul_pow, Matrix.smul_mul]
    rfl
  have h2 := congrFun (congrFun h α) β
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, exAM_mono,
    AddMonoidAlgebra.single_pow, one_pow] at h2
  rw [h2]
  congr 2
  funext i
  simp

/-- **The local Green coefficient as a Laurent coefficient**: `g_{αβ}(r; ν, κ)` is the
coefficient of `q^κ X^r` in the entry `(α, β)` of `(-N 𝒜₁)^ν N`. -/
theorem exAM_pd_gam_eq (α β : Fin 22) (ν : ℕ) (e : Fin 1 →₀ ℕ) (r : Fin 3 → ℤ) :
    exAM_gam α β ν (e 0) r = ((exAM_pd_G ν α β).coeff r).coeff e := by
  have h1 : (exAM_pd_G ν α β).coeff r =
      (exAM_pd_rho (exAM_Mhat ν α β)).coeff (fun i ↦ (ν : ℤ) + r i) := by
    have h0 := AddMonoidAlgebra.coeff_single_mul_add (exAM_pd_G ν α β)
      (1 : MvPolynomial (Fin 1) ℤ) (fun _ : Fin 3 ↦ (ν : ℤ)) r
    rw [one_mul] at h0
    rw [exAM_pd_rho_Mhat]
    exact h0.symm
  rw [h1, exAM_pd_rho_coeff, exAM_gam, exAM_ghat]
  have hc : (∀ j : Fin 5, 0 ≤ (Fin.cons (ν : ℤ) (Fin.cons ((e 0 : ℕ) : ℤ) fun i ↦ r i + ν) :
      Fin 5 → ℤ) j) ↔ ∀ i, 0 ≤ (ν : ℤ) + r i := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_nonneg, true_and]
    exact forall_congr' fun i ↦ by rw [add_comm]
  by_cases h : ∀ i, 0 ≤ (ν : ℤ) + r i
  · simp only [hc.mpr h, h, implies_true, ↓reduceIte, exAM_series]
    rw [exAM_Ghat_coeff]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.cons_zero, Int.toNat_natCast]
    congr 2
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · simp [add_comm]
  · simp only [h, hc.not.mpr h, ↓reduceIte]

/-! ### Finite propagation and windings -/

/-- The local Green coefficient `g_{αβ}(r; ν, κ)` is the coefficient of `q^κ X^r` in the entry
`(α, β)` of `(-N 𝒜₁)^ν N`. -/
theorem exAM_pd_gam_single (α β : Fin 22) (ν κ : ℕ) (r : Fin 3 → ℤ) :
    exAM_gam α β ν κ r = ((exAM_pd_G ν α β).coeff r).coeff (Finsupp.single 0 κ) := by
  have h := exAM_pd_gam_eq α β ν (Finsupp.single 0 κ) r
  rwa [Finsupp.single_eq_same] at h

/-- **Finite propagation** (tex l.4081): the local Green coefficient at `v`-degree `ν` vanishes
for displacements of `ℓ¹` norm larger than `ν` (onsite `q` factors do not move the cell). -/
theorem exAM_gam_eq_zero (α β : Fin 22) (ν κ : ℕ) (r : Fin 3 → ℤ)
    (h : (ν : ℤ) < ∑ i, |r i|) : exAM_gam α β ν κ r = 0 := by
  rw [exAM_pd_gam_single, exAM_pd_G, exAM_pd_cone_geom exAM_pd_cone_N ν α β r h]
  rfl

/-- **The 27 windings** (tex l.4082): for `L = 2m + 5` and thermal degree `ν ≤ m`, a winding
`w` with some `|w_i| ≥ 2` does not contribute. -/
theorem exAM_windings (m ν : ℕ) (hν : ν ≤ m) (L : ℕ) [NeZero L] (hL : L = 2 * m + 5)
    (u t : InfraSite L) (α β : Fin 22) (κ : ℕ) (w : Fin 3 → ℤ) (hw : ∃ i, 2 ≤ |w i|) :
    exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i) = 0 := by
  obtain ⟨i, hi⟩ := hw
  have ht : ((t i).val : ℤ) < L := by exact_mod_cast ZMod.val_lt (t i)
  have hu : ((u i).val : ℤ) < L := by exact_mod_cast ZMod.val_lt (u i)
  have hb := cubAK_pd_abs_ge L (t i).val (u i).val (w i) (Nat.cast_nonneg _) ht
    (Nat.cast_nonneg _) hu hi
  have hsum : |((t i).val : ℤ) - (u i).val + L * w i| ≤
      ∑ j, |((t j).val : ℤ) - (u j).val + L * w j| :=
    Finset.single_le_sum (f := fun j ↦ |((t j).val : ℤ) - (u j).val + L * w j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hLk : (ν : ℤ) < L + 1 := by
    have hkn : (ν : ℤ) ≤ m := by exact_mod_cast hν
    rw [hL]; push_cast; omega
  exact exAM_gam_eq_zero α β ν κ _ (by linarith)

/-! ### Transfer to `ℤ⟦v, q⟧` and periodization -/

/-- The coefficient of `v^ν q^κ` of the slice of `F ∈ ℤ[q]⟦v⟧` is the coefficient of `q^κ` in
the coefficient of `v^ν` of `F`. -/
theorem exAM_pd_slice_coeff (F : PowerSeries (MvPolynomial (Fin 1) ℤ)) (ν κ : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ]) (exAM_slice 1 ℤ F) =
      (PowerSeries.coeff ν F).coeff (Finsupp.single 0 κ) := by
  have h := exAM_sliceFun_coeff 1 ℤ F (Finsupp.equivFunOnFinite.symm ![ν, κ])
  have he : (Finsupp.equivFunOnFinite.symm fun j : Fin 1 ↦
      (Finsupp.equivFunOnFinite.symm ![ν, κ] : Fin 2 →₀ ℕ) j.succ) = Finsupp.single 0 κ := by
    refine Finsupp.ext fun j ↦ ?_
    fin_cases j
    simp
  rw [he] at h
  exact h

/-- The slice homomorphism maps `B_L(v, q)` over `ℤ[q]⟦v⟧` to `B_L(v, q)` over `ℤ⟦v, q⟧`. -/
theorem exAM_pd_BL_slice (L : ℕ) [NeZero L] :
    (exAM_BL (PowerSeries (MvPolynomial (Fin 1) ℤ)) L PowerSeries.X
        (PowerSeries.C (MvPolynomial.X 0))).map (exAM_slice 1 ℤ) =
      exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1) := by
  rw [exAM_pd_BL_map, exAM_slice_X, exAM_slice_C, MvPolynomial.rename_X, MvPolynomial.coe_X]
  rfl

/-- `B_L(v, q)` is invertible over `ℤ⟦v, q⟧`, and its inverse is the slice of the inverse over
`ℤ[q]⟦v⟧`. -/
theorem exAM_pd_BL_inv_slice (L : ℕ) [NeZero L] :
    exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1) *
        (exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ = 1 ∧
      (exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ =
        ((exAM_BL (PowerSeries (MvPolynomial (Fin 1) ℤ)) L PowerSeries.X
          (PowerSeries.C (MvPolynomial.X 0)))⁻¹).map (exAM_slice 1 ℤ) := by
  have h := (exAM_pd_BL_inv_coeffMat (MvPolynomial (Fin 1) ℤ) L (MvPolynomial.X 0) exAM_pd_N
    exAM_pd_N_mul 0).1
  have h2 : exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1) *
      ((exAM_BL (PowerSeries (MvPolynomial (Fin 1) ℤ)) L PowerSeries.X
        (PowerSeries.C (MvPolynomial.X 0)))⁻¹).map (exAM_slice 1 ℤ) = 1 := by
    rw [← exAM_pd_BL_slice, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  have h3 := Matrix.inv_eq_right_inv h2
  refine ⟨?_, h3⟩
  rw [h3]
  exact h2

/-- **Periodization** (tex l.4081): the coefficient of `v^ν q^κ` of the entry of `B_L⁻¹` from
`(u, α)` to `(t, β)` is the (finite) sum of the local Green coefficients over the
displacements `t - u + L w`, `w ∈ ℤ³` (cell representatives in `{0, …, L - 1}`). -/
theorem exAM_BL_inv_coeff (L : ℕ) [NeZero L] (u t : InfraSite L) (α β : Fin 22) (ν κ : ℕ) :
    (Function.support fun w : Fin 3 → ℤ ↦
        exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i)).Finite ∧
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ])
          ((exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹
            (exAL_cell L u α) (exAL_cell L t β)) =
        ∑ᶠ w : Fin 3 → ℤ,
          exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i) := by
  have hcoeff := (exAM_pd_BL_inv_coeffMat (MvPolynomial (Fin 1) ℤ) L (MvPolynomial.X 0)
    exAM_pd_N exAM_pd_N_mul ν).2
  have h := congrFun (congrFun hcoeff (exAL_cell L u α)) (exAL_cell L t β)
  rw [Matrix.map_apply, exAM_pd_per_apply, exAL_site_cell, exAL_site_cell, exAL_label_cell,
    exAL_label_cell] at h
  obtain ⟨h1, h2⟩ := exAM_pd_fibre (MvPolynomial (Fin 1) ℤ) L u t (exAM_pd_G ν α β)
  constructor
  · refine h1.subset fun w hw ↦ ?_
    rw [Function.mem_support] at hw ⊢
    intro h0
    apply hw
    rw [exAM_pd_gam_single, h0]
    rfl
  · rw [(exAM_pd_BL_inv_slice L).2, Matrix.map_apply, exAM_pd_slice_coeff, h, ← exAM_pd_G, h2]
    simp only [exAM_pd_gam_single]
    exact (MvPolynomial.coeffAddMonoidHom (Finsupp.single 0 κ)).map_finsum h1

/-- The periodization for `L = 2m + 5` at thermal degree `ν ≤ m` needs at most the 27 windings
`w ∈ {-1, 0, 1}³` (tex l.4082). -/
theorem exAM_BL_inv_coeff_box (m ν : ℕ) (hν : ν ≤ m) (L : ℕ) [NeZero L] (hL : L = 2 * m + 5)
    (u t : InfraSite L) (α β : Fin 22) (κ : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ])
        ((exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹
          (exAL_cell L u α) (exAL_cell L t β)) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-1 : ℤ) 1),
        exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i) := by
  rw [(exAM_BL_inv_coeff L u t α β ν κ).2]
  refine finsum_eq_sum_of_support_subset _ fun w hw ↦ ?_
  rw [Function.mem_support] at hw
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  by_contra hc
  refine hw (exAM_windings m ν hν L hL u t α β κ w ⟨i, ?_⟩)
  rw [le_abs]
  omega

/-- The periodization with 27 windings in `R_p⟦v, q⟧`. -/
theorem exAM_BLp_inv_coeff_box (p m ν : ℕ) (hν : ν ≤ m) (L : ℕ) [NeZero L]
    (hL : L = 2 * m + 5) (u t : InfraSite L) (α β : Fin 22) (κ : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![ν, κ])
        ((exAM_BLp p L)⁻¹ (exAL_cell L u α) (exAL_cell L t β)) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-1 : ℤ) 1),
        ((exAM_gam α β ν κ (fun i ↦ ((t i).val : ℤ) - (u i).val + L * w i) : ℤ) :
          ZMod (2 ^ p)) := by
  have hmap : (exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0)
      (MvPowerSeries.X 1)).map (MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))) =
      exAM_BLp p L := by
    rw [exAM_pd_BL_map, MvPowerSeries.map_X, MvPowerSeries.map_X]
    rfl
  have hinv : (exAM_BLp p L)⁻¹ =
      ((exAM_BL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹).map
        (MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))) := by
    apply Matrix.inv_eq_right_inv
    rw [← hmap, ← Matrix.map_mul, (exAM_pd_BL_inv_slice L).1,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hinv, Matrix.map_apply, MvPowerSeries.coeff_map,
    exAM_BL_inv_coeff_box m ν hν L hL u t α β κ, eq_intCast, Int.cast_sum]

end Ising3D
