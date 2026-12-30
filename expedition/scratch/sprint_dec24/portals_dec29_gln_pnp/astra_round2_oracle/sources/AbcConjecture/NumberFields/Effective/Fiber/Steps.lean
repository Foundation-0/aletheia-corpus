import AbcConjecture.NumberFields.Effective.Fiber.StatementImplications

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Fiber.FiberCurveBound.StepFib
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Fiber

theorem geo {L : Type} [RkLat L] (v : Place L) (x0 x1 z : Fil L) (m : ℝ≥0) (X c : ℝ)
    (hX0 : nrm x0.ctr = X) (hX1 : nrm x1.ctr = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.nu (m • z))) :
    dist (v.nu (m • x0)) (v.nu (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have X0 : 0 ≤ X := hX0 ▸ nrm_nonneg _
  have m0 : (0 : ℝ) ≤ m := m.2
  have near : dist (v.nu (m • x0)) (v.nu (m • z)) ≤ 2 * m := by
    refine (v.nu_ray_laws _ _).1.trans ?_
    rw [Fil.centering_smul, Fil.centering_smul, HCone.dist_smul]
    have h : dist x0.ctr z.ctr ≤ 2 := (Fil.dist_centered_le₂ v.mass_one x0 z).trans ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.nu (m • x0)) Chain.o = m * X := by rw [v.dist_nu_o, Fil.centering_smul, HCone.nrm_smul, hX0]
  have ho : dist (v.nu (m • z)) Chain.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.nu (m • z)) (v.nu (m • x0)) Chain.o, dist_comm (v.nu (m • z)) (v.nu (m • x0))]
  have hvol := (v.nu_ray_laws (m • z) (m • z)).2.1
  have auxiliaryFunction₃ := (v.busemann_nu_bounds (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.nu (m • z)) = m * v.b x1 (v.nu (m • z)) := by
    have h := v.b_smul m 0 x1 (v.nu (m • z))
    rwa [Fil.addConst_zero] at h
  rw [bs, Fil.centering_smul, HCone.nrm_smul, hX1] at auxiliaryFunction₃
  have d0 := dist_nonneg (x := v.nu (m • z)) (y := Chain.o)
  have sq : dist (v.nu (m • z)) Chain.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.nu (m • z)) (v.nu (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.nu (m • x0)) (v.nu (m • z)) (v.nu (m • x1))]

theorem stepFib (hOff : OffNodesOfAdmissible) (hFin : FibFin) (hNrm : NrmFibEq) : StepFib := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hnilValid : F.IsAdmissibleFiberPoint (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have off0 := hOff F (0, 1) hnilValid
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.contact F.E (by simpa [qq] using off0)
  have hRR : F.E.RR = k * ρ := by simp [HarderNarasimhan.Data.RR, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.lab]; exact d.D_mv _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hRR, F.H_eq, Datum.tot]
    push_cast
    ring
  dsimp only
  have oku : F.IsAdmissibleFiberPoint ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have offu := hOff F ((u : ℤ), 1) oku
  obtain ⟨fin0, int0, -, -⟩ := hFin F S (0, 1) hy hnilValid
  obtain ⟨z, fz, -, dz, iz⟩ := TameOperations.exists_smul d fin0 ((k : ℝ≥0)⁻¹)
  have iz' : HarderNarasimhan.IsIntegerLabel z (ρ + 1) := by
    have h := iz _ int0
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [qq] using offu) fz iz'
  have ct := HarderNarasimhan.ct A.mass F.E.toData hk 1 (by simp) (by simpa [qq] using off0) k (by simp) (by positivity) z (ρ + 1) iz'
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at ct
  have short := Fil.dist_centered_le₂ (A.pl ℓ).mass_one z ((k : ℝ≥0)⁻¹ • F.E.fib (0, 1))
  rw [Fil.centering_smul] at short
  have e0 : F.fib (0, 1) = F.E.fib (0, 1) := by simp only [Datum.fib, qq, Int.cast_zero, Int.cast_one]
  have e1 : F.fib ((u : ℤ), 1) = F.E.fib (((u : ℤ) : ℚ), 1) := by simp only [Datum.fib, qq, Int.cast_one]
  have dz' : dist z ((k : ℝ≥0)⁻¹ • F.E.fib (0, 1)) ≤ 2 := by rw [← e0]; exact dz
  have Y0 : 0 ≤ nrm (F.E.fib (0, 1)).ctr := nrm_nonneg _
  have hQ : nrm (F.E.fib (0, 1)).ctr ^ 2 / k - 2 * nrm (F.E.fib (0, 1)).ctr ≤
      (F.E.h A.mass).conInt 1 z (ρ + 1) - z.mean * ∑ v, (F.E.z v).mean := by
    nlinarith [ct, mul_le_mul_of_nonneg_right (short.trans dz') Y0]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((nrm (F.fib (0, 1)).ctr / k) ^ 2 - 2 * (nrm (F.fib (0, 1)).ctr / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.fib ((u : ℤ), 1)) ((A.pl ℓ).nu (m • z)) := by
    have h := (A.pl ℓ).b_smul (k : ℝ≥0)⁻¹ 0 (F.fib ((u : ℤ), 1)) ((A.pl ℓ).nu (m • z))
    rw [Fil.addConst_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (nrm (F.E.fib (0, 1)).ctr ^ 2 / k - 2 * nrm (F.E.fib (0, 1)).ctr) - 2 * ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.fib (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).nu (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hX0 : nrm ((k : ℝ≥0)⁻¹ • F.fib (0, 1)).ctr = nrm (F.fib (0, 1)).ctr / k := by
    rw [Fil.centering_smul, HCone.nrm_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : nrm ((k : ℝ≥0)⁻¹ • F.fib ((u : ℤ), 1)).ctr = nrm (F.fib (0, 1)).ctr / k := by
    rw [Fil.centering_smul, HCone.nrm_smul, hNrm F _ _ oku hnilValid, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  refine (geo (A.pl ℓ) _ _ z m _ _ hX0 hX1 dz hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem stepFib_of : StepFib_of := fun _ _ _ hOff hFin hNrm => stepFib hOff hFin hNrm

end AbcNumberFields.E.Fiber.FiberCurveBound.StepFib
