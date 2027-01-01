import Ising.Shared.Anisotropic.Rays.Generic

/-!
# The Euler jets `Θ^k F`, `Θ = q ∂_q + u ∂_u`, in terms of the jets `δ^a ∂_q^b F`

`Θ^k G = δ^k G + (a sum of terms q^b δ^a ∂_q^b G with b ≥ 1)` (`ray_iterEuler_eq`): the Euler
operator maps `q^b δ^a ∂_q^b G` to
`b q^b δ^a ∂_q^b G + q^{b+1} δ^a ∂_q^{b+1} G + q^b δ^{a+1} ∂_q^b G`. Substituting these
expressions in a polynomial relation between the `Θ^k F` gives a relation between the jets of
`F`; it is non-zero because setting the jet variables with `b ≥ 1` to zero recovers the original
polynomial (`ray_no_relation_euler`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

variable {A : Type*} [CommRing A]

/-- The Euler operator is additive. -/
theorem ray_euler_add (G H : MvPowerSeries (Fin 2) A) :
    ray_euler (G + H) = ray_euler G + ray_euler H := by
  simp only [ray_euler, map_add]
  ring

/-- The Euler operator kills `0`. -/
theorem ray_euler_zero : ray_euler (0 : MvPowerSeries (Fin 2) A) = 0 := by
  simp [ray_euler]

/-- The Leibniz rule for the Euler operator. -/
theorem ray_euler_mul (G H : MvPowerSeries (Fin 2) A) :
    ray_euler (G * H) = ray_euler G * H + G * ray_euler H := by
  simp only [ray_euler, Derivation.leibniz, smul_eq_mul]
  ring

/-- `Θ q^b = b q^b`. -/
theorem ray_euler_X_zero_pow (b : ℕ) :
    ray_euler ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) ^ b) =
      b • (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) ^ b := by
  classical
  induction b with
  | zero => simp [ray_euler]
  | succ b ih =>
    have hX : ray_euler (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) = MvPowerSeries.X 0 := by
      simp [ray_euler]
    rw [pow_succ, ray_euler_mul, ih, hX, succ_nsmul, smul_mul_assoc]

/-- `∂_q` commutes with `δ = u ∂_u`. -/
theorem ray_pderiv_zero_delta (H : MvPowerSeries (Fin 2) A) :
    MvPowerSeries.pderiv 0 (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H) =
      MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 H) := by
  classical
  have hcomm : MvPowerSeries.pderiv 0 (MvPowerSeries.pderiv 1 H) =
      MvPowerSeries.pderiv 1 (MvPowerSeries.pderiv 0 H) := by
    ext m
    simp only [MvPowerSeries.coeff_pderiv, Finsupp.coe_add, Pi.add_apply]
    rw [add_right_comm m]
    simp
    ring
  rw [Derivation.leibniz, MvPowerSeries.pderiv_X, hcomm]
  simp

/-- One more `∂_q` at `a = 0`. -/
theorem ray_mixedJet_zero_succ (G : MvPowerSeries (Fin 2) A) (b : ℕ) :
    spread_mixedJet G 0 (b + 1) = MvPowerSeries.pderiv 0 (spread_mixedJet G 0 b) := by
  simp only [spread_mixedJet, Function.iterate_zero, id_eq]
  rw [Function.iterate_succ_apply']

/-- `∂_q (δ^a ∂_q^b G) = δ^a ∂_q^{b+1} G`. -/
theorem ray_pderiv_zero_mixedJet (G : MvPowerSeries (Fin 2) A) (a b : ℕ) :
    MvPowerSeries.pderiv 0 (spread_mixedJet G a b) = spread_mixedJet G a (b + 1) := by
  induction a with
  | zero => rw [ray_mixedJet_zero_succ]
  | succ a ih =>
    rw [spread_mixedJet_succ_left, ray_pderiv_zero_delta, ih, ← spread_mixedJet_succ_left]

/-- `Θ (δ^a ∂_q^b G) = q δ^a ∂_q^{b+1} G + δ^{a+1} ∂_q^b G`. -/
theorem ray_euler_mixedJet (G : MvPowerSeries (Fin 2) A) (a b : ℕ) :
    ray_euler (spread_mixedJet G a b) =
      MvPowerSeries.X 0 * spread_mixedJet G a (b + 1) + spread_mixedJet G (a + 1) b := by
  rw [ray_euler, ray_pderiv_zero_mixedJet, ← spread_mixedJet_succ_left]

/-- The monomial `q^b Y_{a,b}` in the jet variables. -/
def ray_zForm (ab : ℕ × ℕ) : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) A) :=
  MvPolynomial.C (MvPolynomial.X 0 ^ ab.2) * MvPolynomial.X ab

/-- The value of `q^b Y_{a,b}` on the jets of `G`. -/
theorem ray_aeval_zForm (G : MvPowerSeries (Fin 2) A) (ab : ℕ × ℕ) :
    MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ spread_mixedJet G ab.1 ab.2)
        (ray_zForm ab : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) A)) =
      MvPowerSeries.X 0 ^ ab.2 * spread_mixedJet G ab.1 ab.2 := by
  rw [ray_zForm, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, spread_algebraMap_mvCoe,
    MvPolynomial.coe_pow, MvPolynomial.coe_X]

/-- The sums of monomials `q^b Y_{a,b}` with `b ≥ 1`. -/
def ray_higherForms : AddSubmonoid (MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) A)) :=
  AddSubmonoid.closure {p | ∃ ab : ℕ × ℕ, 1 ≤ ab.2 ∧ p = ray_zForm ab}

/-- The values of the forms in `ray_higherForms` on the jets of `G` are stable under the Euler
operator. -/
theorem ray_euler_aeval_higherForms (G : MvPowerSeries (Fin 2) A)
    (n : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) A)) (hn : n ∈ ray_higherForms) :
    ∃ n' ∈ (ray_higherForms : AddSubmonoid (MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) A))),
      ray_euler (MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ spread_mixedJet G ab.1 ab.2) n) =
        MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ spread_mixedJet G ab.1 ab.2) n' := by
  induction hn using AddSubmonoid.closure_induction with
  | mem p hp =>
    obtain ⟨⟨a, b⟩, hb, rfl⟩ := hp
    have hgen : ∀ ab : ℕ × ℕ, 1 ≤ ab.2 → (ray_zForm ab :
        MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) A)) ∈ ray_higherForms := fun ab h ↦
      AddSubmonoid.subset_closure ⟨ab, h, rfl⟩
    refine ⟨b • ray_zForm (a, b) + (ray_zForm (a, b + 1) + ray_zForm (a + 1, b)),
      add_mem (nsmul_mem (hgen _ hb) _) (add_mem (hgen _ (Nat.le_add_left 1 b)) (hgen _ hb)),
      ?_⟩
    rw [map_add, map_add, map_nsmul, ray_aeval_zForm, ray_aeval_zForm, ray_aeval_zForm,
      ray_euler_mul, ray_euler_X_zero_pow, ray_euler_mixedJet]
    simp only [smul_mul_assoc, pow_succ]
    ring
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, ray_euler_zero]⟩
  | add p q _ _ hp hq =>
    obtain ⟨p', hp', hpe⟩ := hp
    obtain ⟨q', hq', hqe⟩ := hq
    exact ⟨p' + q', add_mem hp' hq', by rw [map_add, ray_euler_add, hpe, hqe, map_add]⟩

/-- **`Θ^k G = δ^k G + (terms q^b δ^a ∂_q^b G with b ≥ 1)`.** -/
theorem ray_iterEuler_eq (G : MvPowerSeries (Fin 2) A) (k : ℕ) :
    ∃ n ∈ (ray_higherForms : AddSubmonoid (MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) A))),
      ray_euler^[k] G = spread_mixedJet G k 0 +
        MvPolynomial.aeval (fun ab : ℕ × ℕ ↦ spread_mixedJet G ab.1 ab.2) n := by
  induction k with
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, add_zero]; rfl⟩
  | succ k ih =>
    obtain ⟨n, hn, hk⟩ := ih
    obtain ⟨n', hn', hn'e⟩ := ray_euler_aeval_higherForms G n hn
    refine ⟨ray_zForm (k, 1) + n',
      add_mem (AddSubmonoid.subset_closure ⟨(k, 1), le_rfl, rfl⟩) hn', ?_⟩
    rw [Function.iterate_succ_apply', hk, ray_euler_add, ray_euler_mixedJet, hn'e, map_add,
      ray_aeval_zForm]
    simp only [pow_one]
    ring

/-- The projection `Y_{a,0} ↦ Y_a`, `Y_{a,b} ↦ 0` for `b ≥ 1`. -/
def ray_proj : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) A) →ₐ[MvPolynomial (Fin 2) A]
    MvPolynomial ℕ (MvPolynomial (Fin 2) A) :=
  MvPolynomial.aeval fun ab : ℕ × ℕ ↦ if ab.2 = 0 then MvPolynomial.X ab.1 else 0

/-- The projection kills the forms in `ray_higherForms`. -/
theorem ray_proj_higherForms (n : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) A))
    (hn : n ∈ ray_higherForms) : ray_proj n = 0 := by
  induction hn using AddSubmonoid.closure_induction with
  | mem p hp =>
    obtain ⟨⟨a, b⟩, hb, rfl⟩ := hp
    have hb' : b ≠ 0 := Nat.one_le_iff_ne_zero.mp hb
    rw [ray_zForm, map_mul, ray_proj, MvPolynomial.aeval_X]
    simp [hb']
  | zero => exact map_zero _
  | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]

/-- No non-zero polynomial with coefficients in `ℚ[q, u]` vanishes on the Euler jets `Θ^k F`,
`Θ = q ∂_q + u ∂_u`, of the equal-transverse germ. -/
theorem ray_no_relation_euler (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℚ))
    (hP : MvPolynomial.eval₂ (algebraMap (MvPolynomial (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ))
      (fun k ↦ ray_euler^[k] equalTransverse) P = 0) : P = 0 := by
  choose n hn hΘ using ray_iterEuler_eq equalTransverse
  set ℓ : ℕ → MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℚ) :=
    fun k ↦ MvPolynomial.X (k, 0) + n k with hℓ
  have hQ : MvPolynomial.aeval (R := MvPolynomial (Fin 2) ℚ) ℓ P = 0 := by
    apply spread_no_relation_rat
    rw [MvPolynomial.comp_aeval_apply]
    have hval : (fun k ↦ MvPolynomial.aeval
        (fun ab : ℕ × ℕ ↦ spread_mixedJet equalTransverse ab.1 ab.2) (ℓ k)) =
        fun k ↦ ray_euler^[k] equalTransverse := by
      funext k
      rw [hℓ, map_add, MvPolynomial.aeval_X, hΘ k]
    rw [hval, MvPolynomial.aeval_def]
    exact hP
  have hproj : ray_proj (MvPolynomial.aeval (R := MvPolynomial (Fin 2) ℚ) ℓ P) = P := by
    rw [MvPolynomial.comp_aeval_apply]
    have hval : (fun k ↦ ray_proj (ℓ k)) = MvPolynomial.X := by
      funext k
      rw [hℓ, map_add, ray_proj_higherForms (n k) (hn k), add_zero, ray_proj,
        MvPolynomial.aeval_X]
      simp
    rw [hval, MvPolynomial.aeval_X_left_apply]
  rw [← hproj, hQ, map_zero]

end

end Ising3D
