import Ising.Shared.DifferentialEquations.ConstantTerms.Rational

/-!
# Monomial substitutions and monomial multiplications in `K[v^{±1}]⟦x⟧`

Tools for the encoding of signed lattice-path sums as constant terms (stage E2 of the
fixed-`(r, k)` tower).

* `hopCT_map f` is the ring homomorphism of `ctSeries` induced by an additive map `f` of the
  exponent lattices (`v^m ↦ v^{f m}`, a *monomial substitution*).  It preserves boxes up to a
  constant factor (`hopCT_map_mem_ctBox`) and hence rationality (`hopCT_map_rational`).
  Coefficients: `hopCT_coeff_map_sum` (sum over the fibre), `hopCT_coeff_map_of_injective`,
  `hopCT_coeff_map_of_notMem_range`.
* Coefficients of `y * G`, `u * G`, `y ^ c * G` (`y = X 0`, `u = X 1`).
* `hopCT_exists_inv`: `1 - P` has a rational inverse when the polynomial `P` has no constant
  term.
-/

noncomputable section

open Finset

namespace Ising3D

section map

variable {K ι ι' σ : Type*} [CommRing K]

/-- The monomial substitution `v^m ↦ v^{f m}` on `K[v^{±1}]⟦x⟧`, for an additive map `f` of
the exponent lattices. -/
def hopCT_map (f : (ι → ℤ) →+ (ι' → ℤ)) : ctSeries K ι σ →+* ctSeries K ι' σ :=
  MvPowerSeries.map (AddMonoidAlgebra.mapDomainRingHom K f)

/-- The coefficients of a monomial substitution, as a push-forward of finitely supported
functions. -/
theorem hopCT_coeff_map (f : (ι → ℤ) →+ (ι' → ℤ)) (G : ctSeries K ι σ) (p : σ →₀ ℕ)
    (m' : ι' → ℤ) :
    ctCoeff (hopCT_map f G) p m' =
      Finsupp.mapDomain (⇑f) (MvPowerSeries.coeff p G).coeff m' := by
  rw [ctCoeff, hopCT_map, MvPowerSeries.coeff_map, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.coeff_mapDomain]

/-- The coefficient of `v^{m'}` in a monomial substitution is the sum of the coefficients
over the fibre of `m'`. -/
theorem hopCT_coeff_map_sum [DecidableEq (ι' → ℤ)] (f : (ι → ℤ) →+ (ι' → ℤ))
    (G : ctSeries K ι σ) (p : σ →₀ ℕ) (m' : ι' → ℤ) :
    ctCoeff (hopCT_map f G) p m' =
      ∑ m ∈ (MvPowerSeries.coeff p G).coeff.support, if f m = m' then ctCoeff G p m else 0 := by
  rw [hopCT_coeff_map, Finsupp.mapDomain_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finsupp.single_apply]
  rfl

/-- An injective monomial substitution moves the coefficients. -/
theorem hopCT_coeff_map_of_injective {f : (ι → ℤ) →+ (ι' → ℤ)} (hf : Function.Injective f)
    (G : ctSeries K ι σ) (p : σ →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (hopCT_map f G) p (f m) = ctCoeff G p m := by
  rw [hopCT_coeff_map]
  exact Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hf.injOn (Set.mem_univ m)

/-- Outside the range of the exponent map the coefficients of a monomial substitution
vanish. -/
theorem hopCT_coeff_map_of_notMem_range {f : (ι → ℤ) →+ (ι' → ℤ)} (G : ctSeries K ι σ)
    (p : σ →₀ ℕ) {m' : ι' → ℤ} (h : m' ∉ Set.range f) :
    ctCoeff (hopCT_map f G) p m' = 0 := by
  rw [hopCT_coeff_map]
  exact Finsupp.mapDomain_of_notMem_range _ _ h

/-- An additive map between finite-rank lattices is bounded on boxes. -/
theorem hopCT_map_bound [Fintype ι] [Fintype ι'] (f : (ι → ℤ) →+ (ι' → ℤ)) :
    ∃ C : ℕ, ∀ (m : ι → ℤ) (B : ℕ), (∀ i, |m i| ≤ (B : ℤ)) →
      ∀ i', |f m i'| ≤ ((C * B : ℕ) : ℤ) := by
  classical
  refine ⟨∑ i', ∑ i, (f (Pi.single i 1) i').natAbs, fun m B hm i' ↦ ?_⟩
  have hdec : f m = ∑ i, m i • f (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single m, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h1 : |f m i'| ≤ ∑ i, (B : ℤ) * |f (Pi.single i 1) i'| := by
    rw [hdec, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)
  have h2 : ∑ i, |f (Pi.single i 1) i'| ≤
      ((∑ j', ∑ i, (f (Pi.single i 1) j').natAbs : ℕ) : ℤ) := by
    push_cast
    exact Finset.single_le_sum (f := fun j' ↦ ∑ i, |f (Pi.single i 1) j'|)
      (fun j' _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (Finset.mem_univ i')
  refine h1.trans ?_
  rw [← Finset.mul_sum, Nat.cast_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg _)

/-- A monomial substitution maps a box into a box. -/
theorem hopCT_map_mem_ctBox {f : (ι → ℤ) →+ (ι' → ℤ)} {C : ℕ}
    (hC : ∀ (m : ι → ℤ) (B : ℕ), (∀ i, |m i| ≤ (B : ℤ)) → ∀ i', |f m i'| ≤ ((C * B : ℕ) : ℤ))
    {d B : ℕ} {A : ctSeries K ι σ} (hA : A ∈ ctBox d B) :
    hopCT_map f A ∈ ctBox d (C * B) := by
  classical
  intro p m' h
  rw [hopCT_coeff_map_sum] at h
  obtain ⟨m, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hfm : f m = m'
  · simp only [hfm, ↓reduceIte] at hne
    obtain ⟨h1, h2⟩ := hA p m hne
    exact ⟨h1, fun i' ↦ hfm ▸ hC m B h2 i'⟩
  · simp [hfm] at hne

/-- Monomial substitutions preserve rationality. -/
theorem hopCT_map_rational [Fintype ι] [Fintype ι'] (f : (ι → ℤ) →+ (ι' → ℤ))
    {G : ctSeries K ι σ} (hG : ctRational G) : ctRational (hopCT_map f G) := by
  obtain ⟨C, hC⟩ := hopCT_map_bound f
  obtain ⟨d, B, A, Q, hA, hQ, hu, he⟩ := hG
  refine ⟨d, C * B, hopCT_map f A, hopCT_map f Q, hopCT_map_mem_ctBox hC hA,
    hopCT_map_mem_ctBox hC hQ, hu.map _, ?_⟩
  rw [← map_mul, he]

end map

section monomial

variable {K ι : Type*} [CommRing K]

/-- The value of `ctPair h k` at `0`. -/
@[simp]
theorem hopCT_ctPair_zero (h k : ℕ) : ctPair h k 0 = h := by
  simp [ctPair]

/-- The value of `ctPair h k` at `1`. -/
@[simp]
theorem hopCT_ctPair_one (h k : ℕ) : ctPair h k 1 = k := by
  simp [ctPair]

/-- `ctPair` is injective. -/
theorem hopCT_ctPair_inj {h k h' k' : ℕ} (e : ctPair h k = ctPair h' k') : h = h' ∧ k = k' := by
  have h0 := DFunLike.congr_fun e 0
  have h1 := DFunLike.congr_fun e 1
  simp only [hopCT_ctPair_zero, hopCT_ctPair_one] at h0 h1
  exact ⟨h0, h1⟩

/-- Splitting off `y ^ c` from the exponent `y ^ (c + h) u ^ k`. -/
theorem hopCT_ctPair_add_left (c h k : ℕ) :
    ctPair (c + h) k = Finsupp.single 0 c + ctPair h k := by
  rw [ctPair, ctPair, Finsupp.single_add, add_assoc]

/-- Splitting off `u ^ c` from the exponent `y ^ h u ^ (c + k)`. -/
theorem hopCT_ctPair_add_right (c h k : ℕ) :
    ctPair h (c + k) = Finsupp.single 1 c + ctPair h k := by
  rw [ctPair, ctPair, Finsupp.single_add]
  abel

/-- The coefficients of `y ^ c * G`. -/
theorem hopCT_coeff_X_zero_pow_mul (c : ℕ) (G : ctSeries K ι (Fin 2)) (h k : ℕ) (m : ι → ℤ) :
    ctCoeff (MvPowerSeries.X 0 ^ c * G) (ctPair h k) m =
      if c ≤ h then ctCoeff G (ctPair (h - c) k) m else 0 := by
  classical
  rw [MvPowerSeries.X_pow_eq]
  by_cases hc : c ≤ h
  · obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le hc
    simp only [hc, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hopCT_ctPair_add_left, ctCoeff, MvPowerSeries.coeff_add_monomial_mul, one_mul, ctCoeff]
  · simp only [hc, ↓reduceIte]
    rw [ctCoeff, MvPowerSeries.coeff_monomial_mul]
    have hle : ¬ (Finsupp.single (0 : Fin 2) c ≤ ctPair h k) := by
      intro hle
      have := hle 0
      simp only [Finsupp.single_eq_same, hopCT_ctPair_zero] at this
      exact hc this
    simp [hle]

/-- The coefficients of `u ^ c * G`. -/
theorem hopCT_coeff_X_one_pow_mul (c : ℕ) (G : ctSeries K ι (Fin 2)) (h k : ℕ) (m : ι → ℤ) :
    ctCoeff (MvPowerSeries.X 1 ^ c * G) (ctPair h k) m =
      if c ≤ k then ctCoeff G (ctPair h (k - c)) m else 0 := by
  classical
  rw [MvPowerSeries.X_pow_eq]
  by_cases hc : c ≤ k
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hc
    simp only [hc, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [hopCT_ctPair_add_right, ctCoeff, MvPowerSeries.coeff_add_monomial_mul, one_mul, ctCoeff]
  · simp only [hc, ↓reduceIte]
    rw [ctCoeff, MvPowerSeries.coeff_monomial_mul]
    have hle : ¬ (Finsupp.single (1 : Fin 2) c ≤ ctPair h k) := by
      intro hle
      have := hle 1
      simp only [Finsupp.single_eq_same, hopCT_ctPair_one] at this
      exact hc this
    simp [hle]

/-- The coefficients of `y * G` in positive `y`-degree. -/
theorem hopCT_coeff_X_zero_mul_succ (G : ctSeries K ι (Fin 2)) (h k : ℕ) (m : ι → ℤ) :
    ctCoeff (MvPowerSeries.X 0 * G) (ctPair (h + 1) k) m = ctCoeff G (ctPair h k) m := by
  have := hopCT_coeff_X_zero_pow_mul 1 G (h + 1) k m
  simpa using this

/-- `y * G` has no term of `y`-degree `0`. -/
theorem hopCT_coeff_X_zero_mul_zero (G : ctSeries K ι (Fin 2)) (k : ℕ) (m : ι → ℤ) :
    ctCoeff (MvPowerSeries.X 0 * G) (ctPair 0 k) m = 0 := by
  have := hopCT_coeff_X_zero_pow_mul 1 G 0 k m
  simpa using this

/-- The coefficients of `u * G` in positive `u`-degree. -/
theorem hopCT_coeff_X_one_mul_succ (G : ctSeries K ι (Fin 2)) (h k : ℕ) (m : ι → ℤ) :
    ctCoeff (MvPowerSeries.X 1 * G) (ctPair h (k + 1)) m = ctCoeff G (ctPair h k) m := by
  have := hopCT_coeff_X_one_pow_mul 1 G h (k + 1) m
  simpa using this

/-- `u * G` has no term of `u`-degree `0`. -/
theorem hopCT_coeff_X_one_mul_zero (G : ctSeries K ι (Fin 2)) (h : ℕ) (m : ι → ℤ) :
    ctCoeff (MvPowerSeries.X 1 * G) (ctPair h 0) m = 0 := by
  have := hopCT_coeff_X_one_pow_mul 1 G h 0 m
  simpa using this

/-- `ctCoeff` of a difference. -/
theorem hopCT_coeff_sub {σ : Type*} (F G : ctSeries K ι σ) (s : σ →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (F - G) s m = ctCoeff F s m - ctCoeff G s m := by
  simp [ctCoeff, AddMonoidAlgebra.coeff_sub]

open Classical in
/-- `ctCoeff` of a constant Laurent monomial. -/
theorem hopCT_coeff_C_single {σ : Type*} (g : ι → ℤ) (c : K) (s : σ →₀ ℕ) (m : ι → ℤ) :
    ctCoeff (MvPowerSeries.C (AddMonoidAlgebra.single g c) : ctSeries K ι σ) s m =
      if s = 0 ∧ g = m then c else 0 := by
  rw [ctCoeff, MvPowerSeries.coeff_C]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, true_and, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  · simp [hs]

/-- If the polynomial `P` has no constant term, `1 - P` has a rational inverse. -/
theorem hopCT_exists_inv {σ : Type*} [Fintype ι] (P : MvPolynomial σ (ctLaurent K ι))
    (hP : MvPolynomial.constantCoeff P = 0) :
    ∃ T : ctSeries K ι σ, ctRational T ∧ (1 - (P : ctSeries K ι σ)) * T = 1 := by
  have hQ : IsUnit (MvPolynomial.constantCoeff (1 - P)) := by
    rw [map_sub, map_one, hP, sub_zero]
    exact isUnit_one
  have hcoe : ((1 - P : MvPolynomial σ (ctLaurent K ι)) : ctSeries K ι σ) =
      1 - (P : ctSeries K ι σ) := by
    have := (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := ctLaurent K ι)).map_sub 1 P
    simpa using this
  have hu : IsUnit (1 - (P : ctSeries K ι σ)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← hcoe]
    have hcc : MvPowerSeries.constantCoeff
        ((1 - P : MvPolynomial σ (ctLaurent K ι)) : MvPowerSeries σ (ctLaurent K ι)) =
        MvPolynomial.constantCoeff (1 - P) := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        MvPolynomial.constantCoeff_eq]
    rwa [hcc]
  obtain ⟨T, hT⟩ := hu.exists_right_inv
  refine ⟨T, ctRational_of_mvPolynomial_mul_eq 1 (1 - P) hQ ?_, hT⟩
  rw [hcoe, hT, MvPolynomial.coe_one]

end monomial

end Ising3D
