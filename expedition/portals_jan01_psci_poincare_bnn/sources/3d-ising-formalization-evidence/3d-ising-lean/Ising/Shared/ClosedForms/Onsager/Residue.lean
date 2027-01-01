import Ising.Shared.ClosedForms.Onsager.Definitions

/-!
# Onsager-type closed forms: the residue step

Write a combination of operator monomials as `Σ_γ ∂_z^γ P_γ` with `P_γ = Σ c_{α,a,γ} t^α δ^a`;
the `P_γ` commute with the angle derivatives and with multiplication by angle monomials. Let
`β` be minimal among the `γ` with `P_γ ≠ 0`. Multiplying `Σ_γ ∂_z^γ P_γ h = 0` by `z^β` and
taking the residue in the angles, integration by parts
`Res(z^β ∂_z^γ u) = (-1)^{|γ|} (β)_γ Res(z^{β-γ} u)` (falling factorials, zero unless `γ ≤ β`)
leaves `(-1)^{|β|} β! P_β Res(h) = 0`. Hence `Res(h)` satisfies the nonzero equation
`P_β Res(h) = 0`. With `h = z^{-1} g` the residue is the torus mean of `g`.

Implementation: the residue of `z^β u` is the coefficient of `u` at `d = -𝟙 - β`. The angle
coefficient `[z^d]` (taken coefficientwise in the couplings) is the `ℂ`-linear map
`onsager_res_angleCoeff d`. The coefficient formula
`[z^d] ∂_z^γ u = (∏_j ∏_{i < γ_j} (d_j + 1 + i)) [z^{d + γ}] u` gives
`[z^d] (t^α δ^a ∂_z^γ h) = K(d, γ) t^α δ^a [z^{d+γ}] h`, and for `d = -𝟙 - β` the factor
`K(d, γ) = ∏_j ∏_{i < γ_j} (i - β_j)` vanishes unless `γ ≤ β` and is nonzero for `γ = β`.
-/

namespace Ising3D

/-- Coefficients of an angle derivative: `[z^d] ∂_{z_j} u = (d_j + 1) [z^{d + e_j}] u`. -/
theorem onsager_res_coeff_dz {m : ℕ} (j : Fin m) (u : onsager_Angle m) (d : Fin m →₀ ℤ) :
    (onsager_dz j u).coeff d = ((d j + 1 : ℤ) : ℂ) * u.coeff (d + Finsupp.single j 1) := by
  classical
  change ((Finsupp.lsum ℂ fun b : Fin m →₀ ℤ ↦
      ((b j : ℤ) : ℂ) • Finsupp.lsingle (R := ℂ) (M := ℂ) (b - Finsupp.single j 1)) u.coeff :
        (Fin m →₀ ℤ) →₀ ℂ) d = _
  rw [Finsupp.lsum_apply, Finsupp.sum_apply, Finsupp.sum,
    Finset.sum_eq_single (d + Finsupp.single j 1)]
  · simp
  · intro b _ hb
    have : b - Finsupp.single j 1 ≠ d := fun h ↦ hb (by rw [← h]; abel)
    simp [this]
  · intro hb
    simp [Finsupp.notMem_support_iff.mp hb]

/-- Coefficients of a power of an angle derivative:
`[z^d] ∂_{z_j}^k u = (∏_{i < k} (d_j + 1 + i)) [z^{d + k e_j}] u`. -/
theorem onsager_res_coeff_dz_pow {m : ℕ} (j : Fin m) (k : ℕ) (u : onsager_Angle m)
    (d : Fin m →₀ ℤ) :
    ((onsager_dz j ^ k) u).coeff d =
      (∏ i ∈ Finset.range k, ((d j + 1 + i : ℤ) : ℂ)) *
        u.coeff (d + Finsupp.single j (k : ℤ)) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, onsager_res_coeff_dz, Finset.prod_range_succ,
      add_assoc, ← Finsupp.single_add]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
    push_cast
    ring_nf

/-- Coefficients of a product `∏_{j ∈ l} ∂_{z_j}^{γ_j}` over a list `l` of distinct angle
indices: the factors `∏_{i < γ_j} (d_j + 1 + i)` multiply and the shifts `γ_j e_j` add up. -/
theorem onsager_res_coeff_listProd {m : ℕ} (γ : Fin m →₀ ℕ) (l : List (Fin m)) (hl : l.Nodup)
    (u : onsager_Angle m) (d : Fin m →₀ ℤ) :
    ((l.map fun j ↦ onsager_dz j ^ γ j).prod u).coeff d =
      (l.map fun j ↦ ∏ i ∈ Finset.range (γ j), ((d j + 1 + i : ℤ) : ℂ)).prod *
        u.coeff (d + (l.map fun j ↦ Finsupp.single j (γ j : ℤ)).sum) := by
  induction l generalizing d with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_apply_eq_comp]
    rw [onsager_res_coeff_dz_pow, ih hl.2]
    have : (l.map fun i ↦ ∏ k ∈ Finset.range (γ i),
        (((d + Finsupp.single j (γ j : ℤ)) i + 1 + k : ℤ) : ℂ)) =
        (l.map fun i ↦ ∏ k ∈ Finset.range (γ i), ((d i + 1 + k : ℤ) : ℂ)) := by
      apply List.map_congr_left
      intro i hi
      have hij : j ≠ i := fun h ↦ hl.1 (h ▸ hi)
      simp [hij]
    rw [this, add_assoc, mul_assoc]

/-- Coefficients of an angle derivative power:
`[z^d] ∂_z^γ u = (∏_j ∏_{i < γ_j} (d_j + 1 + i)) [z^{d + γ}] u`. -/
theorem onsager_res_coeff_dzPow {m : ℕ} (γ : Fin m →₀ ℕ) (u : onsager_Angle m)
    (d : Fin m →₀ ℤ) :
    (onsager_dzPow γ u).coeff d =
      (∏ j, ∏ i ∈ Finset.range (γ j), ((d j + 1 + i : ℤ) : ℂ)) *
        u.coeff (d + Finsupp.mapRange (fun k : ℕ ↦ (k : ℤ)) Nat.cast_zero γ) := by
  rw [onsager_dzPow, onsager_res_coeff_listProd γ _ (List.nodup_finRange m), Fin.prod_univ_def]
  congr 3
  rw [← Fin.sum_univ_def]
  ext j
  simp [Finsupp.single_apply]

/-- The angle coefficient `[z^d]`, taken coefficientwise in the couplings, as a `ℂ`-linear map
from series with Laurent-polynomial coefficients to series in the couplings. -/
noncomputable def onsager_res_angleCoeff {n m : ℕ} (d : Fin m →₀ ℤ) :
    onsager_Ser n m →ₗ[ℂ] MvPowerSeries (Fin n) ℂ where
  toFun G := fun e ↦ (MvPowerSeries.coeff e G).coeff d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient of `t^e` in `[z^d] G` is the coefficient of `z^d` in `[t^e] G`. -/
theorem onsager_res_coeff_angleCoeff {n m : ℕ} (d : Fin m →₀ ℤ) (G : onsager_Ser n m)
    (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_res_angleCoeff d G) = (MvPowerSeries.coeff e G).coeff d :=
  rfl

/-- Coefficients of an Euler power: `[t^e] δ^a F = (∏_i e_i^{a_i}) [t^e] F`. -/
theorem onsager_res_coeff_eulerPow {n : ℕ} {R : Type*} [CommSemiring R] (a : Fin n →₀ ℕ)
    (F : MvPowerSeries (Fin n) R) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (onsager_eulerPow a F) =
      (∏ i, ((e i : ℕ) : R) ^ a i) * MvPowerSeries.coeff e F :=
  rfl

/-- Taking the angle coefficient `[z^d]` of `t^α δ^a ∂_z^γ h`: it is
`K(d, γ) t^α δ^a [z^{d + γ}] h` with `K(d, γ) = ∏_j ∏_{i < γ_j} (d_j + 1 + i)`. -/
theorem onsager_res_angleCoeff_op {n m : ℕ} (d : Fin m →₀ ℤ) (α a : Fin n →₀ ℕ)
    (γ : Fin m →₀ ℕ) (h : onsager_Ser n m) :
    onsager_res_angleCoeff d (onsager_op α a γ h) =
      (∏ j, ∏ i ∈ Finset.range (γ j), ((d j + 1 + i : ℤ) : ℂ)) •
        onsager_eulerMono α a (onsager_res_angleCoeff
          (d + Finsupp.mapRange (fun k : ℕ ↦ (k : ℤ)) Nat.cast_zero γ) h) := by
  ext e
  rw [onsager_res_coeff_angleCoeff, onsager_op, onsager_eulerMono, MvPowerSeries.coeff_smul,
    MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hαe
  · change (1 * ((∏ i, (((e - α) i : ℕ) : onsager_Angle m) ^ a i) *
      onsager_dzPow γ (MvPowerSeries.coeff (e - α) h))).coeff d = _
    rw [onsager_res_coeff_eulerPow, one_mul, one_mul]
    simp only [← Nat.cast_pow, ← Nat.cast_prod]
    rw [AddMonoidAlgebra.coeff_natCast_mul, onsager_res_coeff_dzPow,
      onsager_res_coeff_angleCoeff]
    ring
  · simp

/-- **Residue step.** If a nonzero combination of operator monomials `t^α δ^a ∂_z^γ` annihilates
`h`, then the residue of `h` in the angles is annihilated by a nonzero linear partial
differential operator in the couplings. -/
theorem onsager_eulerAnnihilated_residue {n m : ℕ} {h : onsager_Ser n m}
    {c : ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) × (Fin m →₀ ℕ) →₀ ℂ} (hc : c ≠ 0)
    (hch : onsager_opApply c h = 0) : onsager_EulerAnnihilated (onsager_residue h) := by
  classical
  obtain ⟨β, hβS, hβmin⟩ := (c.support.image Prod.snd).exists_minimal
    ((Finsupp.support_nonempty_iff.mpr hc).image _)
  set βZ : Fin m →₀ ℤ := Finsupp.mapRange (fun k : ℕ ↦ (k : ℤ)) Nat.cast_zero β with hβZ
  set d : Fin m →₀ ℤ := onsager_negOne m - βZ with hd
  have hdj : ∀ j, d j = -1 - (β j : ℤ) := fun j ↦ by
    simp [hd, hβZ, onsager_negOne]
  set K : ℂ := ∏ j, ∏ i ∈ Finset.range (β j), ((d j + 1 + i : ℤ) : ℂ) with hK
  have hK0 : K ≠ 0 := by
    rw [hK, Finset.prod_ne_zero_iff]
    intro j _
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hdj j, Int.cast_ne_zero]
    omega
  have hres : onsager_res_angleCoeff (d + βZ) h = onsager_residue h := by
    rw [hd, sub_add_cancel]
    rfl
  have hterm : ∀ p ∈ c.support,
      onsager_res_angleCoeff d (c p • onsager_op p.1.1 p.1.2 p.2 h) =
        if p.2 = β then K • (c p • onsager_eulerMono p.1.1 p.1.2 (onsager_residue h))
        else 0 := by
    intro p hp
    rw [map_smul, onsager_res_angleCoeff_op]
    split_ifs with hpβ
    · rw [hpβ, ← hβZ, hres, smul_comm]
    · have hz : (∏ j, ∏ i ∈ Finset.range (p.2 j), ((d j + 1 + i : ℤ) : ℂ)) = 0 := by
        obtain ⟨j, hj⟩ : ∃ j, β j < p.2 j := by
          by_contra hcon
          push Not at hcon
          exact hpβ (le_antisymm (fun j ↦ hcon j)
            (hβmin (Finset.mem_image_of_mem _ hp) (fun j ↦ hcon j)))
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
        rw [hdj j]
        push_cast
        ring
      rw [hz, zero_smul, smul_zero]
  have h0 := congrArg (onsager_res_angleCoeff (n := n) d) hch
  rw [map_zero, onsager_opApply, map_finsuppSum, Finsupp.sum, Finset.sum_congr rfl hterm] at h0
  have hinj : Set.InjOn (fun q : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) ↦ (q, β))
      ((fun q : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) ↦ (q, β)) ⁻¹' ↑c.support) :=
    fun _ _ _ _ hq ↦ (Prod.mk.inj hq).1
  rw [← Finset.sum_preimage (fun q ↦ (q, β)) c.support hinj] at h0
  swap
  · intro x _ hx
    have : x.2 ≠ β := fun hx2 ↦ hx ⟨x.1, by rw [← hx2]⟩
    simp [this]
  refine ⟨Finsupp.comapDomain (fun q ↦ (q, β)) c hinj, ?_, ?_⟩
  · obtain ⟨p, hp, hpβ⟩ := Finset.mem_image.mp hβS
    intro h0'
    have := congrArg (· p.1) h0'
    simp only [Finsupp.comapDomain_apply, Finsupp.coe_zero, Pi.zero_apply, ← hpβ] at this
    exact (Finsupp.mem_support_iff.mp hp) this
  · simp only [↓reduceIte, ← Finset.smul_sum] at h0
    rw [Finsupp.sum]
    simpa [hK0] using h0

/-- The residue of `z^{-1} g` is the torus mean (constant term) of `g`. -/
theorem onsager_residue_zInv {n m : ℕ} (g : onsager_Ser n m) :
    onsager_residue (onsager_zInv g) = onsager_torusMean g := by
  ext e
  change (MvPowerSeries.coeff e (onsager_zInv g)).coeff (onsager_negOne m) =
    (MvPowerSeries.coeff e g).coeff 0
  rw [onsager_zInv, MvPowerSeries.coeff_C_mul, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    neg_add_cancel]

/-- `z^{-1} g` is rational when `g` is. -/
theorem onsager_isRat_zInv {n m : ℕ} {g : onsager_Ser n m} (hg : onsager_IsRat g) :
    onsager_IsRat (onsager_zInv g) := by
  obtain ⟨A, B, hB, hBA⟩ := hg
  refine ⟨MvPolynomial.C (AddMonoidAlgebra.single (onsager_negOne m) (1 : ℂ)) * A, B, hB, ?_⟩
  rw [onsager_zInv, MvPolynomial.coe_mul, MvPolynomial.coe_C, ← hBA]
  ring

end Ising3D
