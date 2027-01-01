import Ising.PaperII.ClosedForms.Decomposition.Definitions
import Ising.PaperII.ClosedForms.Decomposition.Jacobi
import Ising.PaperII.ClosedForms.Frobenius.Definitions
import Ising.PaperII.Automata.GreenFunctions.Green
import Ising.Shared.ClosedForms.Onsager.LogEuler

/-!
# Stage NoGoD: the Pfaffian part is an Onsager-type term

The symbol `𝒜(z, X) = A₀ + z 𝒜₁` of the decorated cubic lattice (stage AK) is an `18 × 18`
matrix whose determinant `P = det 𝒜` (`noGoD_P`) is a polynomial in the coupling `z` with
Laurent-polynomial coefficients in three angles, with `P(0, X) = 1` and integer coefficients.
This file proves that the torus mean of its logarithm is the explicit series

`TM log det 𝒜 = 2 F_pf = ∑_{n ≥ 1} τ_{n-1} zⁿ / n`,   `τ_k = [z^k X^0] Tr(𝒜₁ 𝒢)`,

where `𝒢 = 𝒜⁻¹` is the Green matrix of stage AK (`noGoD_torusMean_log`).

* Transport of coefficients: `noGoD_lau_coeff`, `noGoD_lau_coeff_zero` (the map `noGoD_lau`
  keeps the integer coefficients and in particular the constant term in the angles).
* The Green coefficients: `noGoD_tau_eq` (`τ_k` in terms of `cubAK_g`), the transpose symmetry
  `𝒢(z, X)ᵀ = -𝒢(z, X⁻¹)` (`noGoD_green_transpose`, `noGoD_g_transpose`) and `noGoD_tau_even`
  (`τ_k = -2 ∑_i g_{a_i b_i}(e_i; k)`).
* The symbol as a polynomial matrix: `noGoD_symPoly_apply`, `noGoD_P_constantCoeff`
  (`P(0, X) = det A₀ = 1`), `noGoD_P_intSym` (integer coefficients; the symbol is the image of
  the integral matrix `noGoD_symInt`).
* The transport `noGoD_phi : Λ⟦z⟧ →+* onsager_Ser 1 3` (coefficients mapped by `noGoD_lau`,
  the variable `z` renamed to the coupling `t_0` of `Fin 1`) with `noGoD_phi_coeff`. It maps
  the symbol of stage AK to the coercion `noGoD_symSer` of `noGoD_symPoly`, hence `𝒢` to a
  two-sided inverse `noGoD_GSer` (`noGoD_symSer_inv`).
* Jacobi's formula (`noGoD_jacobi`) for the Euler derivation `θ = t_0 ∂/∂t_0`:
  `θ det 𝒜 = det 𝒜 · t_0 Tr(𝒜₁ 𝒢)` (`noGoD_euler_det`), hence
  `θ log det 𝒜 = t_0 Tr(𝒜₁ 𝒢)` (`noGoD_euler_log`); taking the torus mean and comparing
  coefficients gives `(k + 1) [t_0^{k+1}] TM log det 𝒜 = τ_k` (`noGoD_coeff_torusMean_log`).

Technical remark: the unifier needs `maxSynthPendingDepth 3` in `noGoD_P_constantCoeff` to
identify two instance paths of the ring `onsager_Angle 3`; without it the elaborator starts
unfolding an `18 × 18` determinant.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The transport of the Laurent coefficients -/

/-- The coefficients of the transported Laurent polynomial: the coefficient of `z^b` in
`noGoD_lau f` is the integer coefficient of `X^b` in `f`. -/
theorem noGoD_lau_coeff (f : cubAK_Lau) (b : Fin 3 →₀ ℤ) :
    (noGoD_lau f).coeff b = ((f.coeff (b : Fin 3 → ℤ) : ℤ) : ℂ) := by
  have hinj : Function.Injective
      ((Finsupp.addEquivFunOnFinite (ι := Fin 3) (M := ℤ)).symm.toAddMonoidHom) :=
    (Finsupp.addEquivFunOnFinite (ι := Fin 3) (M := ℤ)).symm.injective
  have hb : b = (Finsupp.addEquivFunOnFinite (ι := Fin 3) (M := ℤ)).symm.toAddMonoidHom
      (b : Fin 3 → ℤ) := by
    ext i
    rfl
  rw [noGoD_lau, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom, eq_intCast,
    AddMonoidAlgebra.mapDomainRingHom_apply]
  change ((Finsupp.mapDomain _ f.coeff b : ℤ) : ℂ) = _
  conv_lhs => rw [hb]
  rw [Finsupp.mapDomain_apply_of_injective hinj]

/-- The constant term in the angles is preserved by the transport. -/
theorem noGoD_lau_coeff_zero (f : cubAK_Lau) :
    (noGoD_lau f).coeff 0 = ((f.coeff 0 : ℤ) : ℂ) :=
  noGoD_lau_coeff f 0

/-- The constant term of `X^r f` is the coefficient of `X^{-r}` in `f`. -/
theorem noGoD_coeff_mono_mul (r : Fin 3 → ℤ) (f : cubAK_Lau) :
    (cubAK_mono r * f).coeff 0 = f.coeff (-r) := by
  rw [cubAK_mono, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, add_zero]

/-! ### The Green coefficients of `τ_k` -/

/-- `τ_k = ∑_i (g_{b_i a_i}(-e_i; k) - g_{a_i b_i}(e_i; k))`. -/
theorem noGoD_tau_eq (k : ℕ) :
    noGoD_tau k = ∑ i : Fin 3, (cubAK_g (-cubAK_unit i) k (cubAK_in i) (cubAK_out i) -
      cubAK_g (cubAK_unit i) k (cubAK_out i) (cubAK_in i)) := by
  rw [noGoD_tau, cubAK_A1, Finset.sum_mul, Matrix.trace_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_mul, Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul,
    smul_eq_mul, smul_eq_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    noGoD_coeff_mono_mul, noGoD_coeff_mono_mul, neg_neg]
  rfl

/-! ### The transpose symmetry of the Green function -/

/-- The inversion `X ↦ X⁻¹` on coefficients: the coefficient of `X^r` in `f(X⁻¹)` is the
coefficient of `X^{-r}` in `f`. -/
theorem noGoD_inv_coeff (f : cubAK_Lau) (r : Fin 3 → ℤ) :
    (cubAK_inv f).coeff r = f.coeff (-r) := by
  have hinj : Function.Injective (negAddMonoidHom : (Fin 3 → ℤ) →+ (Fin 3 → ℤ)) :=
    neg_injective
  rw [cubAK_inv, AddMonoidAlgebra.mapDomainRingHom_apply]
  change Finsupp.mapDomain _ f.coeff r = _
  conv_lhs => rw [← neg_neg r]
  exact Finsupp.mapDomain_apply_of_injective hinj f.coeff (-r)

/-- **`𝒢(z, X)ᵀ = -𝒢(z, X⁻¹)`**: the transpose symmetry of the symbol passes to its inverse. -/
theorem noGoD_green_transpose :
    cubAK_G.transpose = -(cubAK_G.map (PowerSeries.map cubAK_inv)) := by
  have h1 : cubAK_G.transpose * cubAK_symbol.transpose = 1 := by
    rw [← Matrix.transpose_mul, cubAK_symbol_inv.2.1, Matrix.transpose_one]
  have h2 : cubAK_symbol.map (PowerSeries.map cubAK_inv) *
      cubAK_G.map (PowerSeries.map cubAK_inv) = 1 := by
    rw [← Matrix.map_mul, cubAK_symbol_inv.2.1, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [cubAK_symbol_transpose] at h1
  calc cubAK_G.transpose
      = cubAK_G.transpose * (cubAK_symbol.map (PowerSeries.map cubAK_inv) *
          cubAK_G.map (PowerSeries.map cubAK_inv)) := by rw [h2, mul_one]
    _ = -((cubAK_G.transpose * -(cubAK_symbol.map (PowerSeries.map cubAK_inv))) *
          cubAK_G.map (PowerSeries.map cubAK_inv)) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = -(cubAK_G.map (PowerSeries.map cubAK_inv)) := by rw [h1, one_mul]

/-- The Green coefficients satisfy `g_{βα}(r; k) = -g_{αβ}(-r; k)`. -/
theorem noGoD_g_transpose (r : Fin 3 → ℤ) (k : ℕ) (α β : Fin 18) :
    cubAK_g r k β α = -cubAK_g (-r) k α β := by
  have h := congrFun (congrFun noGoD_green_transpose α) β
  rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply] at h
  simp only [cubAK_g, Matrix.of_apply]
  rw [h, map_neg, PowerSeries.coeff_map, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    noGoD_inv_coeff]

/-- `τ_k = -2 ∑_i g_{a_i b_i}(e_i; k)` (from `𝒢ᵀ(z, X) = -𝒢(z, X⁻¹)`): the Pfaffian part of the
Euler coefficient `E_n` is the integer `τ_{n-1}/2`. Optional. -/
theorem noGoD_tau_even (k : ℕ) :
    noGoD_tau k = -2 * ∑ i : Fin 3, cubAK_g (cubAK_unit i) k (cubAK_out i) (cubAK_in i) := by
  rw [noGoD_tau_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [noGoD_g_transpose (-cubAK_unit i) k (cubAK_out i) (cubAK_in i), neg_neg]
  ring

/-! ### The symbol as a polynomial matrix -/

/-- The entries of the symbol: `𝒜_{αβ} = (A₀)_{αβ} + z · (𝒜₁)_{αβ}`. -/
theorem noGoD_symPoly_apply (α β : Fin 18) :
    noGoD_symPoly α β = MvPolynomial.C (cubAK_A0 (onsager_Angle 3) α β) +
      MvPolynomial.X 0 * MvPolynomial.C (noGoD_lau (cubAK_A1 α β)) := by
  have h := congrFun (congrFun (cubAK_A0_map
    (MvPolynomial.C : onsager_Angle 3 →+* MvPolynomial (Fin 1) (onsager_Angle 3))) α) β
  rw [Matrix.map_apply] at h
  rw [noGoD_symPoly, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, h]

set_option maxSynthPendingDepth 3 in
/-- `det 𝒜(0, X) = 1`. -/
theorem noGoD_P_constantCoeff : MvPolynomial.constantCoeff noGoD_P = 1 := by
  have h : (MvPolynomial.constantCoeff :
      MvPolynomial (Fin 1) (onsager_Angle 3) →+* onsager_Angle 3).mapMatrix noGoD_symPoly =
      cubAK_A0 (onsager_Angle 3) := by
    refine Matrix.ext fun α β ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, noGoD_symPoly_apply]
    simp
  rw [noGoD_P, RingHom.map_det, h, cubAK_det_A0]

/-- The symbol over the integral Laurent polynomial ring `Λ`: `A₀ + z 𝒜₁` as a matrix of
polynomials in `z` with coefficients in `Λ`. -/
noncomputable def noGoD_symInt : Matrix (Fin 18) (Fin 18) (MvPolynomial (Fin 1) cubAK_Lau) :=
  cubAK_A0 (MvPolynomial (Fin 1) cubAK_Lau) +
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) cubAK_Lau) • cubAK_A1.map MvPolynomial.C

/-- The complex symbol is the image of the integral one under the transport of the
coefficients. -/
theorem noGoD_symPoly_eq_map :
    noGoD_symPoly = (MvPolynomial.map noGoD_lau).mapMatrix noGoD_symInt := by
  refine Matrix.ext fun α β ↦ ?_
  have h := congrFun (congrFun (cubAK_A0_map (MvPolynomial.map (σ := Fin 1) noGoD_lau)) α) β
  rw [Matrix.map_apply] at h
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, noGoD_symInt, noGoD_symPoly,
    Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul,
    MvPolynomial.map_X, MvPolynomial.map_C, h]

/-- `det 𝒜` is the image of the determinant of the integral symbol. -/
theorem noGoD_P_eq_map : noGoD_P = MvPolynomial.map noGoD_lau noGoD_symInt.det := by
  rw [noGoD_P, noGoD_symPoly_eq_map, ← RingHom.map_det]

/-- The symbol `det 𝒜` has integer coefficients. -/
theorem noGoD_P_intSym : noGoC_IntSym noGoD_P := by
  intro e b
  refine ⟨(noGoD_symInt.det.coeff e).coeff (b : Fin 3 → ℤ), ?_⟩
  rw [noGoD_P_eq_map, MvPolynomial.coeff_map, noGoD_lau_coeff]

/-! ### The transport of `Λ⟦z⟧` into the series of the Onsager class -/

/-- The transport `Λ⟦z⟧ → ℂ[z_1^{±1}, z_2^{±1}, z_3^{±1}]⟦t_0⟧`: the coefficients are mapped by
`noGoD_lau` and the variable `z` of `PowerSeries` becomes the coupling `t_0` of `Fin 1`. -/
noncomputable def noGoD_phi : PowerSeries cubAK_Lau →+* onsager_Ser 1 3 :=
  (MvPowerSeries.rename (R := onsager_Angle 3) (fun _ : Unit ↦ (0 : Fin 1))).toRingHom.comp
    (MvPowerSeries.map noGoD_lau)

/-- The coefficients of the transport: `[t_0^k] φ(F) = noGoD_lau ([z^k] F)`. -/
theorem noGoD_phi_coeff (F : PowerSeries cubAK_Lau) (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 k) (noGoD_phi F) =
      noGoD_lau (PowerSeries.coeff k F) := by
  let e : Unit ↪ Fin 1 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  have h := MvPowerSeries.coeff_embDomain_rename e (MvPowerSeries.map noGoD_lau F)
    (Finsupp.single () k)
  rw [Finsupp.embDomain_single, MvPowerSeries.coeff_map] at h
  exact h

/-- The transport sends `z` to the coupling `t_0`. -/
theorem noGoD_phi_X : noGoD_phi PowerSeries.X = MvPowerSeries.X 0 := by
  rw [noGoD_phi, RingHom.comp_apply, PowerSeries.X, MvPowerSeries.map_X]
  exact MvPowerSeries.rename_X _ _

/-- The transport sends the constant series `a` to the constant series `noGoD_lau a`. -/
theorem noGoD_phi_C (a : cubAK_Lau) :
    noGoD_phi (PowerSeries.C a) = MvPowerSeries.C (noGoD_lau a) := by
  rw [noGoD_phi, RingHom.comp_apply, PowerSeries.C, MvPowerSeries.map_C]
  exact MvPowerSeries.rename_C _ _

/-! ### The symbol and its inverse as matrices of series -/

/-- The symbol `𝒜(z, X)` as a matrix of series in the coupling: the entrywise coercion of the
polynomial matrix `noGoD_symPoly`. -/
noncomputable def noGoD_symSer : Matrix (Fin 18) (Fin 18) (onsager_Ser 1 3) :=
  (MvPolynomial.coeToMvPowerSeries.ringHom :
    MvPolynomial (Fin 1) (onsager_Angle 3) →+* onsager_Ser 1 3).mapMatrix noGoD_symPoly

/-- The Green matrix `𝒢(z, X)` transported to the series of the Onsager class. -/
noncomputable def noGoD_GSer : Matrix (Fin 18) (Fin 18) (onsager_Ser 1 3) :=
  noGoD_phi.mapMatrix cubAK_G

/-- The intercell part `𝒜₁` as a matrix of constant series. -/
noncomputable def noGoD_A1Ser : Matrix (Fin 18) (Fin 18) (onsager_Ser 1 3) :=
  cubAK_A1.map fun f ↦ MvPowerSeries.C (noGoD_lau f)

/-- The entries of the symbol as series: `(A₀)_{αβ} + t_0 · (𝒜₁)_{αβ}`. -/
theorem noGoD_symSer_apply (α β : Fin 18) :
    noGoD_symSer α β = cubAK_A0 (onsager_Ser 1 3) α β +
      MvPowerSeries.X 0 * MvPowerSeries.C (noGoD_lau (cubAK_A1 α β)) := by
  have h := congrFun (congrFun (cubAK_A0_map
    (MvPowerSeries.C : onsager_Angle 3 →+* onsager_Ser 1 3)) α) β
  rw [Matrix.map_apply] at h
  rw [noGoD_symSer, RingHom.mapMatrix_apply, Matrix.map_apply, noGoD_symPoly_apply,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_add, MvPolynomial.coe_mul,
    MvPolynomial.coe_X, MvPolynomial.coe_C, MvPolynomial.coe_C, h]

/-- The transport maps the symbol of stage AK to the symbol of the Onsager class. -/
theorem noGoD_symSer_eq : noGoD_symSer = noGoD_phi.mapMatrix cubAK_symbol := by
  refine Matrix.ext fun α β ↦ ?_
  have h := congrFun (congrFun (cubAK_A0_map noGoD_phi) α) β
  rw [Matrix.map_apply] at h
  rw [noGoD_symSer_apply, RingHom.mapMatrix_apply, Matrix.map_apply, cubAK_symbol,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_mul,
    noGoD_phi_X, noGoD_phi_C, h]

/-- The transported Green matrix is a two-sided inverse of the symbol. -/
theorem noGoD_symSer_inv : noGoD_symSer * noGoD_GSer = 1 ∧ noGoD_GSer * noGoD_symSer = 1 := by
  rw [noGoD_symSer_eq, noGoD_GSer, ← map_mul, ← map_mul, cubAK_symbol_inv.2.1,
    cubAK_symbol_inv.2.2, map_one]
  exact ⟨rfl, rfl⟩

/-- `det 𝒜` as a series is the determinant of the matrix of series. -/
theorem noGoD_coe_P : (noGoD_P : onsager_Ser 1 3) = noGoD_symSer.det := by
  rw [noGoD_P, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, RingHom.map_det, noGoD_symSer]

/-- The Euler derivative `t_0 ∂/∂t_0` of the symbol is `t_0 𝒜₁`. -/
theorem noGoD_symSer_map_der :
    noGoD_symSer.map (onsager_lg_der (onsager_Angle 3) (0 : Fin 1)) =
      (MvPowerSeries.X 0 : onsager_Ser 1 3) • noGoD_A1Ser := by
  refine Matrix.ext fun α β ↦ ?_
  rw [Matrix.map_apply, Matrix.smul_apply, noGoD_A1Ser, Matrix.map_apply, smul_eq_mul,
    onsager_lg_der_apply, noGoD_symSer, RingHom.mapMatrix_apply, Matrix.map_apply,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, onsager_lg_euler_coe, noGoD_symPoly_apply]
  simp

/-! ### The logarithmic derivative of `det 𝒜` -/

/-- **Jacobi's formula for the symbol**: `θ det 𝒜 = det 𝒜 · t_0 Tr(𝒜₁ 𝒢)` for the Euler
derivation `θ = t_0 ∂/∂t_0`. -/
theorem noGoD_euler_det :
    onsager_euler (0 : Fin 1) noGoD_symSer.det =
      noGoD_symSer.det * (MvPowerSeries.X 0 * Matrix.trace (noGoD_A1Ser * noGoD_GSer)) := by
  have hadj : noGoD_symSer.adjugate = noGoD_symSer.det • noGoD_GSer := by
    calc noGoD_symSer.adjugate
        = noGoD_symSer.adjugate * (noGoD_symSer * noGoD_GSer) := by
          rw [noGoD_symSer_inv.1, mul_one]
      _ = noGoD_symSer.det • noGoD_GSer := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  have hJ := noGoD_jacobi (onsager_lg_der (onsager_Angle 3) (0 : Fin 1)) noGoD_symSer
  rw [onsager_lg_der_apply, noGoD_symSer_map_der, hadj, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.trace_mul_comm] at hJ
  exact hJ

/-- **The logarithmic derivative of the symbol**: `θ log det 𝒜 = t_0 Tr(𝒜₁ 𝒢)`. -/
theorem noGoD_euler_log :
    onsager_euler (0 : Fin 1) (onsager_log noGoD_P) =
      MvPowerSeries.X 0 * Matrix.trace (noGoD_A1Ser * noGoD_GSer) := by
  have h1 := onsager_lg_mul_euler_log (0 : Fin 1) noGoD_P noGoD_P_constantCoeff
  rw [noGoD_coe_P, noGoD_euler_det] at h1
  have hdet : noGoD_GSer.det * noGoD_symSer.det = 1 := by
    rw [← Matrix.det_mul, noGoD_symSer_inv.2, Matrix.det_one]
  calc onsager_euler (0 : Fin 1) (onsager_log noGoD_P)
      = noGoD_GSer.det * (noGoD_symSer.det * onsager_euler (0 : Fin 1) (onsager_log noGoD_P)) := by
        rw [← mul_assoc, hdet, one_mul]
    _ = MvPowerSeries.X 0 * Matrix.trace (noGoD_A1Ser * noGoD_GSer) := by
        rw [h1, ← mul_assoc, hdet, one_mul]

/-- The coefficients of the trace: `[t_0^k] Tr(𝒜₁ 𝒢)` is the transport of `Tr(𝒜₁ [z^k] 𝒢)`. -/
theorem noGoD_coeff_trace (k : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 k) (Matrix.trace (noGoD_A1Ser * noGoD_GSer)) =
      noGoD_lau (Matrix.trace (cubAK_A1 * cubAK_G.map (PowerSeries.coeff k))) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul, noGoD_A1Ser,
    noGoD_GSer, RingHom.mapMatrix_apply, Matrix.map_apply, MvPowerSeries.coeff_C_mul,
    noGoD_phi_coeff]

/-- **The coefficients of `TM log det 𝒜`**: `(k + 1) [t_0^{k+1}] TM log det 𝒜 = τ_k`. -/
theorem noGoD_coeff_torusMean_log (k : ℕ) :
    ((k : ℂ) + 1) * MvPowerSeries.coeff (Finsupp.single 0 (k + 1))
      (onsager_torusMean (onsager_log noGoD_P)) = (noGoD_tau k : ℂ) := by
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 (k + 1)))
    (onsager_lg_euler_torusMean (0 : Fin 1) (onsager_log noGoD_P))
  have hs : (Finsupp.single (0 : Fin 1) (k + 1)) = Finsupp.single 0 1 + Finsupp.single 0 k := by
    rw [← Finsupp.single_add, add_comm]
  have h2 : MvPowerSeries.coeff (Finsupp.single 0 (k + 1))
      (onsager_torusMean (onsager_euler (0 : Fin 1) (onsager_log noGoD_P))) =
        (noGoD_tau k : ℂ) := by
    rw [onsager_lg_coeff_torusMean, noGoD_euler_log, MvPowerSeries.X_def, hs,
      MvPowerSeries.coeff_add_monomial_mul, one_mul, noGoD_coeff_trace, noGoD_lau_coeff_zero,
      noGoD_tau]
  rw [onsager_lg_coeff_euler, h2, Finsupp.single_eq_same] at h
  rw [← h]
  push_cast
  ring

/-- The constant coefficient of `TM log det 𝒜` is `0`. -/
theorem noGoD_coeff_zero_torusMean_log :
    MvPowerSeries.coeff 0 (onsager_torusMean (onsager_log noGoD_P)) = 0 := by
  have hg : MvPowerSeries.constantCoeff ((noGoD_P : onsager_Ser 1 3) - 1) = 0 := by
    rw [map_sub, map_one, onsager_lg_constantCoeff_coe, noGoD_P_constantCoeff, sub_self]
  rw [onsager_lg_coeff_torusMean, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, onsager_log,
    PowerSeries.constantCoeff_subst_eq_zero hg _ PowerSeries.constantCoeff_log]
  rfl

/-- **The Pfaffian part is an Onsager-type term**: `TM log det 𝒜 = 2 F_pf`. -/
theorem noGoD_torusMean_log :
    onsager_torusMean (onsager_log noGoD_P) = noGoC_toFin (2 • noGoD_Fpf) := by
  ext e
  have he : e = Finsupp.single 0 (e 0) := by
    refine Finsupp.ext fun i ↦ ?_
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  have hR : MvPowerSeries.coeff e (noGoC_toFin (2 • noGoD_Fpf)) =
      ((PowerSeries.coeff (e 0) (2 • noGoD_Fpf) : ℚ) : ℂ) := rfl
  rw [hR, map_nsmul, noGoD_Fpf, PowerSeries.coeff_mk, he]
  rcases Nat.eq_zero_or_pos (e 0) with h0 | hpos
  · rw [Finsupp.single_eq_same, h0, Finsupp.single_zero, noGoD_coeff_zero_torusMean_log]
    simp
  · obtain ⟨k, hk⟩ : ∃ k, e 0 = k + 1 := ⟨e 0 - 1, by omega⟩
    rw [Finsupp.single_eq_same, hk]
    have h := noGoD_coeff_torusMean_log k
    have hk0 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [← mul_right_inj' hk0, h, nsmul_eq_mul]
    push_cast
    field_simp

end Ising3D
