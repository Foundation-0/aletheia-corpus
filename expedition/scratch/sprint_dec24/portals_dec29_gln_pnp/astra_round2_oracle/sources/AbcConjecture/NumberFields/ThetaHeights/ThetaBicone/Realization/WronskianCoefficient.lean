module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.BracketIntegral
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.CompositumForms
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.FormsAndRealisations
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.RealisationAlmostEverywhere
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaPolynomialZeroSet
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.AnalyticZeroSetNull
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaAnalytic
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaFunctionNonzero

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory Filter Topology ThetaRealize

private def valueDerivMatrix {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun s t => Fin.cases (h s z) (fun j => fderiv ℂ (h s) z (Pi.single j 1)) t

private theorem det_valueDerivMatrix_div {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (q : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) (hh : ∀ s, DifferentiableAt ℂ (h s) z)
    (hq : DifferentiableAt ℂ q z) (hq0 : q z ≠ 0) :
    (valueDerivMatrix (fun s w => h s w / q w) z).det =
      (valueDerivMatrix h z).det / q z ^ (g + 1) := by
  classical
  set U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun a t =>
    if a = t then 1 else if a = 0 then
      Fin.cases (0 : ℂ) (fun j => -fderiv ℂ q z (Pi.single j 1) / q z) t else 0 with hU
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU]
    · intro a t hta
      have hne : a ≠ t := fun h => lt_irrefl _ (h ▸ hta)
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact Fin.not_lt_zero _ hta
      simp [hU, hne, ha0]
  have hderiv : ∀ s (v : Fin g → ℂ), fderiv ℂ (fun w => h s w / q w) z v =
      fderiv ℂ (h s) z v / q z - h s z * fderiv ℂ q z v / q z ^ 2 := by
    intro s v
    have hinv := (hasFDerivAt_inv hq0).comp z hq.hasFDerivAt
    have hm := (hh s).hasFDerivAt.mul hinv
    have hfun : (fun w => h s w / q w) = fun w => h s w * ((fun x => x⁻¹) ∘ q) w := by
      funext w; simp [div_eq_mul_inv]
    rw [hfun, show (fun w => h s w * ((fun x => x⁻¹) ∘ q) w) = h s * ((fun x => x⁻¹) ∘ q) from rfl,
      hm.fderiv]
    simp [ContinuousLinearMap.comp_apply]
    field_simp
    ring
  have hmat : valueDerivMatrix (fun s w => h s w / q w) z =
      (q z)⁻¹ • (valueDerivMatrix h z * U) := by
    ext s t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [valueDerivMatrix, Matrix.mul_apply, hU, div_eq_mul_inv, mul_comm]
    · simp only [valueDerivMatrix, Matrix.of_apply, Fin.cases_succ, Matrix.smul_apply,
        Matrix.mul_apply, hderiv, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      simp [hU, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, Fin.succ_inj]
      field_simp
      ring
  rw [hmat, Matrix.det_smul, Matrix.det_mul, hUdet, Fintype.card_fin, mul_one, inv_pow,
    eq_div_iff (pow_ne_zero _ hq0), mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0),
    one_mul]

private theorem zJacobian_eq_det {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (e : Fin (g + 1) → Characteristic g M) :
    zJacobian M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) =
      (valueDerivMatrix (fun s w => thetaFunction M τ w (e s)) z).det := by
  rw [← Matrix.det_reindex_self (_root_.finSuccEquiv g) (valueDerivMatrix _ z), zJacobian]
  congr 1
  ext s t
  cases s <;> cases t <;> simp [valueDerivMatrix, Matrix.reindex_apply]

private theorem det_valueDerivMatrix_expand {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (z : Fin g → ℂ) :
    (valueDerivMatrix h z).det = ∑ k : Fin (g + 1), (-1) ^ (k : ℕ) * h k z *
      (Matrix.of fun j l : Fin g => fderiv ℂ (h (k.succAbove j)) z (Pi.single l 1)).det := by
  rw [valueDerivMatrix, Matrix.det_succ_column_zero]
  rfl

private theorem formIn_ne_zero {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] (m : TopFormModel L K g) : m.formIn L K ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    m.isTranscendenceBasis.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) :=
    charZero_of_injective_algebraMap (algebraMap L _).injective
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, hsp⟩ := kaehlerBasisOf_holds kaehlerBasisTranscendental_holds
    kaehlerBasisSeparable_holds L K g (fun j => (m.coord j : K)) ⟨m.isTranscendenceBasis, hsep⟩
  have hb := PlaceBound.ιMulti_basis_ne_zero (Module.Basis.mk hli hsp.ge)
  rw [Module.Basis.coe_mk] at hb
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  simp only [TopFormModel.formIn, Algebra.algebraMap_self, RingHom.id_apply]
  exact smul_ne_zero hc hb

theorem realizeWronskianCoefficient_holds : RealizeWronskianCoefficient := by
  intro g M hM τ hτ L _ _ i y κ hθ hκ F _ _ ρ hρ m₀ hdens b e V hyb hW
  have hDen := thetaDenominatorsAeOf_holds thetaAnalytic_holds analyticZeroSetNull_holds
  have hS : Setting i τ ρ := ⟨hρ, fun c =>
    differentiableOn_univ.1 (thetaAnalytic_holds g M τ hτ c).differentiableOn,
    fun Q hQ => hDen g M τ hτ L i Q hQ⟩
  have hdiff : ∀ c, Differentiable ℂ fun z => thetaFunction M τ z c := hS.differentiable
  set c₀ := zeroCharacteristic (g := g) hM with hc₀
  set r : Fin (g + 1) → thetaFunctionField hM ρ := fun j => thetaRatio hM ρ (e j) with hr
  set sgn : Fin (g + 1) → thetaFunctionField hM ρ :=
    fun k => algebraMap L (thetaFunctionField hM ρ) ((-1 : L) ^ (k : ℕ)) with hsgn
  have hWedge := fun k : Fin (g + 1) => realizeWedgeOf_holds thetaAnalytic_holds hDen g M hM τ hτ
    L i F ρ hρ m₀ (fun j => r (k.succAbove j))
  choose J hJ hJae using hWedge
  have hω : (∑ k, sgn k * r k * J k) = V * algebraMap L (thetaFunctionField hM ρ) (y b ^ 2) := by
    apply smul_left_injective (thetaFunctionField hM ρ) (formIn_ne_zero m₀)
    show (∑ k, sgn k * r k * J k) • m₀.formIn L _ =
      (V * algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)) • m₀.formIn L _
    rw [mul_smul, ← hW, kaehlerWronskian, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hJ k, smul_smul]
    simp [hsgn, hr]
  have hθ0 : ρ (X c₀) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := thetaFunctionNonzero_holds g M τ hτ c₀
    have h1 := polyValue_eq_zero hρ h0 z
    simp [polyValue, twistedThetaValue] at h1
    exact hz h1
  have hratio : ∀ c, ∀ᶠ z in openFull g, ∀ᶠ w in 𝓝 z,
      thetaFunction M τ w c₀ ≠ 0 ∧
        realizeK i τ (thetaRatio hM ρ c) w = thetaFunction M τ w c / thetaFunction M τ w c₀ := by
    intro c
    have h1 := realizeFun_eq_div hS hθ0 (P := X c) (k := ((thetaRatio hM ρ c : _) : F)) rfl
    filter_upwards [openFull_nhds h1] with z hz
    filter_upwards [hz] with w hw
    simpa [polyValue, twistedThetaValue] using hw
  have hsgnR : ∀ k, ∀ᶠ z in openFull g, realizeK i τ (sgn k) z = (-1) ^ (k : ℕ) := by
    intro k
    filter_upwards [realizeK_algebraMap (hM := hM) hS ((-1 : L) ^ (k : ℕ))] with z hz
    rw [hsgn]
    simpa using hz
  have hopen : ∀ᶠ z in openFull g,
      (∀ k, ∀ᶠ w in 𝓝 z, thetaFunction M τ w c₀ ≠ 0 ∧
        realizeK i τ (r k) w = thetaFunction M τ w (e k) / thetaFunction M τ w c₀) ∧
      (∀ k, realizeK i τ (sgn k) z = (-1) ^ (k : ℕ)) ∧
      (∀ k, realizeK i τ (sgn k * r k * J k) z =
        realizeK i τ (sgn k * r k) z * realizeK i τ (J k) z) ∧
      (∀ k, realizeK i τ (sgn k * r k) z = realizeK i τ (sgn k) z * realizeK i τ (r k) z) ∧
      realizeK i τ (∑ k, sgn k * r k * J k) z = ∑ k, realizeK i τ (sgn k * r k * J k) z ∧
      realizeK i τ (V * algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)) z =
        realizeK i τ V z * realizeK i τ (algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)) z ∧
      realizeK i τ (algebraMap L (thetaFunctionField hM ρ) (y b ^ 2)) z = i (y b ^ 2) := by
    refine (eventually_all.2 fun k => hratio (e k)).and ((eventually_all.2 hsgnR).and
      ((eventually_all.2 fun k => realizeK_mul hS (sgn k * r k) (J k)).and
      ((eventually_all.2 fun k => realizeK_mul hS (sgn k) (r k)).and
      ((realizeK_sum hS Finset.univ fun k => sgn k * r k * J k).and
      ((realizeK_mul hS V _).and (realizeK_algebraMap hS _))))))
  filter_upwards [ae_of_openFull hopen, hdens, ae_all_iff.2 hJae] with z hz hdz hJz
  obtain ⟨hrz, hsz, hm1, hm2, hsum, hVm, hya⟩ := hz
  have hrz0 := fun k => (hrz k).self_of_nhds
  have hq0 : thetaFunction M τ z c₀ ≠ 0 := (hrz0 0).1
  have hder : ∀ k (v : Fin g → ℂ), fderiv ℂ (realizeK i τ (r k)) z v =
      fderiv ℂ (fun w => thetaFunction M τ w (e k) / thetaFunction M τ w c₀) z v := by
    intro k v
    rw [Filter.EventuallyEq.fderiv_eq ((hrz k).mono fun w hw => hw.2)]
  have hkey : realizeK i τ V z * i (y b) ^ 2 * (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) =
      zJacobian M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) /
        thetaFunction M τ z c₀ ^ (g + 1) := by
    rw [zJacobian_eq_det, ← det_valueDerivMatrix_div _ _ z (fun s => hdiff _ z) (hdiff _ z) hq0,
      det_valueDerivMatrix_expand, ← hdz, ← map_pow, ← hya, ← hVm, ← hω, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1, hm2, hsz, (hrz0 k).2, mul_assoc, hJz k]
    congr 1
    congr 1
    ext j l
    simp only [Matrix.of_apply]
    exact hder _ _
  have hb : thetaConstant M τ b = κ * i (y b) := by
    simpa using congrFun hθ b
  have hi : i (y b) ≠ 0 := (map_ne_zero i).2 hyb
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  show realizeK i τ V z = _
  rw [normalizedBracket, hb, div_div, eq_div_iff (by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2pi) (pow_ne_zero _ (mul_ne_zero hκ hi)))
      (pow_ne_zero _ hq0))]
  rw [eq_div_iff (pow_ne_zero _ hq0)] at hkey
  linear_combination hkey

end AbcNumberFields.ThetaHeights
