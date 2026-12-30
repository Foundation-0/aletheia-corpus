import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements
import AbelianVarieties.IsogenyEstimate.Elimination.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

abbrev IntPolynomialTenVariables : Type := MvPolynomial (Fin 10) ℤ

def ev {F : Type*} [CommRing F] (x : Fin 10 → F) : IntPolynomialTenVariables →+* F := (aeval x).toRingHom

def tPoly : IntPolynomialTenVariables := qVar 0 - yVar 0

def atY (b : Y) : IntPolynomialTenVariables := bind₁ yVar b

def vPoly (μ c : ℕ) : IntPolynomialTenVariables :=
  C (μ.factorial : ℤ) * tPoly ^ (μ + 1) +
    ∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * gPoly μ (IsogenyEstimate.M.indexPQR i)

def taylorTailPolynomial (μ T c : ℕ) : Polynomial IntPolynomialTenVariables :=
  Polynomial.C (C ((μ.factorial * T.factorial : ℕ) : ℤ)) +
    ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T,
      Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        atY ((D ℤ)^[j] (X (IsogenyEstimate.M.indexPQR i)))) * Polynomial.X ^ (j - μ - 1)

def homEval {F : Type*} [CommRing F] (Pp : Polynomial IntPolynomialTenVariables) (x : Fin 10 → F) (u v : F) : F :=
  ∑ n ∈ Finset.range (Pp.natDegree + 1), ev x (Pp.coeff n) * u ^ n * v ^ (Pp.natDegree - n)

def CoprimeS (z : ℕ) (f g : IntPolynomialTenVariables) : Prop :=
  ∃ A B : IntPolynomialTenVariables, A.vars ⊆ sVars z ∧ B.vars ⊆ sVars z ∧ A * f + B * g ≠ 0 ∧
    (A * f + B * g).vars ⊆ sVars (z - 1)

def CombinedRelationPoly (lam : Fin 10 → IntPolynomialTenVariables) (μ T' c : ℕ) (N Pp : Polynomial IntPolynomialTenVariables) (α β' : IntPolynomialTenVariables) :
    Polynomial IntPolynomialTenVariables :=
  Polynomial.C (C (((T' + μ).factorial ^ Pp.natDegree : ℕ) : ℤ) * α) * N +
    Polynomial.C β' * ∑ i ∈ Finset.range (Pp.natDegree + 1),
      Polynomial.C (Pp.coeff (Pp.natDegree - i) *
          C (((T' + μ).factorial ^ (Pp.natDegree - i) : ℕ) : ℤ)) *
        (Polynomial.X * (taylorTailPolynomial μ (T' + μ) c).map (bind₁ lam)) ^ i

def shXi {F : Type*} [CommRing F] (j : Fin 10) (c : Fin 10 → ℕ) (ξ : Fin 10 → F) : Fin 10 → F :=
  fun i => aeval ξ (shearInv j c i)

def shPol (j : Fin 10) (c : Fin 10 → ℕ) (P : Fin 10 → IntPolynomialTenVariables) : Fin 10 → IntPolynomialTenVariables :=
  fun i => bind₁ (shear j c) (P i)

def shMu (j : Fin 10) (c : Fin 10 → ℕ) (mu : Fin 10 → IntPolynomialTenVariables) : Fin 10 → IntPolynomialTenVariables :=
  fun i => bind₁ mu (shearInv j c i)

def ShearedStateBound : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → IntPolynomialTenVariables), 1024 ≤ δ → IsState x z δ ξ lam mu m →
    (∀ i, mvNorm (lam i) ≤ 2 ^ δ ∧ mvNorm (mu i) ≤ 2 ^ δ) →
    (∀ j : Fin 10, z ≤ j.val → mvNorm (m j) ≤ 2 ^ δ) →
    ∀ (j1 j2 : Fin 10) (c1 c2 : Fin 10 → ℕ), j1.val < z → j2.val < z →
      (∀ i, c1 i ≤ δ ^ 14 + 1) → (∀ i, c2 i ≤ δ ^ 62 + 1) →
      IsState x z δ (shXi j1 c1 ξ) (shPol j1 c1 lam) (shMu j1 c1 mu) (shPol j1 c1 m) ∧
      IsState x z δ (shXi j2 c2 (shXi j1 c1 ξ)) (shPol j2 c2 (shPol j1 c1 lam))
        (shMu j2 c2 (shMu j1 c1 mu)) (shPol j2 c2 (shPol j1 c1 m))

def X0a : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → IntPolynomialTenVariables),
    1024 ≤ δ → IsState (xOf y q) z δ ξ lam mu m →
    ∀ (Kf : Type) [Field Kf] [CharZero Kf] (η : Fin 10 → Kf), GenPt z δ ξ m η →
      ∃ N : Polynomial IntPolynomialTenVariables, N.coeff 0 ≠ 0 ∧ N.natDegree ≤ kRel δ ∧
        (∀ i, (N.coeff i).vars ⊆ sVars z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
          mvNorm (N.coeff i) ≤ 2 ^ (δ ^ 312)) ∧
        (N.map (ev η)).eval (tAt lam η) = 0

def X0b : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ξ : Fin 10 → F) (t : F) (N : Polynomial IntPolynomialTenVariables) (n0 : ℤ), n0 ≠ 0 → N.coeff 0 = C n0 →
    (∀ w ∈ S, (∀ i, w.valuation F (ξ i) ≤ 1) ∧ Core.finitePlaceAbs w t < 1 ∧
      Core.finitePlaceAbs w ((N.map (ev ξ)).eval t) ≤ Core.finitePlaceAbs w t) →
    ∑ w ∈ S, Real.log (Core.finitePlaceAbs w t)⁻¹ / (Module.finrank ℚ F : ℝ) ≤ Real.log |(n0 : ℝ)|

def X0c : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (m : Fin 10 → IntPolynomialTenVariables)
    (Kf : Type) [Field Kf] [CharZero Kf] (η : Fin 10 → Kf), GenPt z δ ξ m η →
    ∀ (w : Fin 10), w.val + 1 = z → ∀ (l : Kf) (d : Fin 10 → Derivation ℚ Kf Kf),
    (∀ i : Fin 10, i.val < z → IsDual z η (d i) i) → (∃ i : Fin 10, i.val < z ∧ d i l ≠ 0) →
    ∀ N0 : IntPolynomialTenVariables, N0.vars ⊆ sVars z → 0 < N0.totalDegree →
      ∃ c : Fin 10 → ℕ, (∀ i, c i ≤ N0.totalDegree + 1) ∧ (∀ i, w ≤ i → c i = 0) ∧
        Lead w (bind₁ (shear w c) N0) ∧
        ∀ d' : Derivation ℚ Kf Kf, IsDual z (fun i => aeval η (shearInv w c i)) d' w → d' l ≠ 0

def X1a : Prop :=
  ∀ (kap K : Type) [Field kap] [CharZero kap] [Field K] [Algebra kap K] (σ : K),
    Transcendental kap σ → FiniteDimensional (IntermediateField.adjoin kap {σ}) K →
    ∀ (N : Polynomial kap) (ρ dN : ℕ), N ≠ 0 → N.natDegree ≤ dN →
      Module.finrank (IntermediateField.adjoin kap {σ}) K ≤ ρ →
      ∀ (ι : Type) [Fintype ι] (nu : ι → AddValuation K (WithTop ℤ)) (pi : ι → K),
        Function.Injective nu → (∀ j, IsPrimeVal (κ := kap) σ (nu j) (pi j)) →
        (∀ j, 0 < nu j (Polynomial.aeval σ N)) → Fintype.card ι ≤ dN * ρ

def X1b : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι]
    (nu : ι → AddValuation K (WithTop ℤ)), (∀ j (r : ℕ), r ≠ 0 → nu j (r : K) = 0) →
    ∀ (x : Fin 10 → K) (μ : ℕ), aeval x tPoly ≠ 0 →
      (∀ j, 0 < nu j (aeval x tPoly) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu j (aeval x (gPoly μ i)) ≤ ((μ : ℤ) : WithTop ℤ)) →
      ∃ c : ℕ, c ≤ 3 * Fintype.card ι ∧ aeval x (vPoly μ c) ≠ 0 ∧ ∀ j,
        nu j (aeval x (vPoly μ c)) = min (nu j (aeval x tPoly ^ (μ + 1)))
            (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu j (aeval x (gPoly μ i))) ∧
          nu j (aeval x (vPoly μ c)) ≤ nu j (aeval x tPoly ^ μ)

def X1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (z δ : ℕ) (ξ : Fin 10 → F) (lam m : Fin 10 → IntPolynomialTenVariables),
    1024 ≤ δ → ∀ (Kf : Type) [Field Kf] [CharZero Kf] (η : Fin 10 → Kf), GenPt z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ N0 : IntPolynomialTenVariables, Lead w N0 → N0.totalDegree ≤ δ ^ 14 →
    tAt lam η ≠ 0 →
    (∀ (nu : AddValuation Kf (WithTop ℤ)) (π : Kf), IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π →
      0 < nu (tAt lam η) → ∃ i ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (gPoly (muE δ) i)) / ((muE δ).factorial : Kf)) ≤
          (((muE δ : ℕ) : ℤ) : WithTop ℤ)) →
    ∃ c : ℕ, c ≤ 3 * δ ^ 24 ∧ aeval η (bind₁ lam (vPoly (muE δ) c)) ≠ 0 ∧
      ∀ (nu : AddValuation Kf (WithTop ℤ)) (π : Kf), IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π →
        0 < nu (aeval η N0) →
          nu (aeval η (bind₁ lam (vPoly (muE δ) c))) = min (nu (tAt lam η ^ (muE δ + 1)))
              (({2, 3, 4} : Finset (Fin 5)).inf fun i => nu (aeval η (bind₁ lam (gPoly (muE δ) i)))) ∧
            nu (aeval η (bind₁ lam (vPoly (muE δ) c))) ≤ nu (tAt lam η ^ muE δ)

def X2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → IntPolynomialTenVariables), 1024 ≤ δ → IsState (xOf y q) z δ ξ lam mu m →
    ∀ (Kf : Type) [Field Kf] [CharZero Kf] (η : Fin 10 → Kf), GenPt z δ ξ m η →
    ∀ w : Fin 10, w.val + 1 = z → ∀ N0 : IntPolynomialTenVariables, Lead w N0 → N0.totalDegree ≤ δ ^ 14 →
    ∀ c : ℕ, c ≤ 3 * δ ^ 24 → tAt lam η ≠ 0 → aeval η (bind₁ lam (vPoly (muE δ) c)) ≠ 0 →
    (∀ (nu : AddValuation Kf (WithTop ℤ)) (π : Kf), IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π →
      0 < nu (aeval η N0) →
        nu (aeval η (bind₁ lam (vPoly (muE δ) c))) ≤ nu (tAt lam η ^ muE δ)) →
    ∃ Pp : Polynomial IntPolynomialTenVariables,
      (∀ n, (Pp.coeff n).vars ⊆ sVars z) ∧ (∀ n ≤ Pp.natDegree, (Pp.coeff n).totalDegree + n ≤ δ ^ 43) ∧
      ∑ n ∈ Finset.range (Pp.natDegree + 1), mvNorm (Pp.coeff n) ≤ 2 ^ (δ ^ 892) ∧
      homEval Pp η (tAt lam η ^ muE δ) (aeval η (bind₁ lam (vPoly (muE δ) c))) = 0 ∧
      CoprimeS z N0 Pp.leadingCoeff

def X3 : Prop :=
  ∀ (z δ : ℕ) (w : Fin 10), w.val + 1 = z → 1024 ≤ δ →
    ∀ N0 b0 : IntPolynomialTenVariables, Lead w N0 → N0.totalDegree ≤ δ ^ 14 →
    mvNorm N0 ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14) →
    b0.vars ⊆ sVars z → b0.totalDegree ≤ δ ^ 43 → mvNorm b0 ≤ 2 ^ (δ ^ 892) → CoprimeS z N0 b0 →
      ∃ α β' : IntPolynomialTenVariables, α.vars ⊆ sVars z ∧ β'.vars ⊆ sVars z ∧ α * N0 + β' * b0 ≠ 0 ∧
        (α * N0 + β' * b0).vars ⊆ sVars (z - 1) ∧
        α.totalDegree ≤ δ ^ 62 ∧ β'.totalDegree ≤ δ ^ 62 ∧
        (α * N0 + β' * b0).totalDegree ≤ δ ^ 62 ∧
        mvNorm α ≤ 2 ^ (δ ^ 1530) ∧ mvNorm β' ≤ 2 ^ (δ ^ 1530) ∧
        mvNorm (α * N0 + β' * b0) ≤ 2 ^ (δ ^ 1530)

def X4a : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (μ T' c : ℕ), 1 ≤ T' → q 0 - y 0 ≠ 0 → Core.Taylor w y q (T' + μ) →
      Core.finitePlaceAbs w (((T' + μ).factorial : F) * aeval (xOf y q) (vPoly μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (taylorTailPolynomial μ (T' + μ) c).eval₂ (ev (xOf y q)) (q 0 - y 0)) ≤
        Core.finitePlaceAbs w (q 0 - y 0) ^ T'

def X4b : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (y q : Fin 5 → F)
    (ξ : Fin 10 → F) (lam : Fin 10 → IntPolynomialTenVariables), (∀ i, aeval ξ (lam i) = xOf y q i) →
    (∀ i, w.valuation F (ξ i) ≤ 1) →
    ∀ (μ T' c : ℕ) (N Pp : Polynomial IntPolynomialTenVariables) (α β' : IntPolynomialTenVariables), q 0 - y 0 ≠ 0 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      homEval Pp ξ ((q 0 - y 0) ^ μ) (aeval (xOf y q) (vPoly μ c)) = 0 →
      Core.finitePlaceAbs w (((T' + μ).factorial : F) * aeval (xOf y q) (vPoly μ c) / (q 0 - y 0) ^ μ -
          (q 0 - y 0) * (taylorTailPolynomial μ (T' + μ) c).eval₂ (ev (xOf y q)) (q 0 - y 0)) ≤
        Core.finitePlaceAbs w (q 0 - y 0) ^ T' →
      Core.finitePlaceAbs w (((CombinedRelationPoly lam μ T' c N Pp α β').map (ev ξ)).eval (q 0 - y 0)) ≤
        Core.finitePlaceAbs w (q 0 - y 0) ^ T'

def X4c : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (z δ K : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → IntPolynomialTenVariables), 1024 ≤ K → K ≤ δ → IsState (xOf y q) z δ ξ lam mu m →
    ∀ w : Fin 10, w.val + 1 = z → ∀ c1 : Fin 10 → ℕ, (∀ i, c1 i ≤ δ ^ 14 + 1) →
    ∀ (c : ℕ) (N Pp : Polynomial IntPolynomialTenVariables) (α β' : IntPolynomialTenVariables), c ≤ 3 * δ ^ 24 →
      Lead w (N.coeff 0) → N.natDegree ≤ kRel δ →
      (∀ i, (N.coeff i).vars ⊆ sVars z ∧ (N.coeff i).totalDegree ≤ δ ^ 14 ∧
        mvNorm (N.coeff i) ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) →
      (∀ n, (Pp.coeff n).vars ⊆ sVars z) → (∀ n ≤ Pp.natDegree, (Pp.coeff n).totalDegree + n ≤ δ ^ 43) →
      ∑ n ∈ Finset.range (Pp.natDegree + 1), mvNorm (Pp.coeff n) ≤ 2 ^ (δ ^ 892) →
      α.vars ⊆ sVars z → β'.vars ⊆ sVars z → α.totalDegree ≤ δ ^ 62 → β'.totalDegree ≤ δ ^ 62 →
      mvNorm α ≤ 2 ^ (δ ^ 1530) → mvNorm β' ≤ 2 ^ (δ ^ 1530) →
      (α * N.coeff 0 + β' * Pp.leadingCoeff).vars ⊆ sVars (z - 1) →
      0 < (α * N.coeff 0 + β' * Pp.leadingCoeff).totalDegree →
      (α * N.coeff 0 + β' * Pp.leadingCoeff).totalDegree ≤ δ ^ 62 →
      (N.map (ev ξ)).eval (q 0 - y 0) = 0 →
      ∃ T' D0 : ℕ, 1 ≤ D0 ∧ T' = K * D0 ∧ T' ≤ δ ^ 673 ∧
        ∃ Fx : IntPolynomialTenVariables, Fx ≠ 0 ∧ Fx.vars ⊆ sVars z ∧ Fx.totalDegree ≤ D0 ∧
          HasDegreeAndNormLe (bind₁ (shearInv w c1) Fx) (Theta δ) ∧
          ∀ p : HeightOneSpectrum (𝓞 F), (∀ i, p.valuation F (ξ i) ≤ 1) →
            Core.finitePlaceAbs p (((CombinedRelationPoly lam (muE δ) T' c N Pp α β').map (ev ξ)).eval (q 0 - y 0)) ≤
              Core.finitePlaceAbs p (q 0 - y 0) ^ T' →
            Core.finitePlaceAbs p (aeval ξ Fx) ≤ Core.finitePlaceAbs p (q 0 - y 0) ^ T'

def X5a : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F) (ξ : Fin 10 → F) (δ : ℕ)
    (lam mu : Fin 10 → IntPolynomialTenVariables), LinPair δ lam mu → (∀ i, aeval ξ (lam i) = xOf y q i) →
    ∀ (K D0 T' : ℕ) (Fx : IntPolynomialTenVariables) (S : Finset (HeightOneSpectrum (𝓞 F))),
      1 ≤ K → K ≤ δ → 1 ≤ D0 → T' = K * D0 → Fx.totalDegree ≤ D0 → HasDegreeAndNormLe Fx (Theta δ) →
      aeval ξ Fx ≠ 0 → (∀ w ∈ S, Core.finitePlaceAbs w (aeval ξ Fx) ≤ Core.finitePlaceAbs w (q 0 - y 0) ^ T') →
      ∑ w ∈ S, Real.log (Core.finitePlaceAbs w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
        Height.logHeight (Core.v11 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
          2 * (Theta δ : ℝ)

def X5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Good y → Good q → q 0 - y 0 ≠ 0 →
    ∀ K : ℕ, 1024 ≤ K → ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → IntPolynomialTenVariables),
      K ≤ δ → δ ≤ K ^ (50000 ^ 10) → IsState (xOf y q) z δ ξ lam mu m → Generic z δ ξ →
      (∀ i, mvNorm (lam i) ≤ 2 ^ δ ∧ mvNorm (mu i) ≤ 2 ^ δ) →
      (∀ j : Fin 10, z ≤ j.val → mvNorm (m j) ≤ 2 ^ δ) →
        hgt (y 0) ≤ (Core.PowerBoundConstant K : ℝ) ∨ Core.Leaf y (Core.PowerBoundConstant K) ∨
          ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, ∀ T ≤ Core.PowerBoundConstant K, Core.Taylor w y q T) →
            ∑ w ∈ S, Real.log (Core.finitePlaceAbs w (q 0 - y 0))⁻¹ / (Module.finrank ℚ F : ℝ) ≤
              Height.logHeight (Core.v11 y q) / (Module.finrank ℚ F : ℝ) / (K : ℝ) +
                (Core.PowerBoundConstant K : ℝ)

theorem core_of_E2_X5 (h2 : E2) (h5 : X5) : Core.Core := by
  intro F _ _ y q hy hq ht K hK
  obtain ⟨z, δ, hKδ, hδK, ξ, lam, mu, m, hS, hG, hm, hlm⟩ := h2 F (xOf y q) K hK
  exact h5 F y q hy hq ht K hK z δ ξ lam mu m hKδ hδK hS hG hlm hm

end

end IsogenyEstimate.X
