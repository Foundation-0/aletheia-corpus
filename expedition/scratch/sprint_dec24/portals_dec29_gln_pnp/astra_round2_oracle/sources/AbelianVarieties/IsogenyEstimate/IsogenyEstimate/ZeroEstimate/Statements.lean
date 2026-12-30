import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.Z

open IsogenyEstimate.TranscendenceArgument

noncomputable section

def WeierstrassPairInjective : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def WeierstrassPAddition : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice → a + b ∉ L.lattice →
    PeriodPair.weierstrassP L a ≠ PeriodPair.weierstrassP L b →
      PeriodPair.weierstrassP L (a + b) =
        ((PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) /
            (PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b)) ^ 2 / 4 -
          PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b

def WeierstrassPairSurjective : Prop :=
  ∀ (L : PeriodPair) (x y : ℂ), y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x ∧ PeriodPair.derivWeierstrassP L z = y

section Objects

variable {l : ℂ} (Λ : Lat l)

def productCurveIdeal : Ideal Pol :=
  Ideal.span (Set.range fun i : Fin 4 => yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i))

def DerivativeIdeal₃ (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) : Ideal Pol :=
  productCurveIdeal Λ ⊔ Ideal.span {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n ∧ b = Λ.dK κ (abscissaPolynomialInclusion F)}

def IsOffLattices (z : Fin 4 → ℂ) : Prop := ∀ i, z i ∉ (Λ.blk i).lattice

def FiniteZeroSet (p : Ideal Pol) : Set (Fin 4 → ℂ) :=
  {z | IsOffLattices Λ z ∧ ∀ b ∈ p, MvPolynomial.aeval (Λ.psi z) b = 0}

theorem directionalDerivation_add₃ (v w : Fin 4 → ℂ) : Λ.dv (v + w) = Λ.dv v + Λ.dv w := by
  simp [Lat.dv, add_smul, Finset.sum_add_distrib]

theorem directionalDerivation_smul₂ (c : ℂ) (v : Fin 4 → ℂ) : Λ.dv (c • v) = c • Λ.dv v := by
  simp [Lat.dv, Finset.smul_sum, smul_smul]

theorem directionalDerivation_zero₃ : Λ.dv 0 = 0 := by
  simp [Lat.dv]

def Stab (p : Ideal Pol) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ b ∈ p, Λ.dv v b ∈ p}
  add_mem' := by
    intro v w hv hw b hb
    show Λ.dv (v + w) b ∈ p
    rw [directionalDerivation_add₃, Derivation.add_apply]
    exact p.add_mem (hv b hb) (hw b hb)
  zero_mem' := by
    intro b _
    rw [directionalDerivation_zero₃]
    simp
  smul_mem' := by
    intro c v hv b hb
    show Λ.dv (c • v) b ∈ p
    rw [directionalDerivation_smul₂, Derivation.smul_apply]
    exact Submodule.smul_of_tower_mem p c (hv b hb)

end Objects

def cS (J : Finset (Fin 4)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v hv i hi
    simp [hv i hi]

def proj {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (cS J).subtype ∘ₗ Submodule.projectionOnto (cS J) V h

section Objects2

variable {l : ℂ} (Λ : Lat l)

def sig {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V) : ℕ :=
  Module.finrank ℂ (Λ.GraphSubspace.map (proj h))

def CoordinateSublattice (J : Finset (Fin 4)) : AddSubgroup (Fin 4 → ℂ) :=
  Λ.Lam ⊓ (cS J).toAddSubgroup

end Objects2

def derivationWord {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (μ : Fin n →₀ ℕ) : B → B :=
  (List.finRange n).foldr (fun j g => (⇑(δ j))^[μ j] ∘ g) id

def derivationTaylorSeries₂ {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : MvPowerSeries (Fin n) ℂ :=
  fun μ => (∏ j, ((μ j).factorial : ℂ))⁻¹ * α (derivationWord δ μ b)

def mS (n : ℕ) : Ideal (MvPowerSeries (Fin n) ℂ) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ℂ))

def wt (σ T' : ℕ) {n : ℕ} : Fin n → ℕ := fun j => if (j : ℕ) < σ then 1 else T'

section Objects3

variable {l : ℂ} (Λ : Lat l)

def ExpAt {n : ℕ} (u : Fin n → Fin 4 → ℂ) (w : Fin 4 → ℂ) : Pol → MvPowerSeries (Fin n) ℂ :=
  derivationTaylorSeries₂ (fun j => Λ.dv (u j)) (MvPolynomial.aeval (Λ.psi w)).toRingHom

def Gen (p : Ideal Pol) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Prop :=
  p1 ∈ cS J ∧ ∀ i ∈ J, (∀ γ ∈ Γ, 2 * (p1 i + γ i) ∉ (Λ.blk i).lattice) ∧
    ∀ c : ℂ, xv i - MvPolynomial.C c ∈ p →
      2 * p1 i ∉ (Λ.blk i).lattice ∧ Λ.xz i (p1 i) ≠ c ∧ Λ.xz i (2 * p1 i) ≠ c

def Adm (p : Ideal Pol) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 z : Fin 4 → ℂ) :
    Prop :=
  z ∈ FiniteZeroSet Λ p ∧ IsOffLattices Λ (z - p1) ∧
    ∀ γ ∈ Γ, IsOffLattices Λ (z + γ) ∧ ∀ i ∈ J, Λ.xz i (p1 i + γ i) ≠ Λ.xz i (z i - p1 i)

def translateExpIdeal (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) (p : Ideal Pol) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ)
    (γ : Fin 4 → ℂ) : Ideal (MvPowerSeries (Fin m) ℂ) :=
  Ideal.span {f | ∃ (z : Fin 4 → ℂ) (b : Pol), Adm Λ p J Γ p1 z ∧ b ∈ DerivativeIdeal₃ Λ F n ∧
    f = ExpAt Λ u (z + γ) b}

end Objects3

abbrev DoubledPolyRing : Type := MvPolynomial (Fin 8 ⊕ Fin 8) ℂ

def leftXVariable (i : Fin 4) : DoubledPolyRing := MvPolynomial.X (Sum.inl (Fin.castAdd 4 i))
def leftYVariable (i : Fin 4) : DoubledPolyRing := MvPolynomial.X (Sum.inl (Fin.natAdd 4 i))
def aX (i : Fin 4) : DoubledPolyRing := MvPolynomial.X (Sum.inr (Fin.castAdd 4 i))
def aY (i : Fin 4) : DoubledPolyRing := MvPolynomial.X (Sum.inr (Fin.natAdd 4 i))

def CoordinateVariables (J : Finset (Fin 4)) : Set (Fin 8) :=
  {k | ∃ i ∈ J, k = Fin.castAdd 4 i ∨ k = Fin.natAdd 4 i}

def chordNumeratorX (l : ℂ) (i : Fin 4) : DoubledPolyRing :=
  (leftYVariable i - aY i) ^ 2 - (MvPolynomial.C (a2 l) + leftXVariable i + aX i) * (leftXVariable i - aX i) ^ 2

def spec (a : Fin 8 → ℂ) : DoubledPolyRing →ₐ[ℂ] Pol :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k => MvPolynomial.C (a k))

section Objects4

variable {l : ℂ} (Λ : Lat l)

def dAI (i : Fin 4) : Derivation ℂ DoubledPolyRing DoubledPolyRing :=
  (2 * aY i) • MvPolynomial.pderiv (Sum.inr (Fin.castAdd 4 i)) +
    (Polynomial.aeval (aX i) (Polynomial.derivative (Λ.fc i))) •
      MvPolynomial.pderiv (Sum.inr (Fin.natAdd 4 i))

def aDirectionalDerivation (v : Fin 4 → ℂ) : Derivation ℂ DoubledPolyRing DoubledPolyRing := ∑ i, v i • dAI Λ i

def aIteratedDerivation (κ : Fin 2 → ℕ) : DoubledPolyRing → DoubledPolyRing :=
  (⇑(aDirectionalDerivation Λ Λ.w1))^[κ 0] ∘ (⇑(aDirectionalDerivation Λ Λ.w2))^[κ 1]

def Num (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ) : DoubledPolyRing :=
  ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
    ∏ i : Fin 4, if i ∈ J then (leftXVariable i - aX i) ^ (2 * D - 2 * m i) * chordNumeratorX l i ^ m i
      else aX i ^ m i

def TranslatedNumeratorDerivatives (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal Pol) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Set Pol :=
  {b | ∃ (κ : Fin 2 → ℕ) (z : Fin 4 → ℂ), κ 0 + κ 1 ≤ n ∧ Adm Λ p J Γ p1 z ∧
    b = spec (Λ.psi (z - p1)) (aIteratedDerivation Λ κ (Num l J D F))}

end Objects4

def Z1a : Prop :=
  ∀ (I : ℕ → Ideal Pol) (q : Ideal Pol), q.IsPrime → (∀ r < 9, I r ≤ I (r + 1)) → I 9 ≤ q →
    ∃ r < 9, ∃ p : Ideal Pol, p.IsPrime ∧ I (r + 1) ≤ p ∧ p ≤ q ∧
      ∃ e : Pol, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I r

def Z1b : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (z : Fin 4 → ℂ), IsOffLattices Λ z →
    ∀ b ∈ productCurveIdeal Λ, MvPolynomial.aeval (Λ.psi z) b = 0

def Z1f : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (z v : Fin 4 → ℂ) (t : ℂ) (b : Pol), IsOffLattices Λ (z + t • v) →
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.psi (z + s • v)) b)
      (MvPolynomial.aeval (Λ.psi (z + t • v)) (Λ.dv v b)) t

def Z1t : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (p : Ideal Pol) (z v : Fin 4 → ℂ), z ∈ FiniteZeroSet Λ p → v ∈ Stab Λ p →
    IsOffLattices Λ (z + v) → z + v ∈ FiniteZeroSet Λ p

def Z1v : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (p : Ideal Pol) (F : MvPolynomial (Fin 4) ℂ), F ≠ 0 → abscissaPolynomialInclusion F ∈ p →
    (FiniteZeroSet Λ p).Nonempty → Stab Λ p ≠ ⊤

def Z1s : Prop :=
  WeierstrassPairInjective → ∀ (l : ℂ) (Λ : Lat l) (i : Fin 4), (Λ.fc i).Separable

def Z1c : Prop :=
  WeierstrassPairInjective → ∀ (l : ℂ) (Λ : Lat l) (p : Ideal Pol), p.IsPrime → productCurveIdeal Λ ≤ p →
    ∀ (i : Fin 4) (c : ℂ), xv i - MvPolynomial.C c ∈ p → ∀ v ∈ Stab Λ p, v i = 0

def Z2 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) (δ : Fin n → Derivation ℂ B B),
    (∀ i j b, δ i (δ j b) = δ j (δ i b)) → ∀ α : B →+* ℂ,
      ∃ Φ : B →+* MvPowerSeries (Fin n) ℂ, ∀ b, Φ b = derivationTaylorSeries₂ δ α b

def Z3a : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal Pol)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ), (∀ i, F.degreeOf i < D) →
      ∀ b ∈ TranslatedNumeratorDerivatives Λ F D n p J Γ p1,
        b ∈ MvPolynomial.supported ℂ (CoordinateVariables J) ∧ b.totalDegree ≤ 12 * D

def Z3b : Prop :=
  WeierstrassPAddition → ∀ (l : ℂ) (Λ : Lat l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal Pol)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ), (∀ i, F.degreeOf i < D) → (∀ j, u j ∈ cS J) →
      (∀ γ ∈ Γ, γ ∈ cS J) → Gen Λ p J Γ p1 →
        ∀ γ ∈ Γ, Ideal.span (ExpAt Λ u (p1 + γ) '' TranslatedNumeratorDerivatives Λ F D n p J Γ p1) =
          translateExpIdeal Λ F n p J Γ p1 u γ

def Z4g : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (p : Ideal Pol), p.IsPrime →
    ∀ (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)), ∃ p1 : Fin 4 → ℂ, Gen Λ p J Γ p1

def Z4i : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (F : MvPolynomial (Fin 4) ℂ) (T' r : ℕ) (p : Ideal Pol)
    (J : Finset (Fin 4)) (h : IsCompl (cS J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    DerivativeIdeal₃ Λ F ((r + 1) * T') ≤ p → (∀ j : Fin m, (j : ℕ) < sig Λ h → u j ∈ Λ.GraphSubspace.map (proj h)) →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = γ) →
      ∀ γ ∈ Γ, ∀ f ∈ translateExpIdeal Λ F (r * T') p J Γ p1 u γ,
        (T' : ℕ∞) ≤ f.weightedOrder (wt (sig Λ h) T')

def MaxIdealPowLeTranslateIdealSupPow : Prop :=
  WeierstrassPairSurjective → WeierstrassPairInjective → ∀ (l : ℂ) (Λ : Lat l) (F : MvPolynomial (Fin 4) ℂ) (n c : ℕ) (p : Ideal Pol)
    (e : Pol) (J : Finset (Fin 4)) (h : IsCompl (cS J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    p.IsPrime → productCurveIdeal Λ ≤ p → DerivativeIdeal₃ Λ F n ≤ p → e ∉ p → Ideal.span {e} * p ^ c ≤ DerivativeIdeal₃ Λ F n →
    (FiniteZeroSet Λ p).Nonempty → m = J.card → (∀ j, u j ∈ cS J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = γ) → Gen Λ p J Γ p1 →
      ∀ γ ∈ Γ, ∀ k : ℕ, mS m ^ (4 * c) ≤ translateExpIdeal Λ F n p J Γ p1 u γ ⊔ mS m ^ k

def Z5 : Prop :=
  WeierstrassPairInjective → ∀ (l : ℂ) (Λ : Lat l) (D T' c σ : ℕ) (J : Finset (Fin 4)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) (L : Set Pol),
    1 ≤ T' → m = J.card → σ ≤ m → (∀ j, u j ∈ cS J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, γ ∈ cS J) → (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ CoordinateSublattice Λ J → γ = γ') →
    p1 ∈ cS J → (∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.blk i).lattice) →
    (∀ b ∈ L, b ∈ MvPolynomial.supported ℂ (CoordinateVariables J) ∧ b.totalDegree ≤ 12 * D) →
    (∀ γ ∈ Γ, (∀ f ∈ Ideal.span (ExpAt Λ u (p1 + γ) '' L),
        (T' : ℕ∞) ≤ f.weightedOrder (wt σ T')) ∧
      ∀ k : ℕ, mS m ^ (4 * c) ≤ Ideal.span (ExpAt Λ u (p1 + γ) '' L) ⊔ mS m ^ k) →
      Γ.card * T' ^ σ ≤ (144 * D) ^ m

def Z6 : Prop :=
  ∀ (l : ℂ) (Λ : Lat l) (D : ℕ) (V : Submodule ℂ (Fin 4 → ℂ)), V ≠ ⊤ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) →
    (∀ (J : Finset (Fin 4)) (h : IsCompl (cS J) V) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.Lam, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ CoordinateSublattice Λ J → γ = γ') →
        Γ.card * ((144 * D) ^ 2 + 1) ^ sig Λ h ≤ (144 * D) ^ J.card) →
      Λ.N ≤ (144 * D) ^ 6


theorem isOffLattices_half_period {l : ℂ} (Λ : Lat l) : IsOffLattices Λ (fun i => Λ.varpi i / 2) := by
  intro i
  fin_cases i <;>
    simp [Lat.varpi, Lat.blk, PeriodPair.ω₁_div_two_notMem_lattice,
      PeriodPair.ω₂_div_two_notMem_lattice]

theorem Ir_le_Ir_of_le {l : ℂ} (Λ : Lat l) (F : MvPolynomial (Fin 4) ℂ) {n n' : ℕ} (hn : n ≤ n') :
    DerivativeIdeal₃ Λ F n ≤ DerivativeIdeal₃ Λ F n' := by
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro b ⟨κ, hκ, rfl⟩
  exact ⟨κ, hκ.trans hn, rfl⟩

def ZeroEstimateAssembly : Prop :=
  Z1a → Z1b → Z1v → Z3a → Z3b → Z4g → Z4i → MaxIdealPowLeTranslateIdealSupPow → Z5 → Z6 → WeierstrassPairInjective → WeierstrassPAddition → WeierstrassPairSurjective → ZeroEstimateStatement

end

end IsogenyEstimate.TranscendenceArgument.Z
