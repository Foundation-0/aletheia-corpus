import Mathlib
import ZilberPink.Tori.Statement
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import ZilberPink.Modular.Reduction.Statement
import ZilberPink.Modular.ModularTorusCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkTori

open Filter NumberField IsDedekindDomain ZilberPinkModular.Z ZilberPinkModularCurves IsogenyEstimate

noncomputable section

def mn {F ι : Type} [Field F] [Fintype ι] (a : ι → ℤ) (x : ι → F) : F := ∏ i, x i ^ a i

theorem monomial_eq_monomial {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : mon a x = mn a x := rfl

def pw {F ι κ : Type} [Field F] [Fintype ι] (b : κ → ι → ℤ) (x : ι → F) : κ → F := fun l => mn (b l) x

def HasNonzeroCoords {F ι : Type} [Field F] (x : ι → F) : Prop := ∀ i, x i ≠ 0

def Lam {F ι : Type} [Field F] [Fintype ι] (x : ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | mn a x = 1}

def RelationLatticeModConstants (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∃ c : C, algebraMap C F c = mn a x}

def EventualRelationLattice {F ι : Type} [Field F] [Fintype ι] (x : ℕ → ι → F) : Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, mn a (x m) = 1}

def EventualRelationLatticeModConstants (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] [Fintype ι] (x : ℕ → ι → F) :
    Submodule ℤ (ι → ℤ) :=
  Submodule.span ℤ {a | ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = mn a (x m)}

abbrev rkZ {ι : Type} (L : Submodule ℤ (ι → ℤ)) : ℕ := Module.finrank ℤ L

def latticeSpanOverField (C : Type) [Field C] {ι : Type} (L : Submodule ℤ (ι → ℤ)) : Submodule C (ι → C) :=
  Submodule.span C ((fun (a : ι → ℤ) (i : ι) => ((a i : ℤ) : C)) '' (L : Set (ι → ℤ)))

def td (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ι → F) : ℕ :=
  (ZilberPinkModular.rk C (Set.range x)).toNat

def st {F ι : Type} (x : ℕ → ι → F) : ι → ZilberPinkModular.Z.Star F := fun i => Germ.ofFun fun m => x m i

instance charZeroStar (F : Type) [Field F] [CharZero F] : CharZero (ZilberPinkModular.Z.Star F) :=
  charZero_of_injective_ringHom
    (RingHom.injective ((Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ F) : F →+* ZilberPinkModular.Z.Star F))

abbrev algS (C F : Type) [Field C] [Field F] [Algebra C F] : Algebra (ZilberPinkModular.Z.Star C) (ZilberPinkModular.Z.Star F) :=
  (starHom (algebraMap C F)).toAlgebra

def tdS (C : Type) {F ι : Type} [Field C] [Field F] [Algebra C F] (x : ℕ → ι → F) : ℕ :=
  letI := algS C F
  td (ZilberPinkModular.Z.Star C) (st x)

def NoSmallOrthogonalExponent {F ι : Type} [Field F] [Fintype ι] (x : ι → F) (L : ℕ) : Prop :=
  ∀ e : ι → ℤ, (∀ i, |e i| ≤ (L : ℤ)) → (∀ a ∈ Lam x, a ⬝ᵥ e = 0) → e = 0

def hS {F ι : Type} [Field F] [CharZero F] [Fintype ι] (x : ι → F) : ℝ := ∑ i, hgt (x i)

abbrev Gam : Type := Qb ≃ₐ[ℚ] Qb

def cj {F ι : Type} [Field F] [Algebra ℚ F] (σ : F ≃ₐ[ℚ] F) (x : ι → F) : ι → F := fun i => σ (x i)

def dg {F ι : Type} [Field F] [Algebra ℚ F] (x : ι → F) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))

def TorusDegreeScale {n : ℕ} (x : ℕ → Fin n → Qb) (m : ℕ) : ℕ := dg (x m) + 2

def CoreAt (n : ℕ) : Prop :=
  ∀ x : ℕ → Fin n → Qb, (∀ m, HasNonzeroCoords (x m)) → EventualRelationLattice x = ⊥ → ∀ᶠ m in hyp, rkZ (Lam (x m)) ≤ td ℚ (st x)

def IsMinimalTorusSequence {n : ℕ} (x : ℕ → Fin n → Qb) : Prop :=
  ∀ (k : ℕ) (b : Fin k → Fin n → ℤ), k < n → LinearIndependent ℤ b →
    ∀ᶠ m in hyp, td ℚ (st x) + k <
      td ℚ (st fun m => pw b (x m)) + rkZ (Submodule.span ℤ (Set.range b) ⊔ Lam (x m))

def B1 : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [Algebra C F] [Fintype ι],
    (∀ x : ι → F, HasNonzeroCoords x → ∀ a b : ι → ℤ, mn (a + b) x = mn a x * mn b x ∧ mn a x ≠ 0 ∧
      (∀ r : ℤ, mn (r • a) x = mn a x ^ r) ∧ (a ∈ Lam x ↔ mn a x = 1) ∧
      (a ∈ RelationLatticeModConstants C x ↔ ∃ c : C, algebraMap C F c = mn a x)) ∧
    ∀ x : ℕ → ι → F, (∀ m, HasNonzeroCoords (x m)) →
      (∀ a, a ∈ EventualRelationLattice x ↔ ∀ᶠ m in hyp, mn a (x m) = 1) ∧
      (∀ a, a ∈ EventualRelationLatticeModConstants C x ↔ ∀ᶠ m in hyp, ∃ c : C, algebraMap C F c = mn a (x m)) ∧
      (∀ᶠ m in hyp, EventualRelationLattice x ≤ Lam (x m)) ∧ (∀ᶠ m in hyp, EventualRelationLatticeModConstants C x ≤ RelationLatticeModConstants C (x m)) ∧
      HasNonzeroCoords (st x) ∧ ∀ a, mn a (st x) = Germ.ofFun fun m => mn a (x m)

def B2 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B L : Submodule ℤ (ι → ℤ)),
    rkZ (B ⊔ L) + rkZ (B ⊓ L) = rkZ B + rkZ L ∧
    (∃ b : Fin (rkZ B) → ι → ℤ, LinearIndependent ℤ b ∧ Submodule.span ℤ (Set.range b) = B) ∧
    (∃ J : Finset ι, J.card + rkZ B = Fintype.card ι ∧ ∀ a ∈ B, (∀ i, i ∉ J → a i = 0) → a = 0) ∧
    (Fintype.card ι ≤ rkZ B → ∃ r : ℕ, 0 < r ∧ ∀ a : ι → ℤ, (r : ℤ) • a ∈ B) ∧
    (∀ q : ℤ, q ≠ 0 → (∀ a ∈ L, q • a ∈ B) → rkZ L ≤ rkZ B) ∧
    ∀ (κ : Type) [Fintype κ] (a : κ → ι → ℤ),
      (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      ∃ T : Finset κ, rkZ (B ⊔ L) ≤ T.card + rkZ B ∧ ∀ (C : Type) [Field C] [CharZero C] (lam : κ → C),
        (∑ l ∈ T, lam l • fun i => ((a l i : ℤ) : C)) ∈ latticeSpanOverField C B → ∀ l ∈ T, lam l = 0

def B3 : Prop :=
  ∀ (α : Type) (O : ℕ → Set α) (P : ℕ → ℕ → α → Prop), (∀ m, (O m).Nonempty) →
    (∀ s : ℕ → α, (∀ m, s m ∈ O m) → ∃ t, ∀ᶠ m in hyp, P t m (s m)) →
      ∃ t0, ∀ᶠ m in hyp, ∀ s ∈ O m, ∃ t ≤ t0, P t m s

def B4 : Prop :=
  (∀ (C E E' ι : Type) [Field C] [Field E] [Field E'] [Algebra C E] [Algebra C E'] [Fintype ι]
    (x : ι → E) (y : ι → E'),
    (∀ G : MvPolynomial ι C, MvPolynomial.aeval x G = 0 → MvPolynomial.aeval y G = 0) → td C y ≤ td C x) ∧
  (∀ (E E' ι κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype ι] [Fintype κ]
    (x : ι → E) (y : ι → E') (b : κ → ι → ℤ), HasNonzeroCoords x → HasNonzeroCoords y →
    (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval x G = 0 ↔ MvPolynomial.aeval y G = 0) →
      td ℚ (pw b x) = td ℚ (pw b y) ∧ td ℚ x = td ℚ y) ∧
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (y : ι → E) (b : κ → ι → ℤ),
    (∀ l, pw b y l ∈ IntermediateField.adjoin C (Set.range p)) →
      td C (Sum.elim p y) + td ℚ (pw b y) ≤ td C p + td ℚ y) ∧
  ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = td C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i)

def B5 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F],
    (∀ u v : F, 0 ≤ hgt u ∧ hgt (u * v) ≤ hgt u + hgt v ∧ hgt (u / v) ≤ hgt u + hgt v ∧
      hgt (u - 1) ≤ hgt u + 1 ∧ ∀ r : ℤ, hgt (u ^ r) = |(r : ℝ)| * hgt u) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (G : MvPolynomial ι ℤ),
      hgt (MvPolynomial.aeval y G) ≤ G.totalDegree * hS y + IsogenyEstimate.G.mvNorm G) ∧
    (∀ (ι : Type) [Fintype ι] (y : ι → F) (a : ι → ℤ) (T : ℝ), (∀ i, |(a i : ℝ)| ≤ T) →
      hgt (mn a y) ≤ T * hS y) ∧
    ∀ (n : ℕ) (y : Fin n → F) (a : Fin n → ℤ) (H : ℝ) (Q : ℕ), HasNonzeroCoords y → (∀ i, hgt (y i) ≤ H) → a ≠ 0 →
      mn a y = 1 → 1 ≤ Q →
      (∃ b : Fin n → ℤ, b ≠ 0 ∧ (∀ j, |b j| ≤ (Q : ℤ) ^ n) ∧ (∀ j, a j = 0 → b j = 0) ∧
        hgt (mn b y) ≤ n * H / Q) ∧
      (50 * (n : ℝ) * H * (dg y : ℝ) ^ 3 < Q → ∃ c : Fin n → ℤ, c ≠ 0 ∧ mn c y = 1 ∧
        (∀ j, |c j| ≤ 2 * (dg y : ℤ) ^ 2 * (Q : ℤ) ^ n) ∧ ∀ j, a j = 0 → c j = 0)

def B6 : Prop :=
  ∀ (n : ℕ) (L : Submodule ℤ (Fin n → ℤ)) (T : ℕ), 1 ≤ T →
    (∀ a ∈ L, a ≠ 0 → ∃ b ∈ L, b ≠ 0 ∧ (∀ j, a j = 0 → b j = 0) ∧ ∀ j, |b j| ≤ (T : ℤ)) →
    (∃ b : Fin n → Fin n → ℤ, (∀ l, b l ∈ L) ∧ (∀ l j, |b l j| ≤ (T : ℤ)) ∧
      ∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) ∧
    (rkZ L < n → ∃ e : Fin n → ℤ, e ≠ 0 ∧ (∀ j, |e j| ≤ (T : ℤ) ^ n) ∧ ∀ a ∈ L, a ⬝ᵥ e = 0)

def B7 : Prop :=
  ∀ (n : ℕ) (x : Fin n → Qb), (Set.range fun σ : Gam => cj σ x).Finite ∧
    (Set.range fun σ : Gam => cj σ x).ncard = dg x ∧ 1 ≤ dg x ∧
    ∀ σ : Gam, Lam (cj σ x) = Lam x ∧ dg (cj σ x) = dg x ∧ (∀ i, hgt (cj σ x i) = hgt (x i)) ∧
      ∀ a, mn a (cj σ x) = σ (mn a x)

def DerivationExtension : Prop :=
  ∀ (C F κ : Type) [Field C] [Field F] [CharZero C] [Algebra C F] (y : κ → F),
    AlgebraicIndependent C y → ∀ v : κ → F, ∃ δ : Derivation C F F, ∀ k, δ (y k) = v k

def TorusResidueLemma : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ι → F) (γ : ι → C) (w : F), HasNonzeroCoords η →
    (∀ δ : Derivation C F F, δ w = ∑ i, γ i • (δ (η i) / η i)) → γ ∈ latticeSpanOverField C (RelationLatticeModConstants C η)

def TorusAxTheorem : Prop :=
  ∀ (C F ι L Z : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    [Fintype L] [Fintype Z] (Δ : Set (Derivation C F F)) (η : ι → F) (c : L → ι → C) (w : L → F)
    (D : Z → Derivation C F F) (ix : Z → ι), HasNonzeroCoords η →
    (∀ f : F, (∀ δ ∈ Δ, δ f = 0) → ∃ a : C, algebraMap C F a = f) →
    (∀ lam : L → C, (∑ l, lam l • c l) ∈ latticeSpanOverField C (RelationLatticeModConstants C η) → lam = 0) →
    (∀ δ ∈ Δ, ∀ l, δ (w l) = ∑ i, c l i • (δ (η i) / η i)) →
    (∀ k, D k ∈ Δ) → (∀ k k', D k (η (ix k')) = 0 ↔ k ≠ k') →
      Fintype.card L + Fintype.card Z ≤ td C (Sum.elim η w)

def WeakZilberPinkForTori : Prop :=
  ∀ (C F ι : Type) [Field C] [Field F] [CharZero C] [IsAlgClosed C] [Algebra C F] [Fintype ι]
    (η : ℕ → ι → F), (∀ m, HasNonzeroCoords (η m)) →
      ∀ᶠ m in hyp, rkZ (RelationLatticeModConstants C (η m)) + td C (η m) ≤ rkZ (EventualRelationLatticeModConstants C η) + tdS C η

def ResidueImplication : Prop := B1 → B4 → DerivationExtension → TorusResidueLemma
def AxImplication : Prop := B4 → TorusResidueLemma → TorusAxTheorem
def WeakZilberImplication : Prop := B1 → B2 → B4 → DerivationExtension → TorusAxTheorem → WeakZilberPinkForTori

def Bad {n : ℕ} (x : ℕ → Fin n → Qb) : Prop := 0 < n ∧ (∀ m, HasNonzeroCoords (x m)) ∧ EventualRelationLattice x = ⊥ ∧ IsMinimalTorusSequence x

def M1 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Qb), (∀ k < n, CoreAt k) → (∀ m, HasNonzeroCoords (x m)) → EventualRelationLattice x = ⊥ →
    (∀ᶠ m in hyp, td ℚ (st x) < rkZ (Lam (x m))) → Bad x

def M2 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Qb), Bad x → (∀ σ : ℕ → Gam, Bad fun m => cj (σ m) (x m)) ∧
    ∀ L : ℕ, ∀ᶠ m in hyp, NoSmallOrthogonalExponent (x m) L

def M3 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Qb), Bad x → ∀ B : Submodule ℤ (Fin n → ℤ), rkZ B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin k) ℤ), (∀ l, b l ∈ B) ∧ (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (pw b (x m)) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (pw b (x m)) (g i) * mn (α i) (x m) = 0

def FirstPreliminaryImplication : Prop := B1 → B2 → M1
def SecondPreliminaryImplication : Prop := B1 → B2 → B4 → B7 → M2
def ThirdPreliminaryImplication : Prop := B1 → B2 → B4 → M3

abbrev ComplexLaurentField : Type := FractionRing (PowerSeries ℂ)

def toLaurentSeriesField {ι : Type} (f : ι → PowerSeries ℂ) : ι → ComplexLaurentField := fun i => algebraMap (PowerSeries ℂ) ComplexLaurentField (f i)

def IsFormalArc {k c : ℕ} (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) : Prop :=
  (∀ j, PowerSeries.derivative (R := ℂ) (η j) = PowerSeries.derivative (R := ℂ) (W j) * η j) ∧
    (∃ j, PowerSeries.derivative (R := ℂ) (W j) ≠ 0) ∧
    ∀ l l', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      MvPolynomial.aeval ![∑ j, a l j • W j, ∑ j, a l' j • W j] H = 0

def C1 : Prop :=
  ∀ (k c : ℕ) (pr : Fin 0 → Fin 0 × Fin 0) (Gs : Finset (MvPolynomial (ZilberPinkModular.MixedModularTorusCount.Kap 0 k) ℂ))
    (a : Fin c → Fin k → ℤ) (p : ZilberPinkModular.MixedModularTorusCount.Kap 0 k → ℂ), ZilberPinkModular.MixedModularTorusCount.HasModularTorusAnalyticArc pr Gs a p →
      ∃ η W : Fin k → PowerSeries ℂ, IsFormalArc a η W ∧
        (∀ j, PowerSeries.constantCoeff (η j) = ZilberPinkModular.F.ee (p (Sum.inr j))) ∧
        ∀ G ∈ Gs, MvPolynomial.aeval (Sum.elim Fin.elim0 η) G = 0

def ArcOut {k : ℕ} (L : Submodule ℤ (Fin k → ℤ)) (y : Fin k → ℂ) (η : Fin k → ComplexLaurentField) : Prop :=
  rkZ (RelationLatticeModConstants ℂ η) < k ∧ rkZ (RelationLatticeModConstants ℂ η ⊔ L) ≤ rkZ (RelationLatticeModConstants ℂ η) + td ℂ η ∧
    ∀ b ∈ RelationLatticeModConstants ℂ η, mn b η = algebraMap ℂ ComplexLaurentField (mn b y)

def C2 : Prop :=
  ∀ (k c : ℕ) (a : Fin c → Fin k → ℤ) (η W : Fin k → PowerSeries ℂ) (L : Submodule ℤ (Fin k → ℤ)),
    IsFormalArc a η W → (∀ j, PowerSeries.constantCoeff (η j) ≠ 0) →
    (∀ v ∈ L, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range a)) →
      ArcOut L (fun j => PowerSeries.constantCoeff (η j)) (toLaurentSeriesField η)

def Arcs {n : ℕ} (x : ℕ → Fin n → Qb) : Prop :=
  ∃ (σ : ℕ → Gam) (η : ℕ → Fin n → ComplexLaurentField), (∀ m, HasNonzeroCoords (η m)) ∧
    (∀ G : MvPolynomial (Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (η m) G = 0) ∧
    ∀ᶠ m in hyp, ArcOut (Lam (x m)) (fun j => ((cj (σ m) (x m) j : Qb) : ℂ)) (η m)

def C3 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Qb), Bad x → (∃ j : ℕ, ∀ᶠ m in hyp, hS (x m) ≤ (TorusDegreeScale x m : ℝ) ^ j) → Arcs x

def C4 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → Qb), Bad x → Arcs x → False

def SecondCountingImplication : Prop := B1 → B2 → B4 → TorusAxTheorem → C2
def ThirdCountingImplication : Prop := B1 → B5 → B6 → B7 → C1 → C2 → ZilberPinkModular.MixedModularTorusCount.PWg → C3
def FourthCountingImplication : Prop := B1 → B2 → B4 → B7 → WeakZilberPinkForTori → C4

def NuLe (F : Type) [Field F] [NumberField F] {ι : Type} (y : ι → F) (θ : ℝ) : Prop :=
  ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ∃ i, v.valuation F (y i) ≠ 1) →
    ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * θ

def TameConjugateCondition {F : Type} [Field F] [CharZero F] {n : ℕ} (u : Fin n → F) (θ : ℝ) : Prop :=
  ∀ σ : F ≃ₐ[ℚ] F, cj σ u ≠ u → ∃ b : Fin n → ℤ, mn b (cj σ u / u) ≠ 1 ∧ hgt (mn b (cj σ u / u)) ≤ θ

def P1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n Q : ℕ) (u : Fin n → F), HasNonzeroCoords u → 1 ≤ Q →
    NoSmallOrthogonalExponent u (Q ^ (n * n)) → TameConjugateCondition u (2 * n * hS u / Q)

def P2 : Prop :=
  ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (y : ι → F), HasNonzeroCoords y →
    NuLe F y (2 * hS y) ∧ (∀ L : ℕ, 1 ≤ L → NoSmallOrthogonalExponent y L → NuLe F y (2 * hS y / L)) ∧
    0 ≤ logProjectiveRadical F y ∧ 0 ≤ logRootDiscriminant F ∧
    (∀ (κ : Type) [Fintype κ] (f : κ → ι), logProjectiveRadical F (y ∘ f) ≤ logProjectiveRadical F y) ∧
    ∀ (κ κ' : Type) (z : κ → F) (z' : κ' → F) (θ θ' : ℝ), NuLe F z θ → NuLe F z' θ' →
      (∀ v : HeightOneSpectrum (𝓞 F), (∀ i, v.valuation F (z i) = 1) → (∀ i, v.valuation F (z' i) = 1) →
        ∀ i, v.valuation F (y i) = 1) → logProjectiveRadical F y ≤ θ + θ'

def up {Om : Type} [Field Om] [Algebra ℚ Om] {F : IntermediateField ℚ Om} {n : ℕ} (u : Fin n → F) :
    Fin n → Om := fun i => (u i : Om)

def P3 : Prop :=
  ∀ (Om : Type) [Field Om] [NumberField Om] [IsGalois ℚ Om] (F : IntermediateField ℚ Om) (n μ : ℕ)
    (u : Fin n → F) (θ : ℝ) (H : Subgroup (Om ≃ₐ[ℚ] Om)), HasNonzeroCoords u → 0 ≤ θ → NuLe F u θ → TameConjugateCondition (up u) θ →
    F.fixingSubgroup ≤ H → ((fun σ => cj σ (up u)) '' (H : Set (Om ≃ₐ[ℚ] Om))).ncard ≤ μ →
    ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ v ∈ T, ∃ w : HeightOneSpectrum (𝓞 Om), w.asIdeal.LiesOver v.asIdeal ∧
        ∃ σ ∈ H, σ ∈ Ideal.inertia (Om ≃ₐ[ℚ] Om) w.asIdeal ∧ cj σ (up u) ≠ up u) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        (Module.finrank ℚ F : ℝ) * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def P4 : Prop :=
  ∀ (Om : Type) [Field Om] [NumberField Om] [IsGalois ℚ Om] (F : IntermediateField ℚ Om) (n D : ℕ)
    (u : Fin n → F) (θ : ℝ), HasNonzeroCoords u → 0 ≤ θ → NuLe F u θ → TameConjugateCondition (up u) θ → Module.finrank ℚ F ≤ D →
    ∀ Ps : Finset ℕ, (∀ p ∈ Ps, p.Prime ∧ ∃ w : HeightOneSpectrum (𝓞 Om), (p : 𝓞 Om) ∈ w.asIdeal ∧
        ∃ σ ∈ Ideal.inertia (Om ≃ₐ[ℚ] Om) w.asIdeal, cj σ (up u) ≠ up u) →
      ∑ p ∈ Ps, Real.log p ≤ 3 * (D : ℝ) ^ 3 * (θ + 1)

def P5 : Prop :=
  ∀ (Om : Type) [Field Om] [NumberField Om] [IsGalois ℚ Om] (K : IntermediateField ℚ Om) (n μ : ℕ)
    (s : Fin n → K) (θ : ℝ) (H : Subgroup (Om ≃ₐ[ℚ] Om)) (Ps : Finset ℕ), HasNonzeroCoords s → 0 ≤ θ → NuLe K s θ →
    TameConjugateCondition (up s) θ → IntermediateField.adjoin ℚ (Set.range (up s)) = K → K.fixingSubgroup ≤ H →
    ((fun σ => cj σ (up s)) '' (H : Set (Om ≃ₐ[ℚ] Om))).ncard ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 Om),
      (p : 𝓞 Om) ∈ w.asIdeal → Ideal.inertia (Om ≃ₐ[ℚ] Om) w.asIdeal ≤ H) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      logRootDiscriminant K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      logRootDiscriminant K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * (θ + 2 * (μ : ℝ) ^ 2 * (θ + 1))

def Fix {n : ℕ} (s u : Fin n → Qb) (Y : ℝ) : Set Gam :=
  {σ | (∀ (τ : Gam) (i : Fin n), σ (τ (u i)) = τ (u i)) ∧ ∀ τ τ' : Gam,
    (∀ k, hgt (τ (s k) / τ' (s k)) ≤ Y) → ∀ l, σ (τ (s l) / τ' (s l)) = τ (s l) / τ' (s l)}

def Orb {n : ℕ} (s u : Fin n → Qb) (Y : ℝ) : Set (Fin n → Qb) := (fun σ => cj σ s) '' Fix s u Y

def Fld {n : ℕ} (s : Fin n → Qb) (μ : ℕ) (E1 E θ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* Qb) (s' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (s' i) = s i) ∧ Module.finrank ℚ K = dg s ∧
      Module.finrank K1 K ≤ μ ∧ logRootDiscriminant K1 ≤ E1 ∧ logRootDiscriminant K ≤ E ∧ NuLe K s' θ

def P6 : Prop :=
  ∀ (n μ Q1 Q2 : ℕ) (s : Fin n → Qb) (A : Fin n → Fin n → ℤ) (Y : ℝ), 0 < n → HasNonzeroCoords s → 1 ≤ Q1 → 1 ≤ Q2 →
    0 ≤ Y → NoSmallOrthogonalExponent s (Q1 ^ (n * n)) → NoSmallOrthogonalExponent (pw A s) (Q2 ^ (n * n)) → (Orb s (pw A s) Y).ncard ≤ μ →
      Fld s μ (10 * n * (dg s : ℝ) ^ 9 * (Y + 2 * n * hS (pw A s) / Q2 + 1))
        (10 * n * (dg s : ℝ) ^ 9 * (Y + 2 * n * hS (pw A s) / Q2 + 1) +
          μ * (2 * n * hS s / Q1 + 2 * (μ : ℝ) ^ 2 * (2 * n * hS s / Q1 + 1))) (2 * n * hS s / Q1)

def Proj {n : ℕ} (x : ℕ → Fin n → Qb) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) : Prop :=
  ∃ j0 : ℕ, ∀ᶠ m in hyp, (∀ l i, |A m l i| ≤ (X m : ℤ) ^ j0) ∧
    ∃ q : ℤ, q ≠ 0 ∧ ∀ a ∈ Lam (x m), ∑ l, a l • A m l = q • a

def P7 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Qb) (X : ℕ → ℕ), (∀ m, HasNonzeroCoords (x m)) → (∀ m, 2 ≤ X m) →
    ∃ A : ℕ → Fin n → Fin n → ℤ, Proj x X A ∧ ∀ j : ℕ, ∀ᶠ m in hyp, NoSmallOrthogonalExponent (pw (A m) (x m)) (X m ^ j)

def FirstIntermediateImplication : Prop := B1 → B2 → B5 → B6 → P1
def SecondIntermediateImplication : Prop := B1 → P2
def ThirdIntermediateImplication : Prop := B1 → B5 → P2 → P3
def FourthIntermediateImplication : Prop := P3 → P4
def FifthIntermediateImplication : Prop := P3 → P5
def SixthIntermediateImplication : Prop := B1 → B5 → B7 → P1 → P2 → P4 → P5 → P6
def SeventhIntermediateImplication : Prop := B1 → P7

def CxP {I : Type} (m : Polynomial (MvPolynomial I ℤ)) (δ : ℕ) : Prop :=
  m.natDegree ≤ δ ∧ ∀ i, IsogenyEstimate.G.HasDegreeAndNormLe (m.coeff i) δ

def evP {I F : Type} [Field F] (t : I → F) (u : F) (m : Polynomial (MvPolynomial I ℤ)) : F :=
  Polynomial.eval₂ (MvPolynomial.aeval t : MvPolynomial I ℤ →ₐ[ℤ] F).toRingHom u m

def R1 : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (I F : Type) [Field F] (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I ℤ)) (G : MvPolynomial ι ℤ) (δ : ℕ), 2 ≤ δ →
    (∀ j, 1 ≤ (m j).natDegree ∧ CxP (m j) δ ∧ evP t (η j) (m j) = 0) → IsogenyEstimate.G.HasDegreeAndNormLe G δ →
      ∃ R : Polynomial (MvPolynomial I ℤ), R ≠ 0 ∧ CxP R (δ ^ c) ∧ evP t (MvPolynomial.aeval η G) R = 0

def R2 : Prop :=
  ∀ (A B L : Type) [CommRing A] [CommRing B] [IsDomain B] [Field L] [IsAlgClosed L] [Algebra A B]
    [Algebra.IsIntegral A B], Function.Injective (algebraMap A B) →
      ∀ φ : A →+* L, ∃ ψ : B →+* L, ∀ a, ψ (algebraMap A B a) = φ a

def R3 : Prop :=
  ∀ (I ι : Type) [Fintype ι] (t z : I → ℂ) (y : ι → ℂ) (m : ι → Polynomial (MvPolynomial I ℤ)),
    AlgebraicIndependent ℚ t → (∀ j, MvPolynomial.aeval z (m j).leadingCoeff ≠ 0 ∧ evP z (y j) (m j) = 0) →
      ∃ η : ι → ℂ, (∀ j, evP t (η j) (m j) = 0) ∧ ∀ G : MvPolynomial (I ⊕ ι) ℤ,
        MvPolynomial.aeval (Sum.elim t η) G = 0 → MvPolynomial.aeval (Sum.elim z y) G = 0

def R4 : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → ℂ) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    ∃ η : ℕ → ι → ℂ, ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ G : MvPolynomial ι ℤ, IsogenyEstimate.G.HasDegreeAndNormLe G (X m ^ j) →
      (MvPolynomial.aeval (η m) G = 0 ↔ MvPolynomial.aeval (y m) G = 0) ∧
      (IsAlgebraic ℚ (MvPolynomial.aeval (η m) G) → hgt (MvPolynomial.aeval (y m) G) ≤ (X m : ℝ) ^ j')

def R4m : Prop :=
  ∀ (ι : Type) [Fintype ι] (y : ℕ → ι → Qb) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) → (∀ m, HasNonzeroCoords (y m)) →
    ∃ η : ℕ → ι → ℂ, (∀ m, HasNonzeroCoords (η m)) ∧
      (∀ G : MvPolynomial ι ℤ, MvPolynomial.aeval (st η) G = 0 ↔ MvPolynomial.aeval (st y) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, ∀ a : ι → ℤ, (∀ i, |a i| ≤ (X m : ℤ) ^ j) →
        (mn a (y m) = 1 → mn a (η m) = 1) ∧ (a ∈ RelationLatticeModConstants Qb (η m) → hgt (mn a (y m)) ≤ (X m : ℝ) ^ j')

def blk {k n : ℕ} (i : Fin k) (L : Submodule ℤ (Fin k × Fin n → ℤ)) : Submodule ℤ (Fin n → ℤ) :=
  Submodule.span ℤ {a | ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)}

def R5 : Prop :=
  ∀ k n : ℕ, (∀ L : Submodule ℤ (Fin k × Fin n → ℤ), rkZ L = ∑ i, rkZ (blk i L) ∧ ∀ i a, a ∈ blk i L ↔
      ∃ v ∈ L, (∀ p : Fin k × Fin n, i < p.1 → v p = 0) ∧ a = fun l => v (i, l)) ∧
    ∀ (C E : Type) [Field C] [Field E] [Algebra C E] (y : Fin k × Fin n → E) (e : Fin k → ℕ),
      (∀ i, td C (Sum.elim (fun p : {p : Fin k × Fin n // p.1 < i} => y p) fun l => y (i, l)) ≤
        td C (fun p : {p : Fin k × Fin n // p.1 < i} => y p) + e i) → td C y ≤ ∑ i, e i

def DepAt {n : ℕ} (X : ℕ → ℕ) (s : ℕ → ℕ → Fin n → Qb) (i : ℕ) (r : ℕ) (φ : Fin n → Fin i → Fin n → ℤ)
    (j m : ℕ) (s' : Fin n → Qb) : Prop :=
  0 < r ∧ ∀ l, hgt (s' l ^ r / ∏ k : Fin i, mn (φ l k) (s k m)) ≤ (X m : ℝ) ^ j

def R6 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Qb) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ) (σ : ℕ → ℕ → Gam), Bad x →
    (∀ m, 2 ≤ X m) → Proj x X A → (∀ k m, pw (A m) (cj (σ k m) (x m)) = pw (A m) (x m)) →
      ∃ i, 1 ≤ i ∧ i ≤ n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        DepAt X (fun k m => cj (σ k m) (x m)) i r φ j m (cj (σ i m) (x m))

def R7 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Qb) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), Bad x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : Gam → Fin (t0 + 1), ∀ σ τ : Gam,
      pw (A m) (cj σ (x m)) = pw (A m) (x m) → pw (A m) (cj τ (x m)) = pw (A m) (x m) → cl σ = cl τ →
        ∀ l, hgt (σ (x m l) / τ (x m l)) ≤ (X m : ℝ) ^ j

def R8 : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Qb) (X : ℕ → ℕ) (A : ℕ → Fin n → Fin n → ℤ), Bad x → (∀ m, 2 ≤ X m) →
    Proj x X A → ∃ μ j : ℕ, ∀ᶠ m in hyp, (Orb (x m) (pw (A m) (x m)) ((X m : ℝ) ^ j)).ncard ≤ μ

def FirstReductionImplication : Prop := R2 → R3
def FourthReductionImplication : Prop := R1 → R3 → R4
def FourthReductionVariantImplication : Prop := B1 → R4 → R4m
def SixthReductionImplication : Prop := B1 → B2 → B4 → B7 → WeakZilberPinkForTori → M2 → R4m → R5 → R6
def SeventhReductionImplication : Prop := B1 → B3 → B5 → R6 → R7
def EighthReductionImplication : Prop := B1 → B2 → B7 → M3 → R7 → R8

def Large {n : ℕ} (x : ℕ → Fin n → Qb) : Prop := ∀ j : ℕ, ∀ᶠ m in hyp, (TorusDegreeScale x m : ℝ) ^ j < hS (x m)

def Thin {n : ℕ} (x : ℕ → Fin n → Qb) : Prop :=
  ∃ μ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    Fld (x m) μ (hS (x m) / (TorusDegreeScale x m : ℝ) ^ j) (ε * hS (x m)) (ε * hS (x m))

def E1 : Prop := ∀ (n : ℕ) (x : ℕ → Fin n → Qb), Bad x → Large x → Thin x
def E2 : Prop := TermsRel → ∀ (n : ℕ) (x : ℕ → Fin n → Qb), Bad x → Large x → Thin x → False
def FirstConcludingImplication : Prop := B5 → B7 → M2 → P6 → P7 → R8 → E1
def SecondConcludingImplication : Prop := B1 → B2 → B5 → B7 → M3 → P2 → E2

theorem core_of (m1 : M1) (c3 : C3) (c4 : C4) (e1 : E1) (e2 : E2) (h : TermsRel) (n : ℕ) : CoreAt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx h0
    by_contra hc
    have hb : Bad x := m1 n x ih hx h0
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hs : ∃ j : ℕ, ∀ᶠ m in hyp, hS (x m) ≤ (TorusDegreeScale x m : ℝ) ^ j
    · exact c4 n x hb (c3 n x hb hs)
    · have hl : Large x := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hs ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h n x hb hl (e1 n x hb hl)

def AlgebraicTorusRankBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ℕ → ι → Qb), (∀ m, HasNonzeroCoords (x m)) →
    ∀ᶠ m in hyp, rkZ (Lam (x m)) ≤ rkZ (EventualRelationLattice x) + td ℚ (st x)

def T2 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → ℂ) (t : κ → ℂ) (f : MvPolynomial (ι ⊕ κ) ℤ),
    AlgebraicIndependent ℚ t → MvPolynomial.aeval (Sum.elim x t) f ≠ 0 →
      ∃ (z : ι ⊕ κ → Qb) (r : ℕ), 0 < r ∧ (∀ k, z (Sum.inr k) ^ r = 1) ∧ MvPolynomial.aeval z f ≠ 0 ∧
        ∀ G : MvPolynomial (ι ⊕ κ) ℤ, MvPolynomial.aeval (Sum.elim x t) G = 0 → MvPolynomial.aeval z G = 0

def T3 : Prop :=
  ∀ (E ι κ : Type) [Field E] [CharZero E] [Fintype ι] [Fintype κ] (x : ι → E) (T : κ → E), HasNonzeroCoords x →
    AlgebraicIndependent ℚ T → ∃ k : ℕ, ∀ (a : ι → ℤ) (c : κ → ℤ),
      mn a x * mn c (fun i => T i + (k : E)) = 1 → c = 0

def ComplexTorusRankBound : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ℕ → ι → ℂ) (T : ℕ → κ → ℂ), (∀ m, HasNonzeroCoords (x m)) →
    (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      rkZ (Lam (x m)) + Fintype.card κ ≤ rkZ (EventualRelationLattice x) + td ℚ (Sum.elim (st x) (st T))

def O1 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Tor p → ∃ S : Finset (Fin n → ℤ),
    (∀ a ∈ S, ∃ x ∈ TorusZeroLocus p, mon a x ≠ 1) ∧ ∀ q, Tor q → p ≤ q → defect q < defect p →
      ∃ a ∈ S, ∀ x ∈ TorusZeroLocus q, mon a x = 1

def Core0Of : Prop := B1 → B2 → B4 → (∀ n, CoreAt n) → AlgebraicTorusRankBound
def SecondTransferImplication : Prop := B4 → R2 → T2
def ThirdTransferImplication : Prop := B1 → T3
def CoreCOf : Prop := B1 → B2 → B4 → T2 → T3 → AlgebraicTorusRankBound → ComplexTorusRankBound
def ComplexCaseImplication : Prop := B1 → B2 → B4 → ComplexTorusRankBound → O1
def ZilberPinkAtypicalImplication : Prop := B1 → (TermsRel → O1) → ZilberPinkAtypicalInTori
def OptimalityImplication : Prop := ZilberPinkAtypicalInTori → FiniteOptimalInTori
def TorusIntersectionImplication : Prop := B1 → B2 → (TermsRel → O1) → IntersectionsWithTori
def RelOf : Prop := P2 → RelativeOfNondegenerateSumInequality ∧ RelOfAbs

theorem zilberPink_tori_of_implications (b1 : B1) (b2 : B2) (b3 : B3) (b4 : B4) (b5 : B5) (b6 : B6) (b7 : B7) (ext : DerivationExtension)
    (res : ResidueImplication) (ax : AxImplication) (wz : WeakZilberImplication) (m1 : FirstPreliminaryImplication) (m2 : SecondPreliminaryImplication) (m3 : ThirdPreliminaryImplication) (c1 : C1) (c2 : SecondCountingImplication)
    (c3 : ThirdCountingImplication) (c4 : FourthCountingImplication) (pwg : ZilberPinkModular.MixedModularTorusCount.PWg) (p1 : FirstIntermediateImplication) (p2 : SecondIntermediateImplication) (p3 : ThirdIntermediateImplication) (p4 : FourthIntermediateImplication)
    (p5 : FifthIntermediateImplication) (p6 : SixthIntermediateImplication) (p7 : SeventhIntermediateImplication) (r1 : R1) (r2 : R2) (r3 : FirstReductionImplication) (r4 : FourthReductionImplication) (r4m : FourthReductionVariantImplication)
    (r5 : R5) (r6 : SixthReductionImplication) (r7 : SeventhReductionImplication) (r8 : EighthReductionImplication) (e1 : FirstConcludingImplication) (e2 : SecondConcludingImplication) (k0 : Core0Of) (t2 : SecondTransferImplication)
    (t3 : ThirdTransferImplication) (kc : CoreCOf) (o1 : ComplexCaseImplication) (zpa : ZilberPinkAtypicalImplication) (opt : OptimalityImplication) (cit : TorusIntersectionImplication) (rel : RelOf) :
    IntersectionsWithTori ∧ ZilberPinkAtypicalInTori ∧ FiniteOptimalInTori ∧ RelativeOfNondegenerateSumInequality ∧ RelOfAbs := by
  have hAX := ax b4 (res b1 b4 ext)
  have hWZ := wz b1 b2 b4 ext hAX
  have hM2 := m2 b1 b2 b4 b7
  have hM3 := m3 b1 b2 b4
  have hP2 := p2 b1
  have hP3 := p3 b1 b5 hP2
  have hP6 := p6 b1 b5 b7 (p1 b1 b2 b5 b6) hP2 (p4 hP3) (p5 hP3)
  have hR8 := r8 b1 b2 b7 hM3 (r7 b1 b3 b5 (r6 b1 b2 b4 b7 hWZ hM2 (r4m b1 (r4 r1 (r3 r2))) r5))
  have hO : TermsRel → O1 := fun h => o1 b1 b2 b4 (kc b1 b2 b4 (t2 b4 r2) (t3 b1) (k0 b1 b2 b4
    (core_of (m1 b1 b2) (c3 b1 b5 b6 b7 c1 (c2 b1 b2 b4 hAX) pwg) (c4 b1 b2 b4 b7 hWZ)
      (e1 b5 b7 hM2 hP6 (p7 b1) hR8) (e2 b1 b2 b5 b7 hM3 hP2) h)))
  exact ⟨cit b1 b2 hO, zpa b1 hO, opt (zpa b1 hO), rel hP2⟩

end

end ZilberPinkTori
