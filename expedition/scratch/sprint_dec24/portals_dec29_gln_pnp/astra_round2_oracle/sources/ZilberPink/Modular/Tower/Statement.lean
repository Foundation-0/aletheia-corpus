import ZilberPink.Modular.Tower.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F

noncomputable section

open Filter Topology

def kap {Nu : Type} {ℓ : ℕ} (κ : Nu → Fin ℓ → ℚ) (β : Nu →₀ ℕ) : Fin ℓ → ℚ :=
  β.sum fun j n => (n : ℚ) • κ j

def mono {ι : Type} (v : ι → ℂ) (α : ι →₀ ℕ) : ℂ := α.prod fun i n => v i ^ n

def WeierstrassDivision : Prop :=
  ∀ (Y : Type) [Fintype Y] (P : (Option Y → ℂ) → ℂ) (μ : ℕ), AnalyticAt ℂ P 0 →
    analyticOrderAt (fun u : ℂ => P (fun o => o.elim u fun _ => 0)) 0 = (μ : ℕ∞) →
    ∀ f : (Option Y → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      ∃ (h : (Option Y → ℂ) → ℂ) (r : Fin μ → (Y → ℂ) → ℂ),
        AnalyticAt ℂ h 0 ∧ (∀ i, AnalyticAt ℂ (r i) 0) ∧
          f =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, r i (fun y => w (some y)) * w none ^ (i : ℕ)

def MonomialPreparation : Prop :=
  ∀ (Λ I Nu : Type) [Fintype Λ] [Fintype I] [Fintype Nu] (ℓ : ℕ)
    (lt : (Nu →₀ ℕ) → (Nu →₀ ℕ) → Prop), IsStrictTotalOrder (Nu →₀ ℕ) lt →
    (∀ a b c, lt a b → lt (a + c) (b + c)) → (∀ b, b ≠ 0 → lt 0 b) →
    ∀ κ : Nu → Fin ℓ → ℚ,
    ∃ (r : ℕ) (β β' : Fin r → (Nu →₀ ℕ)),
      (∀ i, lt (β' i) (β i) ∧ kap κ (β i) = kap κ (β' i)) ∧
      ∀ Φ : (Λ → ℂ) × (I → ℂ) × (Nu → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (A : Finset ((I →₀ ℕ) × (Nu →₀ ℕ)))
          (a : (I →₀ ℕ) × (Nu →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) → ℂ)
          (U : (I →₀ ℕ) × (Nu →₀ ℕ) → (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (Nu → ℂ) → ℂ),
          Set.InjOn (kap κ) (Prod.snd '' (A : Set ((I →₀ ℕ) × (Nu →₀ ℕ)))) ∧
          (∀ q ∈ A, AnalyticAt ℂ (a q) 0 ∧ AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
          ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Fin r → ℂ) × (I → ℂ) × (Nu → ℂ)),
            (∀ i, mono w.2.2.2 (β i) = w.2.1 i * mono w.2.2.2 (β' i)) →
            Φ (w.1, w.2.2.1, w.2.2.2) =
              ∑ q ∈ A, a q (w.1, w.2.1) * mono w.2.2.1 q.1 * mono w.2.2.2 q.2 * U q w

def TaylorExpansionUniform : Prop :=
  ∀ (Λ Nu I : Type) [Fintype Λ] [Fintype Nu] [Fintype I] [DecidableEq I]
    (φ : (Λ → ℂ) × (Nu → ℂ) × (I → ℂ) → ℂ), AnalyticAt ℂ φ 0 → ∀ n' : ℕ,
    ∃ (C : ℝ) (c : (I → Fin n') → (Λ → ℂ) → ℂ), (∀ α, AnalyticAt ℂ (c α) 0) ∧
      ∀ᶠ w in 𝓝 (0 : (Λ → ℂ) × (Nu → ℂ) × (I → ℂ)), (∀ α, ‖c α w.1‖ ≤ C) ∧
        ‖φ w - ∑ α : I → Fin n',
            (if ∑ i, (α i : ℕ) < n' then c α w.1 * ∏ i, w.2.2 i ^ (α i : ℕ) else 0)‖ ≤
          C * (‖w.2.2‖ ^ n' + ‖w.2.1‖)

def CRf : Prop :=
  ∀ (M r : ℕ) (h : (Fin M → ℂ) → (Fin r → ℂ)), AnalyticAt ℂ h 0 →
    (∀ (k : ℕ) (I : Fin k → Fin r) (J : Fin k → Fin M),
      (Matrix.of fun a b => fderiv ℂ h 0 (Pi.single (J b) 1) (I a)).det = 0 →
      ∀ᶠ y in 𝓝 0, (Matrix.of fun a b => fderiv ℂ h y (Pi.single (J b) 1) (I a)).det = 0) →
    Module.finrank ℂ (LinearMap.range (fderiv ℂ h 0).toLinearMap) < M →
    ∃ γ : ℂ → (Fin M → ℂ), AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧ deriv γ 0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 0, h (γ u) = h 0

def ConvergentSeriesInputs : Prop := WeierstrassDivision ∧ MonomialPreparation ∧ TaylorExpansionUniform ∧ CRf

def PigeonholeFinite : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : SeqOf α) (ι : Type) [Fintype ι]
    (F : ι → SeqOf α), Big T S → (∀ᶠ m in Hy, ∀ x ∈ S m, ∃ i, x ∈ F i m) →
    ∃ (i : ι) (S' : SeqOf α), IsSubsequenceOfSets S' S ∧ Big T S' ∧ IsSubsequenceOfSets S' (F i)

def PigeonholeCover : Prop :=
  ∀ (α : Type) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : SeqOf α) (η : ℝ), 0 < η →
    (∀ᶠ m in Hy, T m ^ η ≤ ((S m).card : ℝ)) →
    ∀ cov : ℕ → Finset (Finset α),
      (∀ᶠ m in Hy, ((cov m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ cov m, x ∈ B) →
      ∃ S' : SeqOf α, IsSubsequenceOfSets S' S ∧ Big T S' ∧ ∀ᶠ m in Hy, ∃ B ∈ cov m, S' m ⊆ B

theorem pigeonholeFinite_points (h : PigeonholeFinite) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T Hy atTop) (S : Seq N ℓ)
    (ι : Type) [Fintype ι] (F : ι → Seq N ℓ) (hS : Big T S)
    (hF : ∀ᶠ m in Hy, ∀ x ∈ S m, ∃ i, x ∈ F i m) :
    ∃ (i : ι) (S' : Seq N ℓ), IsSubsequenceOfSets S' S ∧ Big T S' ∧ IsSubsequenceOfSets S' (F i) :=
  h (X N ℓ) T hT S ι F hS hF

theorem pigeonholeCover_points (h : PigeonholeCover) (N ℓ : ℕ) (T : ℕ → ℝ) (hT : Tendsto T Hy atTop) (S : Seq N ℓ)
    (η : ℝ) (hη : 0 < η) (hS : ∀ᶠ m in Hy, T m ^ η ≤ ((S m).card : ℝ))
    (cov : ℕ → Finset (Finset (X N ℓ)))
    (hc : ∀ᶠ m in Hy, ((cov m).card : ℝ) ≤ T m ^ (η / 2) ∧ ∀ x ∈ S m, ∃ B ∈ cov m, x ∈ B) :
    ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S ∧ Big T S' ∧ ∀ᶠ m in Hy, ∃ B ∈ cov m, S' m ⊆ B :=
  h (X N ℓ) T hT S η hη hS cov hc

def F0a : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ) (Q : π.W N → Prop),
    Base T S → Adm T π S → (∀ᶠ w in 𝓝 (0 : π.W N), Q w) →
      EventuallyForAllInSeq S (fun m x => ∀ᶠ y in 𝓝 x, Q (π.arg m y))

def F0b : Prop := ∀ (ℓ : ℕ) (π'' π' π : Par ℓ), Ref π'' π' → Ref π' π → Ref π'' π

def F0c : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : Seq N ℓ) (π₁ π₂ : Par ℓ),
    ∃ π : Par ℓ, Ref π π₁ ∧ Ref π π₂ ∧ (Adm T π₁ S → Adm T π₂ S → Adm T π S)

def F0d : Prop :=
  ∀ (N ℓ : ℕ) (S : Seq N ℓ) (π' π : Par ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    Ref π' π → RepresentedByAnalyticGerm π S Φ f → ∃ Φ' : π'.W N → ℂ, RepresentedByAnalyticGerm π' S Φ' f

def F0e : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (s : ℕ) (π' π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    IsTower T S s π A P → Ref π' π → Adm T π' S →
      ∃ P' : Fin s → π'.W N → ℂ, IsTower T S s π' A P' ∧ ∀ᶠ m in Hy, TowerCommonZeros π' P' m = TowerCommonZeros π P m

def F0f : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S : Seq N ℓ) (π : Par ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ),
    Tendsto μ Hy (𝓝 0) →
      ∃ π' : Par ℓ, Ref π' π ∧ (∃ e : Fin k → Fin π'.r, ∀ m i, π'.lam m (e i) = μ m i) ∧
        (Adm T π S → Adm T π' S)

def F0g : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ) (k : ℕ)
    (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ), (∀ m i, c' m i ≠ 0) →
      ∃ π' : Par ℓ, Ref π' π ∧
        (∃ e : Fin k → Fin π'.p, ∀ i, π'.κ (e i) = κ' i ∧ ∀ m, π'.c m (e i) = c' m i) ∧
        (Adm T π S →
          (∀ C : ℝ, EventuallyForAllInSeq S (fun m x => ∀ i,
            ‖c' m i * ee (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) →
          Adm T π' S)

def F0h : Prop :=
  ∀ (ℓ : ℕ) (π : Par ℓ) (j : Fin π.p) (b : ℕ → ℂ), (∀ m, b m ≠ 0) → Tendsto b Hy (𝓝 0) →
    ∃ π' : Par ℓ, Ref π' π ∧ (∃ e : Fin π'.r, ∀ m, π'.lam m e = b m) ∧
      ∃ e' : Fin π'.p, π'.κ e' = π.κ j ∧ ∀ m, π'.c m e' = π.c m j / b m

def Par.divideParameters {ℓ : ℕ} (π : Par ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) Hy (𝓝 0)) : Par ℓ where
  r := π.r + π.p
  p := π.p
  lam := fun m => Fin.append (π.lam m) (b m)
  c := fun m j => π.c m j / b m j
  κ := π.κ
  c_ne := fun m j => div_ne_zero (π.c_ne m j) (hb m j)
  lam_tendsto := hlam

def DivideParametersRefinement : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ)
    (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0), Tendsto b Hy (𝓝 0) →
    (∀ᶠ m in Hy, ∀ j, ‖(b m j)⁻¹‖ ≤ T m) →
    ∃ hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) Hy (𝓝 0),
      Ref (π.divideParameters b hb hlam) π ∧ (Adm T π S → Adm T (π.divideParameters b hb hlam) S)

def F1a : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (f g : ℕ → X N ℓ → ℂ),
    InF T S f → InF T S g → InF T S (fun m x => f m x + g m x)

def F1b : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (f g : ℕ → X N ℓ → ℂ),
    InF T S f → InF T S g → InF T S (fun m x => f m x * g m x)

def F1c : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (a : ℕ → ℂ)
    (f : ℕ → X N ℓ → ℂ), InF T S f → InF T S (fun m x => a m * f m x)

def F1d : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (f : ℕ → X N ℓ → ℂ),
    Base T S → InF T S f → ∀ v : X N ℓ, InF T S (fun m x => fderiv ℂ (f m) x v)

def F1e : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ S : Seq N ℓ,
    InF T S (fun _ _ => 1) ∧ ∀ i : Fin N, InF T S (fun _ x => x.1 i)

def F1f : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ) (S S' : Seq N ℓ) (f : ℕ → X N ℓ → ℂ),
    IsSubsequenceOfSets S' S → InF T S f → InF T S' f

def TowerExtensionStep : Prop :=
  ConvergentSeriesInputs → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (f : ℕ → X N ℓ → ℂ),
    Big T S → Base T S → IsTower T S s π A P → InF T S f →
    EventuallyForAllInSeq S (fun m x => f m x = 0 ∧ ∃ᶠ y in 𝓝[TowerCommonZeros π P m] x, f m y ≠ 0) →
    ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S ∧ Big T S' ∧ (Wall T S' ∨ Tower T S' (s + 1))

def F2 : Prop :=
  ∀ (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (p : ℕ) (v : ℕ → Fin p → ℝ),
    ∃ s : ℕ → Fin p → ℝ, (∀ j, Tendsto (fun m => s m j) Hy atTop) ∧
      (∀ᶠ m in Hy, ∀ j, s m j ≤ Real.log (T m)) ∧
      ∀ γ : Fin p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * (v m j - s m j)|) Hy atTop

def TowGerm {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  s ≤ N ∧ ∀ j : Fin s, AnalyticAt ℂ (P j) 0 ∧ Dep A j (P j) ∧
    ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (ej N j))) =ᶠ[𝓝 0] fun _ => 0)

def F4span : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), TowGerm A P →
    ∃ (n : ℕ) (M : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
        ∃ (φ : Fin n → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
          (H : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
          (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ Dep A s (φ γ)) ∧ (∀ j, AnalyticAt ℂ (H j) 0) ∧
          Φ =ᶠ[𝓝 0] fun w => ∑ γ, φ γ w * M γ w + ∑ j, H j w * P j w

def TowerGermIntegrality : Prop :=
  ∀ (r p N s : ℕ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ), TowGerm A P →
    ∀ Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ, AnalyticAt ℂ Φ 0 →
      ∃ (d : ℕ) (c : Fin d → (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ),
        (∀ i, AnalyticAt ℂ (c i) 0 ∧ Dep A s (c i)) ∧
        ∀ᶠ w in 𝓝 0, (∀ j, P j w = 0) → Φ w ^ d + ∑ i, c i w * Φ w ^ (i : ℕ) = 0

def TowerNormStatement : Prop :=
  ConvergentSeriesInputs → ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) (Φ : π.W N → ℂ),
    Big T S → Base T S → IsTower T S s π A P → AnalyticAt ℂ Φ 0 → Dep A s Φ →
    EventuallyForAllInSeq S (fun m x => Φ (π.arg m x) = 0 ∧ ∃ᶠ y in 𝓝 x, Φ (π.arg m y) ≠ 0) →
    ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S ∧ Big T S' ∧ (Wall T S' ∨ Tower T S' (s + 1))

def TowerExtensionImplication : Prop := F2 → F4span → TowerGermIntegrality → TowerNormStatement → ConvergentSeriesInputs → TowerExtensionStep

def RelationAtPoint {N ℓ s : ℕ} (π : Par ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) (j : Fin s) : X N ℓ → ℂ :=
  fun y => P j (π.arg m y)

def coordinateDirection {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) : X N ℓ := (A.symm (ej N k), 0)

abbrev BaseCoordinateIndex (N s ℓ : ℕ) : Type := Fin (N - s) ⊕ Fin ℓ

def dirB {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) : BaseCoordinateIndex N s ℓ → X N ℓ :=
  Sum.elim (fun k => (A.symm (ej N (s + k)), 0)) (fun k => (0, ej ℓ k))

def baseCoordinates {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) : BaseCoordinateIndex N s ℓ → ℂ :=
  Sum.elim (fun k => A z.1 ⟨s + k.1, by have := k.isLt; omega⟩) (fun k => z.2 k)

def Jac {N ℓ s : ℕ} (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (m : ℕ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun j k : Fin s => fderiv ℂ (RelationAtPoint π P m j) y (coordinateDirection A k)).det

def JacobianDeterminantOperator {N ℓ s : ℕ} (π : Par ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (h : X N ℓ →ₗ[ℂ] ℂ) (m : ℕ) (i : BaseCoordinateIndex N s ℓ) (y : X N ℓ) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (h (b.elim (dirB A s i) fun k => coordinateDirection A k))
      fun j => fderiv ℂ (RelationAtPoint π P m j) y (b.elim (dirB A s i) fun k => coordinateDirection A k)).det

def TowerZeroSetContainsGraph : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → IsTower T S s π A P →
    EventuallyForAllInSeq S (fun m x => Jac π A P m x ≠ 0 ∧
      ∃ Ψ : (BaseCoordinateIndex N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ TowerCommonZeros π P m ∧ baseCoordinates A s (Ψ y) = baseCoordinates A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : BaseCoordinateIndex N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * Jac π A P m (Ψ y) =
            JacobianDeterminantOperator π A P h m i (Ψ y))

def DerivationOfLinearMem : Prop :=
  ∀ (N ℓ s : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → IsTower T S s π A P →
    ∀ (h : ℕ → X N ℓ →ₗ[ℂ] ℂ) (i : BaseCoordinateIndex N s ℓ), InF T S (fun m => JacobianDeterminantOperator π A P (h m) m i)

def ScaledCoordinatesIntegral {N ℓ k : ℕ} (T : ℕ → ℝ) (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∀ i, ∃ z : ℤ, ((T m : ℝ) : ℂ) * x.1 (J i) = (z : ℂ)

def L2 : Prop :=
  ConvergentSeriesInputs → ∀ (N ℓ s k : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ),
    Base T S → IsTower T S s π A P → 1 ≤ k → N - s + 1 ≤ k →
    ∀ J : Fin k → Fin N, Function.Injective J → EventuallyForAllInSeq S (ScaledCoordinatesIntegral T J) →
      ∃ D : ℕ, ∀ᶠ m in Hy, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
        ∀ x ∈ S m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0

def L3a : Prop :=
  ConvergentSeriesInputs → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    ℓ = 0 → Big T S → Base T S → IsTower T S N π A P → False

def L3b : Prop :=
  ConvergentSeriesInputs → ∀ (N ℓ : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ (S : Seq N ℓ) (π : Par ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin N → π.W N → ℂ),
    Big T S → Base T S → IsTower T S N π A P →
    ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S ∧ Big T S' ∧
      ∀ C : ℝ, ∀ᶠ m in Hy, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)

def TowerConstruction : Prop :=
  ∀ (N ℓ a ℓ₁ k : ℕ) (T : ℕ → ℝ), Tendsto T Hy atTop → ∀ S : Seq N ℓ, Big T S → Base T S →
    ∀ f : Fin a → ℕ → X N ℓ → ℂ, (∀ i, InF T S (f i)) → (∀ i, EventuallyForAllInSeq S (fun m x => f i m x = 0)) →
    ∀ h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ), ℓ₁ ≤ ℓ →
    ∀ J : Fin k → Fin N, Function.Injective J → EventuallyForAllInSeq S (ScaledCoordinatesIntegral T J) →
    ∃ S' : Seq N ℓ, IsSubsequenceOfSets S' S ∧ Big T S' ∧
      (Wall T S' ∨
       (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in Hy, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
          ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
       (0 < ℓ ∧ ℓ = ℓ₁ ∧ ∀ C : ℝ, ∀ᶠ m in Hy, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
          ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
       EventuallyForAllInSeq S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
                             ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
                               (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
       (1 ≤ k ∧ EventuallyForAllInSeq S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
          ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
            (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i)))

def TowerConstructionOfLemmas : Prop :=
  ConvergentSeriesInputs → PigeonholeFinite → PigeonholeCover → F0a → F0b → F0c → F0d → F0e → F0f → F0g → F0h →
    F1a → F1b → F1c → F1d → F1e → F1f → TowerExtensionStep → TowerZeroSetContainsGraph → DerivationOfLinearMem → L2 → L3a → L3b → TowerConstruction

theorem f1f_holds : F1f := by
  intro N ℓ T S S' f hs hf
  obtain ⟨π, Φ, hA, hΦ, γ, hγ, hOn⟩ := hf
  exact ⟨π, Φ, fun C => on_sub (hA C) hs, hΦ, γ, hγ, on_sub hOn hs⟩

theorem f0b_holds : F0b := by
  intro ℓ π'' π' π ⟨R₁, hR₁, hR₁0, h₁⟩ ⟨R₂, hR₂, hR₂0, h₂⟩
  refine ⟨R₂ ∘ R₁, ?_, by simp [hR₁0, hR₂0], ?_⟩
  · exact AnalyticAt.comp (by rw [hR₁0]; exact hR₂) hR₁
  · filter_upwards [h₁, h₂] with m hm₁ hm₂ E
    rw [hm₂ E, hm₁ E]
    rfl

end

end ZilberPinkModular.F
