import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.Modular.Tower.Defs
import ZilberPink.Modular.Tower.Statement
import ZilberPink.Modular.ConvergentSeries.Statement
import ZilberPink.Modular.PointCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusCount

noncomputable section

open Filter Topology ZilberPinkModular.F

def cZ {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure Model where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [deq : DecidableEq ι]
  L : Type
  Rl : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  Gd : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] Model.fin Model.deq

structure Model.Ok (M : Model) : Prop where
  R_deg : ∀ (l : M.L) (m : ℕ) (ζ : Fin M.K → ℂ), (M.R l m ζ).totalDegree ≤ 1
  R_zero : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.Rl m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.Gd m d ζ → M.Gd m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (cZ d') (M.R l m ζ) = 0) → M.Gd m d' ζ

def HasModelAnalyticArc (M : Model) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ (d : ℂ → M.ι → ℂ) (ζ : ℂ → Fin M.K → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧ ζ 0 = p ∧
    ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), M.Rl m (d s) (ζ s)) ∧
    ∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

abbrev Chc (M : Model) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

def Run (M : Model) (S : Seq M.K 0) (g : Chc M) : Prop :=
  EventuallyForAllInSeq S (fun m x => M.Gd m (g m x) x.1 ∧ ¬ HasModelAnalyticArc M m x.1)

def ConstOn {M : Model} (S : Seq M.K 0) (g : Chc M) : Prop :=
  ∀ᶠ m in Hy, ∃ g₀ : M.ι → ℤ, ∀ x ∈ S m, g m x = g₀

def HasRelationOfDegreeLe {M : Model} (δ : ℕ) (S : Seq M.K 0) (g : Chc M) (J : Finset M.ι) : Prop :=
  ∀ᶠ m in Hy, ∃ G : MvPolynomial M.ι ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (cZ (g m x)) G = 0

def HasBoundedDegreeRelation {M : Model} (S : Seq M.K 0) (g : Chc M) (J : Finset M.ι) : Prop :=
  ∃ δ : ℕ, HasRelationOfDegreeLe δ S g J

def StateK {M : Model} (S : Seq M.K 0) (g : Chc M) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset M.ι, J.card = k + 1 → HasRelationOfDegreeLe δ S g J

def lcIn {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

theorem lcIn_ent {n : ℕ} (j : ZilberPinkModular.GL.Ent n) (G : MvPolynomial (ZilberPinkModular.GL.Ent n) ℂ) :
    ZilberPinkModular.GL.lcIn j G = lcIn j G := rfl

def ModelLeadingCoeffCondition {M : Model} (S : Seq M.K 0) (g : Chc M) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ)
    (J0 : Finset M.ι) : Prop :=
  ∀ j, j ∉ J0 → ∀ᶠ m in Hy, (Pm j m).vars ⊆ insert j J0 ∧
    ∀ x ∈ S m, MvPolynomial.eval (cZ (g m x)) (lcIn j (Pm j m)) ≠ 0

structure Frm (M : Model) where
  Nt : ℕ
  ℓ : ℕ
  ℓ1 : ℕ
  na : ℕ
  emb : ℕ → X M.K 0 → X Nt ℓ
  gOf : ℕ → X Nt ℓ → M.ι → ℂ
  zeta : ℕ → X Nt ℓ → Fin M.K → ℂ
  f : Fin na → ℕ → X Nt ℓ → ℂ
  h : ℕ → X Nt ℓ →ₗ[ℂ] (Fin ℓ1 → ℂ)
  eg : M.ι → Fin Nt
  g0 : ℕ → M.ι → ℤ
  Mp : Fin ℓ → Fin M.K → ℚ

open Classical in
def Frm.ModelFrameCoordinatePoints {M : Model} (Fr : Frm M) (S : Seq M.K 0) : Seq Fr.Nt Fr.ℓ :=
  fun m => (S m).image (Fr.emb m)

open Classical in
def Frm.pull {M : Model} (Fr : Frm M) (S : Seq M.K 0) (S' : Seq Fr.Nt Fr.ℓ) : Seq M.K 0 :=
  fun m => (S m).filter (fun x => Fr.emb m x ∈ S' m)

structure Frm.Spec {M : Model} (Fr : Frm M) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (Fr.emb m) (S m : Set (X M.K 0))
  base : Base T (Fr.ModelFrameCoordinatePoints S)
  gen_inF : ∀ i, InF T (Fr.ModelFrameCoordinatePoints S) (Fr.f i)
  gen_zero : ∀ i, EventuallyForAllInSeq (Fr.ModelFrameCoordinatePoints S) (fun m x => Fr.f i m x = 0)
  gen_poly : ∀ e, ∃ i, ∀ m x, Fr.f i m x = MvPolynomial.eval (Fr.gOf m x) (Pm e m)
  g_at : ∀ m, ∀ x ∈ S m, Fr.gOf m (Fr.emb m x) = cZ (g m x)
  z_at : ∀ m, ∀ x ∈ S m, Fr.zeta m (Fr.emb m x) = x.1
  indexMap_injective : Function.Injective Fr.eg
  g_aff : ∀ m x (e : M.ι), Fr.gOf m x e = (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (Fr.eg e)
  zeta_aff : ∃ C : ℝ, ∀ᶠ m in Hy, ∃ (ζ0 : Fin M.K → ℂ) (Lz : X Fr.Nt Fr.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, Fr.zeta m x = ζ0 + Lz x) ∧ ∀ x, ‖Lz x‖ ≤ T m ^ C * ‖x‖
  E_eq : ∀ m x, x.2 = fun i => ∑ j, ((Fr.Mp i j : ℚ) : ℂ) * Fr.zeta m x j
  ell_eq : Fr.ℓ + Module.finrank ℚ Λ = M.K
  Mp_indep : ∀ κ : Fin Fr.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • Fr.Mp i) ∉ Λ
  ℓ1_le : Fr.ℓ1 ≤ Fr.ℓ
  h_const : ∀ᶠ m in Hy, ∀ x ∈ Fr.ModelFrameCoordinatePoints S m, ∀ x' ∈ Fr.ModelFrameCoordinatePoints S m, Fr.h m x = Fr.h m x'
  h_bound : Fr.ℓ1 = Fr.ℓ → ∃ C : ℝ, ∀ᶠ m in Hy, ∀ x x' : X Fr.Nt Fr.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖Fr.h m x - Fr.h m x'‖)
  encode : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.ModelFrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → M.Rl m (Fr.gOf m x) (Fr.zeta m x)
  rigid : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.ModelFrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → Fr.gOf m x = Fr.gOf m x₀ → Fr.zeta m x = Fr.zeta m x₀ → x = x₀

def ModelFrameStatement (M : Model) (T : ℕ → ℝ) : Prop :=
  ∀ (S : Seq M.K 0) (g : Chc M), ZilberPinkModular.GL.TT T → Run M S g → Big T S → ZilberPinkModular.GL.HasStableLocalForms T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, EventuallyForAllInSeq S (fun m x => MvPolynomial.eval (cZ (g m x)) (Pm e m) = 0)) →
    ∃ (S' : Seq M.K 0) (Fr : Frm M), IsSubsequenceOfSets S' S ∧ Big T S' ∧ Fr.Spec T S' g (ZilberPinkModular.GL.Loc T S) Pm

def G3p : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M),
    ZilberPinkModular.GL.TT T → Fr.Spec T S g Λ Pm →
    (Big T S → Big T (Fr.ModelFrameCoordinatePoints S)) ∧
    (∀ (k : ℕ) (J0e : Fin k → M.ι), EventuallyForAllInSeq (Fr.ModelFrameCoordinatePoints S) (ScaledCoordinatesIntegral T (Fr.eg ∘ J0e))) ∧
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) → Big T S' →
      IsSubsequenceOfSets (Fr.pull S S') S ∧ Big T (Fr.pull S S')

def G3w : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M),
    ZilberPinkModular.GL.TT T → Fr.Spec T S g Λ Pm → ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) → Wall T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ZilberPinkModular.GL.Loc T (Fr.pull S S')

def L3u : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M),
    ZilberPinkModular.GL.TT T → Fr.Spec T S g Λ Pm → Fr.ℓ1 = Fr.ℓ → 0 < Fr.ℓ →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) →
    (∀ C : ℝ, ∀ᶠ m in Hy, ∃ t0 : Fin Fr.Nt → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ZilberPinkModular.GL.Loc T (Fr.pull S S')

def L2u : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M),
    ZilberPinkModular.GL.TT T → Fr.Spec T S g Λ Pm → ∀ (k : ℕ) (J0e : Fin k → M.ι), Function.Injective J0e →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) →
    (∃ Dg : ℕ, ∀ᶠ m in Hy, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (Fr.eg (J0e i))) G = 0) →
    HasBoundedDegreeRelation (Fr.pull S S') g (Finset.univ.image J0e)

def G4 : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M), Fr.Spec T S g Λ Pm →
    ∀ᶠ m in Hy, ∀ x ∈ S m, ∀ y : ℂ → X Fr.Nt Fr.ℓ, AnalyticAt ℂ y 0 → y 0 = Fr.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧ Fr.h m (y s) = Fr.h m (Fr.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Fr.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![Fr.gOf m (y s) e, Fr.gOf m (y s) e'] H = 0) →
      HasModelAnalyticArc M m x.1

def ModelConstantOnArc : Prop :=
  G4 → ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M) (k : ℕ) (J0e : Fin k → M.ι),
    ZilberPinkModular.GL.TT T → Run M S g → Fr.Spec T S g Λ Pm → ModelLeadingCoeffCondition S g Pm (Finset.univ.image J0e) →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) → Big T S' →
      EventuallyForAllInSeq S' (ZilberPinkModular.GL.Exit4 Fr.f Fr.h (Fr.eg ∘ J0e)) → False

def L1b : Prop :=
  ZilberPinkModular.B.CommonPrimesBound → G4 → PigeonholeFinite → ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Fr : Frm M) (k : ℕ)
    (J0e : Fin k → M.ι) (δ : ℕ), M.Ok → 1 ≤ k → Function.Injective J0e → ZilberPinkModular.GL.TT T →
    Run M S g → Fr.Spec T S g Λ Pm → ModelLeadingCoeffCondition S g Pm (Finset.univ.image J0e) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.ModelFrameCoordinatePoints S) → Big T S' →
      EventuallyForAllInSeq S' (ZilberPinkModular.GL.Exit5 Fr.f Fr.h (Fr.eg ∘ J0e)) →
      ∃ (S'' : Seq M.K 0) (g' : Chc M), IsSubsequenceOfSets S'' (Fr.pull S S') ∧ Big T S'' ∧
        Run M S'' g' ∧ ConstOn S'' g'

def L1c : Prop :=
  PigeonholeFinite → ∀ (M : Model) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M) (k : ℕ) (J0 : Finset M.ι),
    ZilberPinkModular.GL.TT T → Run M S g → Big T S → StateK S g k → J0.card = k →
    ∃ S' : Seq M.K 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ (HasBoundedDegreeRelation S' g J0 ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, EventuallyForAllInSeq S' (fun m x => MvPolynomial.eval (cZ (g m x)) (Pm e m) = 0)) ∧
        ModelLeadingCoeffCondition S' g Pm J0)

def RelationOrConstantChoice (M : Model) (T : ℕ → ℝ) : Prop :=
  ∀ (S : Seq M.K 0) (g : Chc M) (k : ℕ) (J0 : Finset M.ι), ZilberPinkModular.GL.TT T → Run M S g → Big T S →
    StateK S g k → J0.card = k →
    ∃ S' : Seq M.K 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ 1 ≤ k ∧
      (HasBoundedDegreeRelation S' g J0 ∨ ∃ g' : Chc M, Run M S' g' ∧ ConstOn S' g')

def RelationOrConstantChoiceOfTower : Prop :=
  ZilberPinkModular.F.TowerConstruction → ZilberPinkModular.B.CommonPrimesBound → PigeonholeFinite → PigeonholeCover → ZilberPinkModular.GL.BigHasMaximalBigSubset → G3p → G3w → G4 → ModelConstantOnArc → L1b →
    L1c → L2u → L3u → ∀ (M : Model) (T : ℕ → ℝ), M.Ok → ModelFrameStatement M T → RelationOrConstantChoice M T

theorem stateK_top {M : Model} (S : Seq M.K 0) (g : Chc M) : StateK S g (Fintype.card M.ι) := by
  refine ⟨1, le_rfl, fun J hJ => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  omega

theorem constState0 {M : Model} (S : Seq M.K 0) (g : Chc M) (hc : ConstOn S g) :
    StateK S g 0 := by
  refine ⟨1, le_rfl, fun J hJ => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using hJ)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (cZ g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => cZ g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (cZ g₀ e) : MvPolynomial M.ι ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial M.ι ℂ).totalDegree
            (MvPolynomial.C (cZ g₀ e) : MvPolynomial M.ι ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def L4 : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ), RelationOrConstantChoice M T → ∀ (S : Seq M.K 0) (g : Chc M),
    ZilberPinkModular.GL.TT T → Run M S g → Big T S → False

def AbstractDescent₂ : Prop :=
  ∀ (M : Model) (T : ℕ → ℝ), M.Ok → ZilberPinkModular.F.TowerConstruction → ZilberPinkModular.B.CommonPrimesBound → PigeonholeFinite → PigeonholeCover → ModelFrameStatement M T →
    ∀ (S : Seq M.K 0) (g : Chc M), ZilberPinkModular.GL.TT T → Run M S g → Big T S → False

theorem DescentImplication (n1 : ZilberPinkModular.GL.BigHasMaximalBigSubset) (g3p : G3p) (g3w : G3w) (g4 : G4) (l1a : ModelConstantOnArc) (l1b : L1b)
    (l1c : L1c) (l2u : L2u) (l3u : L3u) (li : RelationOrConstantChoiceOfTower) (l4 : L4) : AbstractDescent₂ := by
  intro M T hM tw com pf pc fr S g hT hR hB
  exact l4 M T (li tw com pf pc n1 g3p g3w g4 l1a l1b l1c l2u l3u M T hM fr) S g hT hR hB

abbrev Kap (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev Dta (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

def un {n k : ℕ} (ζ : Kap n k → ℂ) : Kap n k → ℂ :=
  Sum.elim (fun i => ZilberPinkModular.modularJComplex (ζ (Sum.inl i))) (fun j => ee (ζ (Sum.inr j)))

def gE {c c' : ℕ} (d : Dta c c' → ℂ) (e : Fin c) (r s : Fin 2) : ℂ := d (Sum.inl (e, r, s))

def RlG {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : Dta c c' → ℂ) (ζ : Kap n k → ℂ) : Prop :=
  (∀ F ∈ Gs, MvPolynomial.eval (un ζ) F = 0) ∧ (∀ i : Fin n, 0 < (ζ (Sum.inl i)).im) ∧
    (∀ e : Fin c, gE d e 0 0 * gE d e 1 1 - gE d e 0 1 * gE d e 1 0 ≠ 0 ∧
      gE d e 0 0 * ζ (Sum.inl (pr e).1) + gE d e 0 1 =
        ζ (Sum.inl (pr e).2) * (gE d e 1 0 * ζ (Sum.inl (pr e).1) + gE d e 1 1) ∧
      ((pr e).1 = (pr e).2 → gE d e 1 0 ≠ 0)) ∧
    ∀ l : Fin c', ∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j) = d (Sum.inr l)

def GdG {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d : Dta c c' → ℤ) (ζ : Kap n k → ℂ) : Prop :=
  RlG pr Gs a (cZ d) ζ ∧ (∀ e, |((d e : ℤ) : ℝ)| ≤ T) ∧ (∀ v, ‖ζ v‖ ≤ T) ∧
    (∀ v, |(ζ v).re| ≤ 1) ∧ ∀ i : Fin n, 1 / 2 ≤ (ζ (Sum.inl i)).im

def HasModularTorusAnalyticArc {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (p : Kap n k → ℂ) : Prop :=
  ∃ (d : ℂ → Dta c c' → ℂ) (ζ : ℂ → Kap n k → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
    ζ 0 = p ∧ ¬ (∀ᶠ s in 𝓝 (0 : ℂ), ζ s = p) ∧ (∀ᶠ s in 𝓝 (0 : ℂ), RlG pr Gs a (d s) (ζ s)) ∧
    ∀ e e' : Dta c c', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![d s e, d s e'] H = 0

def PWg : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ))
    (ε : ℝ), 0 < ε → ∃ c0 : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (a : Fin c' → Fin k → ℤ)
      (Sg : Finset (Kap n k → ℂ)), (∀ ζ ∈ Sg, ∃ d : Dta c c' → ℤ, GdG pr Gs T a d ζ) →
      c0 * T ^ ε < (Sg.card : ℝ) → ∃ p ∈ Sg, HasModularTorusAnalyticArc pr Gs a p

def zOf {n k : ℕ} (x : Fin (n + k) → ℂ) : Kap n k → ℂ := fun v => x (finSumFinEquiv v)

def ModularTorusRelations {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ)
    (ζ : Kap n k → ℂ) : Fin c ⊕ Fin c' → MvPolynomial (Dta c c') ℂ :=
  Sum.elim
    (fun e => MvPolynomial.X (Sum.inl (e, 0, 0) : Dta c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
      MvPolynomial.X (Sum.inl (e, 0, 1) : Dta c c') - MvPolynomial.C (ζ (Sum.inl (pr e).2)) *
        (MvPolynomial.X (Sum.inl (e, 1, 0) : Dta c c') * MvPolynomial.C (ζ (Sum.inl (pr e).1)) +
          MvPolynomial.X (Sum.inl (e, 1, 1) : Dta c c')))
    (fun l => MvPolynomial.C (∑ j, ((a l j : ℤ) : ℂ) * ζ (Sum.inr j)) -
      MvPolynomial.X (Sum.inr l : Dta c c'))

def modelG {n k c c' : ℕ} (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) : Model where
  K := n + k
  ι := Dta c c'
  L := Fin c ⊕ Fin c'
  Rl m d x := RlG pr Gs (a m) d (zOf x)
  Gd m d x := GdG pr Gs (T m) (a m) d (zOf x)
  R l m x := ModularTorusRelations pr (a m) (zOf x) l

def RelationsDegreeLeOne : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (a : Fin c' → Fin k → ℤ) (ζ : Kap n k → ℂ)
    (l : Fin c ⊕ Fin c'), (ModularTorusRelations pr a ζ l).totalDegree ≤ 1

def RelationsVanish : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ))
    (a : Fin c' → Fin k → ℤ) (d : Dta c c' → ℂ) (ζ : Kap n k → ℂ), RlG pr Gs a d ζ →
    ∀ l, MvPolynomial.eval d (ModularTorusRelations pr a ζ l) = 0

def GoodDatumExchange : Prop :=
  ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ))
    (T : ℝ) (a : Fin c' → Fin k → ℤ) (d d' : Dta c c' → ℤ) (ζ ζ' : Kap n k → ℂ),
    GdG pr Gs T a d ζ → GdG pr Gs T a d' ζ' → (∀ l, MvPolynomial.eval (cZ d') (ModularTorusRelations pr a ζ l) = 0) →
    GdG pr Gs T a d' ζ

theorem modelG_isModel (h1 : RelationsDegreeLeOne) (h2 : RelationsVanish) (h3 : GoodDatumExchange) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : (modelG pr Gs T a).Ok :=
  ⟨fun l m x => h1 n k c c' pr (a m) (zOf x) l,
    fun m d x hR l => h2 n k c c' pr Gs (a m) d (zOf x) hR l,
    fun m d d' x x' h h' hr => h3 n k c c' pr Gs (T m) (a m) d d' (zOf x) (zOf x') h h' hr⟩

def StartG : Prop :=
  (∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : Seq (n + k) 0) (g : Chc (modelG pr Gs T a)),
    ZilberPinkModular.GL.TT T → Run (modelG pr Gs T a) S g → Big T S → False) → PWg

def MaximalHasSignedLargeImaginaryPart : Prop :=
  PigeonholeFinite → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ))
    (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ) (S : Seq (n + k) 0) (g : Chc (modelG pr Gs T a)),
    ZilberPinkModular.GL.TT T → Run (modelG pr Gs T a) S g → Big T S → ZilberPinkModular.GL.HasStableLocalForms T S →
    ∃ (S' : Seq (n + k) 0) (σ : Fin (n + k) → ℝ), IsSubsequenceOfSets S' S ∧ Big T S' ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ (∀ i : Fin n, σ (Fin.castAdd k i) = 1) ∧
      ∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ ZilberPinkModular.GL.Loc T S →
        EventuallyForAllInSeq S' (fun m x => LogSquaredSeq T m < σ j * (x.1 j).im)

def Frm.FrameLinearRelation {M : Model} (Fr : Frm M) (T : ℕ → ℝ) : Prop :=
  ∃ (hl : Fr.ℓ1 = Fr.ℓ) (sI : Fin Fr.ℓ → Fin Fr.Nt), ∀ (m : ℕ) (x : X Fr.Nt Fr.ℓ) (l : Fin Fr.ℓ),
    Fr.h m x (Fin.cast hl.symm l) = x.2 l - ((T m : ℝ) : ℂ) * x.1 (sI l)

def G3g : Prop :=
  PigeonholeFinite → PigeonholeCover → ∀ (n k c c' : ℕ) (pr : Fin c → Fin n × Fin n)
    (Gs : Finset (MvPolynomial (Kap n k) ℂ)) (T : ℕ → ℝ) (a : ℕ → Fin c' → Fin k → ℤ)
    (S : Seq (n + k) 0) (g : Chc (modelG pr Gs T a)) (σ : Fin (n + k) → ℝ),
    ZilberPinkModular.GL.TT T → Run (modelG pr Gs T a) S g → Big T S →
    (∀ j, σ j = 1 ∨ σ j = -1) → (∀ i : Fin n, σ (Fin.castAdd k i) = 1) →
    (∀ j : Fin (n + k), (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) ∉ ZilberPinkModular.GL.Loc T S →
      EventuallyForAllInSeq S (fun m x => LogSquaredSeq T m < σ j * (x.1 j).im)) →
    ∀ (Pm : Dta c c' → ℕ → MvPolynomial (Dta c c') ℂ) (δ : ℕ),
      (∀ e m, (Pm e m).totalDegree ≤ δ) →
      (∀ e, EventuallyForAllInSeq S (fun m x => MvPolynomial.eval (cZ (g m x)) (Pm e m) = 0)) →
      ∃ (S' : Seq (n + k) 0) (Fr : Frm (modelG pr Gs T a)), IsSubsequenceOfSets S' S ∧ Big T S' ∧
        Fr.Spec T S' g (ZilberPinkModular.GL.Loc T S) Pm ∧ Fr.FrameLinearRelation T

def G3g_of : Prop :=
  ZilberPinkModular.GL.G3cell → ZilberPinkModular.GL.G3q → ZilberPinkModular.GL.SubspaceBasisComplement → ZilberPinkModular.F.F1a → ZilberPinkModular.F.F1b → ZilberPinkModular.F.F1c → ZilberPinkModular.F.F1e →
    ZilberPinkModular.F.F1f → G3g

theorem frameG_of (n3 : MaximalHasSignedLargeImaginaryPart) (g3 : G3g) (pf : PigeonholeFinite) (pc : PigeonholeCover) {n k c c' : ℕ}
    (pr : Fin c → Fin n × Fin n) (Gs : Finset (MvPolynomial (Kap n k) ℂ)) (T : ℕ → ℝ)
    (a : ℕ → Fin c' → Fin k → ℤ) : ModelFrameStatement (modelG pr Gs T a) T := by
  intro S g hT hR hB hM Pm δ hdeg hvan
  obtain ⟨S1, σ, hs1, hB1, hσ, hσz, hL⟩ := n3 pf n k c c' pr Gs T a S g hT hR hB hM
  have hEq : ZilberPinkModular.GL.Loc T S1 = ZilberPinkModular.GL.Loc T S := hM S1 hs1 hB1
  obtain ⟨S2, Fr, hs2, hB2, hF, -⟩ := g3 pf pc n k c c' pr Gs T a S1 g σ hT (on_sub hR hs1) hB1
    hσ hσz (fun j hj => hL j (by rwa [hEq] at hj)) Pm δ hdeg (fun e => on_sub (hvan e) hs1)
  refine ⟨S2, Fr, fun m => (hs2 m).trans (hs1 m), hB2, ?_⟩
  rw [← hEq]
  exact hF

theorem pilaWilkie_modularTorus_count_of_descent (tw : ZilberPinkModular.F.TowerConstruction) (com : ZilberPinkModular.B.CommonPrimesBound) (pf : PigeonholeFinite) (pc : PigeonholeCover) (desc : AbstractDescent₂)
    (st : StartG) (h1 : RelationsDegreeLeOne) (h2 : RelationsVanish) (h3 : GoodDatumExchange) (n3 : MaximalHasSignedLargeImaginaryPart) (g3 : G3g) : PWg :=
  st fun _ _ _ _ pr Gs T a S g hT hR hB =>
    desc (modelG pr Gs T a) T (modelG_isModel h1 h2 h3 pr Gs T a) tw com pf pc
      (frameG_of n3 g3 pf pc pr Gs T a) S g hT hR hB

def PilaWilkieModularTorusOfDescent : Prop :=
  ZilberPinkModular.F.TowerConstruction → ZilberPinkModular.B.CommonPrimesBound → PigeonholeFinite → PigeonholeCover → ZilberPinkModular.GL.BigHasMaximalBigSubset → G3p → G3w → G4 → ModelConstantOnArc → L1b →
    L1c → L2u → L3u → RelationOrConstantChoiceOfTower → L4 → StartG → RelationsDegreeLeOne → RelationsVanish → GoodDatumExchange → MaximalHasSignedLargeImaginaryPart → G3g → PWg

theorem wire_modularTorusCountingAssembly_holds : PilaWilkieModularTorusOfDescent := by
  intro tw com pf pc n1 g3p g3w g4 l1a l1b l1c l2u l3u li l4 st h1 h2 h3 n3 g3
  exact pilaWilkie_modularTorus_count_of_descent tw com pf pc (DescentImplication n1 g3p g3w g4 l1a l1b l1c l2u l3u li l4) st h1 h2 h3 n3 g3

end

end ZilberPinkModular.MixedModularTorusCount
