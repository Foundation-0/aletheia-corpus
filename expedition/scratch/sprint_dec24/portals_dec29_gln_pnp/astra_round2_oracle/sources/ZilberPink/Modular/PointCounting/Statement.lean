import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.Modular.Tower.Defs
import ZilberPink.Modular.Tower.Statement
import ZilberPink.Modular.ConvergentSeries.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.GL

noncomputable section

open Filter Topology ZilberPinkModular.F

structure Dat where
  n : ℕ
  Gs : Finset (MvPolynomial (Fin n) ℂ)
  a : Fin n → Fin n
  Cm : Finset (Fin n)
  haa : ∀ i, a (a i) = a i
  hCm : ∀ i, a i ∈ Cm → i ∈ Cm

abbrev Ent (n : ℕ) : Type := Fin n × Fin 2 × Fin 2

abbrev IntMatrixTuple (n : ℕ) : Type := Fin n → Matrix (Fin 2) (Fin 2) ℤ

abbrev Chc (n : ℕ) : Type := ℕ → X n 0 → IntMatrixTuple n

def toC {n : ℕ} (g : IntMatrixTuple n) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => (g i).map (fun x : ℤ => (x : ℂ))

def toR {n : ℕ} (g : IntMatrixTuple n) : Fin n → Matrix (Fin 2) (Fin 2) ℝ :=
  fun i => (g i).map (fun x : ℤ => (x : ℝ))

def entM {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Ent n → ℂ :=
  fun e => G e.1 e.2.1 e.2.2

def complexEntries {n : ℕ} (g : IntMatrixTuple n) : Ent n → ℂ := entM (toC g)

def GoodPt (D : Dat) (T : ℝ) (N : Fin D.n → ℕ) (g : IntMatrixTuple D.n) (z : Fin D.n → ℂ) : Prop :=
  (∀ (i : Fin D.n) (r s : Fin 2), |((g i r s : ℤ) : ℝ)| ≤ T) ∧ (∀ i, (g i).det = (N i : ℤ)) ∧
    MemModularRelationSet D.Gs D.a D.Cm (toR g) z

def TT (T : ℕ → ℝ) : Prop := Tendsto T Hy atTop ∧ ∀ m, 1 ≤ T m

def Run (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n) : Prop :=
  EventuallyForAllInSeq S (fun m x => GoodPt D (T m) (N m) (g m x) x.1 ∧ ¬ Arc D.Gs D.a D.Cm x.1)

def ConstOn {n : ℕ} (S : Seq n 0) (g : Chc n) : Prop :=
  ∀ᶠ m in Hy, ∃ g₀ : IntMatrixTuple n, ∀ x ∈ S m, g m x = g₀

def HasEntryRelationOfDegreeLe {n : ℕ} (δ : ℕ) (S : Seq n 0) (g : Chc n) (J : Finset (Ent n)) : Prop :=
  ∀ᶠ m in Hy, ∃ G : MvPolynomial (Ent n) ℂ, G ≠ 0 ∧ G.vars ⊆ J ∧ G.totalDegree ≤ δ ∧
    ∀ x ∈ S m, MvPolynomial.eval (complexEntries (g m x)) G = 0

def HasEntryRelation {n : ℕ} (S : Seq n 0) (g : Chc n) (J : Finset (Ent n)) : Prop := ∃ δ : ℕ, HasEntryRelationOfDegreeLe δ S g J

def StateK {n : ℕ} (S : Seq n 0) (g : Chc n) (k : ℕ) : Prop :=
  ∃ δ : ℕ, 1 ≤ δ ∧ ∀ J : Finset (Ent n), J.card = k + 1 → HasEntryRelationOfDegreeLe δ S g J

def lcIn {n : ℕ} (j : Ent n) (G : MvPolynomial (Ent n) ℂ) : MvPolynomial (Ent n) ℂ :=
  ∑ μ ∈ G.support.filter (fun μ => μ j = G.degreeOf j),
    MvPolynomial.monomial (Finsupp.update μ j 0) (G.coeff μ)

def Start0 : Prop :=
  (∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n),
    TT T → Run D T N S g → Big T S → False) → ZilberPinkModular.PilaWilkieCount

def T0 (D : Dat) : Finset (Fin D.n) := Finset.univ.filter (fun i => D.a i = i ∧ i ∉ D.Cm)

def G1a : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ((N.divisors.card : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ε

def G1b : Prop :=
  PigeonholeFinite → ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n),
    TT T → Run D T N S g → Big T S →
    ∃ (S' : Seq D.n 0) (Ti : Finset (Fin D.n)), IsSubsequenceOfSets S' S ∧ Big T S' ∧ Ti ⊆ T0 D ∧
      EventuallyForAllInSeq S' (fun m x => ∀ i ∈ T0 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

def G1c : Prop :=
  ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (Ti : Finset (Fin D.n)), TT T → Run D T N S g → Ti ⊆ T0 D →
    EventuallyForAllInSeq S (fun m x => ∀ i ∈ T0 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti)) →
    EventuallyForAllInSeq S (fun m x => ∀ i : Fin D.n,
      (D.a i ∈ Ti → g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) ∧
      (D.a i ∉ Ti → ‖x.1 i‖ ≤ T m ^ 6))

def G1d : Prop :=
  PigeonholeFinite → PigeonholeCover → G1a → ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0)
    (g : Chc D.n) (I : Finset (Fin D.n)), TT T → Run D T N S g → Big T S →
    EventuallyForAllInSeq S (fun m x => ∀ i ∈ I, g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) →
    ∃ (S' : Seq D.n 0) (aa dd : ℕ → Fin D.n → ℤ), IsSubsequenceOfSets S' S ∧ Big T S' ∧
      EventuallyForAllInSeq S' (fun m x => ∀ i ∈ I, g m x i 0 0 = aa m i ∧ g m x i 1 1 = dd m i)

def Deep (D : Dat) (T : ℕ → ℝ) (S : Seq D.n 0) (g : Chc D.n) (I : Finset (Fin D.n))
    (aa dd : ℕ → Fin D.n → ℤ) : Prop :=
  (∀ i, i ∈ I ↔ D.a i ∈ I) ∧ Disjoint I D.Cm ∧
    EventuallyForAllInSeq S (fun m x => ∀ i : Fin D.n,
      (i ∈ I → g m x i 1 0 = 0 ∧ g m x i 0 0 = aa m i ∧ g m x i 1 1 = dd m i) ∧
      (i ∉ I → ‖x.1 i‖ ≤ T m ^ 6))

def locSet {n : ℕ} (T : ℕ → ℝ) (S : Seq n 0) : Set (Fin n → ℚ) :=
  {μ | ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in Hy, ∃ c : ℝ, ∀ x ∈ S m,
    |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η}

def Loc {n : ℕ} (T : ℕ → ℝ) (S : Seq n 0) : Submodule ℚ (Fin n → ℚ) where
  carrier := locSet T S
  zero_mem' := by
    intro η _
    refine ⟨0, Filter.Eventually.of_forall fun m => ⟨0, fun x _ => ?_⟩⟩
    simp
  add_mem' := by
    intro μ ν hμ hν η hη
    obtain ⟨C1, h1⟩ := hμ η hη
    obtain ⟨C2, h2⟩ := hν η hη
    refine ⟨C1 + C2, (h1.and h2).mono fun m hm => ?_⟩
    obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := hm
    refine ⟨c1 + c2, fun x hx => ?_⟩
    have e : ∑ j, (((μ + ν) j : ℚ) : ℝ) * (x.1 j).im =
        (∑ j, (μ j : ℝ) * (x.1 j).im) + ∑ j, (ν j : ℝ) * (x.1 j).im := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Rat.cast_add, add_mul]
    have a1 := abs_le.mp (hc1 x hx)
    have a2 := abs_le.mp (hc2 x hx)
    have e2 : (C1 + C2) * T m ^ η = C1 * T m ^ η + C2 * T m ^ η := by ring
    rw [e, abs_le, e2]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  smul_mem' := by
    intro q μ hμ η hη
    obtain ⟨C, h⟩ := hμ η hη
    refine ⟨|(q : ℝ)| * C, h.mono fun m hm => ?_⟩
    obtain ⟨c, hc⟩ := hm
    refine ⟨(q : ℝ) * c, fun x hx => ?_⟩
    have e : ∑ j, (((q • μ) j : ℚ) : ℝ) * (x.1 j).im = (q : ℝ) * ∑ j, (μ j : ℝ) * (x.1 j).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      ring
    rw [e, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)

def HasStableLocalForms {n : ℕ} (T : ℕ → ℝ) (S : Seq n 0) : Prop :=
  ∀ S' : Seq n 0, IsSubsequenceOfSets S' S → Big T S' → Loc T S' = Loc T S

def BigHasMaximalBigSubset : Prop :=
  ∀ (n : ℕ) (T : ℕ → ℝ) (S : Seq n 0), Big T S → ∃ S' : Seq n 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ HasStableLocalForms T S'

theorem hasStableLocalForms_of_big_subsequence {n : ℕ} {T : ℕ → ℝ} {S S' : Seq n 0} (h : HasStableLocalForms T S) (hs : IsSubsequenceOfSets S' S)
    (hb : Big T S') : HasStableLocalForms T S' :=
  fun S'' hs' hb' => (h S'' (fun m => (hs' m).trans (hs m)) hb').trans (h S' hs hb).symm

def MaximalHasLargeImaginaryPartSubset : Prop :=
  PigeonholeFinite → ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n),
    TT T → Run D T N S g → Big T S → HasStableLocalForms T S →
    ∃ S' : Seq D.n 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ ∀ j : Fin D.n,
      (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S → EventuallyForAllInSeq S' (fun m x => LogSquaredSeq T m < (x.1 j).im)

def ArcRel (D : Dat) (G : Fin D.n → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin D.n → ℂ) : Prop :=
  modularJTuple z ∈ ZeroSet D.Gs ∧ ∀ i : Fin D.n, 0 < (z i).im ∧ (G i).det ≠ 0 ∧
    G i 0 0 * z (D.a i) + G i 0 1 = z i * (G i 1 0 * z (D.a i) + G i 1 1) ∧
    (i ∈ D.Cm → G i 1 0 ≠ 0)

structure Frm (D : Dat) where
  Nt : ℕ
  ℓ : ℕ
  ℓ1 : ℕ
  na : ℕ
  emb : ℕ → X D.n 0 → X Nt ℓ
  gOf : ℕ → X Nt ℓ → Fin D.n → Matrix (Fin 2) (Fin 2) ℂ
  zeta : ℕ → X Nt ℓ → Fin D.n → ℂ
  f : Fin na → ℕ → X Nt ℓ → ℂ
  h : ℕ → X Nt ℓ →ₗ[ℂ] (Fin ℓ1 → ℂ)
  eg : Ent D.n → Fin Nt
  g0 : ℕ → Ent D.n → ℤ
  Mp : Fin ℓ → Fin D.n → ℚ

open Classical in
def Frm.FrameCoordinatePoints {D : Dat} (Fr : Frm D) (S : Seq D.n 0) : Seq Fr.Nt Fr.ℓ :=
  fun m => (S m).image (Fr.emb m)

open Classical in
def Frm.pull {D : Dat} (Fr : Frm D) (S : Seq D.n 0) (S' : Seq Fr.Nt Fr.ℓ) : Seq D.n 0 :=
  fun m => (S m).filter (fun x => Fr.emb m x ∈ S' m)

structure Frm.Spec {D : Dat} (Fr : Frm D) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0)
    (g : Chc D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) : Prop where
  inj : ∀ m, Set.InjOn (Fr.emb m) (S m : Set (X D.n 0))
  base : Base T (Fr.FrameCoordinatePoints S)
  gen_inF : ∀ i, InF T (Fr.FrameCoordinatePoints S) (Fr.f i)
  gen_zero : ∀ i, EventuallyForAllInSeq (Fr.FrameCoordinatePoints S) (fun m x => Fr.f i m x = 0)
  gen_poly : ∀ e, ∃ i, ∀ m x, Fr.f i m x = MvPolynomial.eval (entM (Fr.gOf m x)) (Pm e m)
  g_at : ∀ m, ∀ x ∈ S m, Fr.gOf m (Fr.emb m x) = toC (g m x)
  z_at : ∀ m, ∀ x ∈ S m, Fr.zeta m (Fr.emb m x) = x.1
  indexMap_injective : Function.Injective Fr.eg
  g_aff : ∀ m x (e : Ent D.n),
    entM (Fr.gOf m x) e = (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (Fr.eg e)
  zeta_aff : ∃ C : ℝ, ∀ᶠ m in Hy, ∃ (ζ0 : Fin D.n → ℂ) (Lz : X Fr.Nt Fr.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
    (∀ x, Fr.zeta m x = ζ0 + Lz x) ∧ ∀ x, ‖Lz x‖ ≤ T m ^ C * ‖x‖
  E_eq : ∀ m x, x.2 = fun i => ∑ j, ((Fr.Mp i j : ℚ) : ℂ) * Fr.zeta m x j
  ell_eq : Fr.ℓ + Module.finrank ℚ Λ = D.n
  Mp_indep : ∀ κ : Fin Fr.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • Fr.Mp i) ∉ Λ
  ℓ1_le : Fr.ℓ1 ≤ Fr.ℓ
  h_const : ∀ᶠ m in Hy, ∀ x ∈ Fr.FrameCoordinatePoints S m, ∀ x' ∈ Fr.FrameCoordinatePoints S m, Fr.h m x = Fr.h m x'
  h_bound : Fr.ℓ1 = Fr.ℓ → ∃ C : ℝ, ∀ᶠ m in Hy, ∀ x x' : X Fr.Nt Fr.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖Fr.h m x - Fr.h m x'‖)
  encode : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.FrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → ArcRel D (Fr.gOf m x) (Fr.zeta m x)
  rigid : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.FrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → Fr.gOf m x = Fr.gOf m x₀ → Fr.zeta m x = Fr.zeta m x₀ → x = x₀

def G3 : Prop :=
  PigeonholeFinite → PigeonholeCover → ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (I : Finset (Fin D.n)) (aa dd : ℕ → Fin D.n → ℤ),
    TT T → Run D T N S g → Big T S → Deep D T S g I aa dd →
    (∀ j : Fin D.n, (Pi.single j (1 : ℚ) : Fin D.n → ℚ) ∉ Loc T S →
      EventuallyForAllInSeq S (fun m x => LogSquaredSeq T m < (x.1 j).im)) →
    ∀ (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, EventuallyForAllInSeq S (fun m x => MvPolynomial.eval (complexEntries (g m x)) (Pm e m) = 0)) →
    ∃ (S' : Seq D.n 0) (Fr : Frm D), IsSubsequenceOfSets S' S ∧ Big T S' ∧ Fr.Spec T N S' g (Loc T S) Pm

def G3cell : Prop :=
  PigeonholeFinite → PigeonholeCover → ∀ (α : Type) (T : ℕ → ℝ), TT T → ∀ (S : SeqOf α) (k : ℕ)
    (φ : Fin k → ℕ → α → ℂ),
    (∀ i, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in Hy, ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C * T m ^ η) →
    Big T S → ∃ (S' : SeqOf α) (x0 : ℕ → α) (η' : ℝ), IsSubsequenceOfSets S' S ∧ Big T S' ∧ 0 < η' ∧
      (∀ᶠ m in Hy, x0 m ∈ S' m) ∧ ∀ i, EventuallyForAllInSeq S' (fun m x => ‖φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η'))

def G3q : Prop :=
  ∀ (N ℓ : ℕ) (T : ℕ → ℝ), TT T → ∀ S : Seq N ℓ, Base T S →
    ∀ (ζ0 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ),
      AnalyticOnNhd ℂ φ (Metric.ball 0 1) →
      ((κ' = 0 ∧ ∀ᶠ m in Hy, ‖ee (ζ0 m)‖ ≤ 1 / 2) ∨
        EventuallyForAllInSeq S (fun m x => LogSquaredSeq T m < (ζ0 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) →
      InF T S (fun m x => φ (ee (ζ0 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i)))

def G3lin : Prop :=
  ∀ (n ℓ : ℕ) (T : ℕ → ℝ), TT T → ∀ (ε : ℕ → Fin n → Fin ℓ → ℚ) (d0 : ℕ), 1 ≤ d0 →
    (∀ m i l, ∃ z : ℤ, (d0 : ℚ) * ε m i l = z) →
    ∀ C : ℝ, (∀ᶠ m in Hy, ∀ i l, |((ε m i l : ℚ) : ℝ)| ≤ C * T m) →
    ∃ (ℓ1 : ℕ) (I1 : Fin ℓ1 → Fin n) (ρ : ℕ → Fin n → Fin ℓ1 → ℚ), ℓ1 ≤ ℓ ∧
      (∀ᶠ m in Hy, ∀ i, ε m i = ∑ k, ρ m i k • ε m (I1 k)) ∧
      (ℓ1 = ℓ → ∃ C' : ℝ, ∀ᶠ m in Hy, ∀ E : Fin ℓ → ℂ,
        ‖E‖ ≤ T m ^ C' * ‖fun k => ∑ l, ((ε m (I1 k) l : ℚ) : ℂ) * E l‖)

def SubspaceBasisComplement : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℚ (Fin n → ℚ)),
    ∃ (s' ℓ : ℕ) (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
      (κ' : Fin n → Fin ℓ → ℚ),
      s' + ℓ = n ∧ LinearIndependent ℚ μ ∧ Submodule.span ℚ (Set.range μ) = Λ ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i) ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ Λ ↔ κ' j = 0) ∧
      (∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) ∧
      ∀ u : Fin s' → ℂ, Function.Injective fun τE : (Fin s' → ℂ) × (Fin ℓ → ℂ) =>
        fun j => ∑ i, ((κ j i : ℚ) : ℂ) * (u i + τE.1 i) + ∑ i, ((κ' j i : ℚ) : ℂ) * τE.2 i

def G3_of : Prop :=
  G3cell → G3q → G3lin → SubspaceBasisComplement → ZilberPinkModular.F.F1a → ZilberPinkModular.F.F1b → ZilberPinkModular.F.F1c → ZilberPinkModular.F.F1e → ZilberPinkModular.F.F1f → G3

def G3p : Prop :=
  ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (Fr : Frm D),
    TT T → Fr.Spec T N S g Λ Pm →
    (Big T S → Big T (Fr.FrameCoordinatePoints S)) ∧
    (∀ (k : ℕ) (J0e : Fin k → Ent D.n), EventuallyForAllInSeq (Fr.FrameCoordinatePoints S) (ScaledCoordinatesIntegral T (Fr.eg ∘ J0e))) ∧
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.FrameCoordinatePoints S) → Big T S' →
      IsSubsequenceOfSets (Fr.pull S S') S ∧ Big T (Fr.pull S S')

def G3w : Prop :=
  ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (Fr : Frm D),
    TT T → Fr.Spec T N S g Λ Pm → ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.FrameCoordinatePoints S) → Wall T S' →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (Fr.pull S S')

def L3u : Prop :=
  ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (Fr : Frm D),
    TT T → Fr.Spec T N S g Λ Pm → Fr.ℓ1 = Fr.ℓ → 0 < Fr.ℓ →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.FrameCoordinatePoints S) →
    (∀ C : ℝ, ∀ᶠ m in Hy, ∃ t0 : Fin Fr.Nt → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) →
      ∃ v : Fin D.n → ℚ, v ∉ Λ ∧ v ∈ Loc T (Fr.pull S S')

def L2u : Prop :=
  ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (Fr : Frm D),
    TT T → Fr.Spec T N S g Λ Pm → ∀ (k : ℕ) (J0e : Fin k → Ent D.n), Function.Injective J0e →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.FrameCoordinatePoints S) →
    (∃ Dg : ℕ, ∀ᶠ m in Hy, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (Fr.eg (J0e i))) G = 0) →
    HasEntryRelation (Fr.pull S S') g (Finset.univ.image J0e)

def G4 : Prop :=
  ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (Fr : Frm D),
    Fr.Spec T N S g Λ Pm →
    ∀ᶠ m in Hy, ∀ x ∈ S m, ∀ y : ℂ → X Fr.Nt Fr.ℓ, AnalyticAt ℂ y 0 → y 0 = Fr.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧ Fr.h m (y s) = Fr.h m (Fr.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Fr.zeta m (y s) = x.1) →
      (∀ e e' : Ent D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![entM (Fr.gOf m (y s)) e, entM (Fr.gOf m (y s)) e'] H = 0) →
      Arc D.Gs D.a D.Cm x.1

def G4b : Prop :=
  ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (Fr : Frm D),
    Fr.Spec T N S g Λ Pm →
    ∀ᶠ m in Hy, ∀ x ∈ S m, ∀ y : ℂ → X Fr.Nt Fr.ℓ, ContinuousAt y 0 → y 0 = Fr.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Fr.f i m (y s) = 0) ∧ Fr.h m (y s) = Fr.h m (Fr.emb m x) ∧
        Fr.gOf m (y s) = Fr.gOf m (Fr.emb m x) ∧ Fr.zeta m (y s) = Fr.zeta m (Fr.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = Fr.emb m x

theorem g4b_holds : G4b := by
  intro D T N S g Λ Pm Fr hF
  filter_upwards [hF.rigid] with m hm
  intro x hx y hy hy0 hev
  have hx' : Fr.emb m x ∈ Fr.FrameCoordinatePoints S m := by
    unfold Frm.FrameCoordinatePoints
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (Fr.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), hev] with s hs1 hs2
  exact hs1 hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2

def G5d : Prop :=
  ∀ (n : ℕ) (J0 : Finset (Ent n)) (δ : ℕ), 1 ≤ δ → ∀ G : Ent n → MvPolynomial (Ent n) ℂ,
    (∀ j, j ∉ J0 → G j ≠ 0 ∧ (G j).vars ⊆ insert j J0 ∧ (G j).totalDegree ≤ δ) →
    ∀ Ps : Finset (Ideal (MvPolynomial (Ent n) ℂ)),
      (∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ J0 → G j ∈ P) ∧
        ∀ F : MvPolynomial (Ent n) ℂ, F.vars ⊆ J0 → F ∈ P → F = 0) →
      Ps.card ≤ δ ^ (4 * n)

theorem g5d_of_common (hC : ZilberPinkModular.B.CommonPrimesBound) : G5d := by
  intro n J0 δ hδ G hG Ps hPs
  have hG' : ∀ j, j ∉ J0 → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑J0 : Set (Ent n))) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC (Ent n) J0 δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial (Ent n) ℂ))) ⊆ ZilberPinkModular.B.commonPrimes J0 G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [ZilberPinkModular.B.commonPrimes, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  have hc : Fintype.card (Ent n) = 4 * n := by
    simp only [Ent, Fintype.card_prod, Fintype.card_fin]
    ring
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial (Ent n) ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (ZilberPinkModular.B.commonPrimes J0 G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card (Ent n) - J0.card) := hcard
    _ ≤ δ ^ (4 * n) := Nat.pow_le_pow_right hδ (by rw [hc]; exact Nat.sub_le _ _)

def LeadingCoeffCondition {n : ℕ} (S : Seq n 0) (g : Chc n) (Pm : Ent n → ℕ → MvPolynomial (Ent n) ℂ)
    (J0 : Finset (Ent n)) : Prop :=
  ∀ j, j ∉ J0 → ∀ᶠ m in Hy, (Pm j m).vars ⊆ insert j J0 ∧
    ∀ x ∈ S m, MvPolynomial.eval (complexEntries (g m x)) (lcIn j (Pm j m)) ≠ 0

def Exit4 {N ℓ a ℓ₁ k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
      (fun i => (y u).1 (J i)) = fun i => x.1 (J i)

def Exit5 {N ℓ a ℓ₁ k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
    ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
      (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

def ConstantOnArc : Prop :=
  G4 → ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (Λ : Submodule ℚ (Fin D.n → ℚ)) (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (Fr : Frm D)
    (k : ℕ) (J0e : Fin k → Ent D.n),
    TT T → Run D T N S g → Fr.Spec T N S g Λ Pm → LeadingCoeffCondition S g Pm (Finset.univ.image J0e) →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.FrameCoordinatePoints S) → Big T S' →
      EventuallyForAllInSeq S' (Exit4 Fr.f Fr.h (Fr.eg ∘ J0e)) → False

def L1b : Prop :=
  G5d → G4 → PigeonholeFinite → ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0)
    (g : Chc D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (Fr : Frm D) (k : ℕ) (J0e : Fin k → Ent D.n)
    (δ : ℕ), 1 ≤ k → Function.Injective J0e → TT T → Run D T N S g → Fr.Spec T N S g Λ Pm →
    LeadingCoeffCondition S g Pm (Finset.univ.image J0e) → 1 ≤ δ → (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : Seq Fr.Nt Fr.ℓ, IsSubsequenceOfSets S' (Fr.FrameCoordinatePoints S) → Big T S' →
      EventuallyForAllInSeq S' (Exit5 Fr.f Fr.h (Fr.eg ∘ J0e)) →
      ∃ (S'' : Seq D.n 0) (g' : Chc D.n), IsSubsequenceOfSets S'' (Fr.pull S S') ∧ Big T S'' ∧
        Run D T N S'' g' ∧ ConstOn S'' g'

def L1c : Prop :=
  PigeonholeFinite → ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n)
    (k : ℕ) (J0 : Finset (Ent D.n)), TT T → Run D T N S g → Big T S → StateK S g k →
    J0.card = k →
    ∃ S' : Seq D.n 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ (HasEntryRelation S' g J0 ∨
      ∃ (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, EventuallyForAllInSeq S' (fun m x => MvPolynomial.eval (complexEntries (g m x)) (Pm e m) = 0)) ∧
        LeadingCoeffCondition S' g Pm J0)

def RelationOrConstantChoice : Prop :=
  ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n) (k : ℕ)
    (J0 : Finset (Ent D.n)), TT T → Run D T N S g → Big T S → StateK S g k → J0.card = k →
    ∃ S' : Seq D.n 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ 1 ≤ k ∧
      (HasEntryRelation S' g J0 ∨ ∃ g' : Chc D.n, Run D T N S' g' ∧ ConstOn S' g')

def RelationOrConstantChoiceOfTower : Prop :=
  ZilberPinkModular.F.TowerConstruction → G5d → PigeonholeFinite → PigeonholeCover → G1a → G1b → G1c → G1d → BigHasMaximalBigSubset → MaximalHasLargeImaginaryPartSubset → G3 → G3p →
    G3w → G4 → ConstantOnArc → L1b → L1c → L2u → L3u → RelationOrConstantChoice

theorem stateK_top {n : ℕ} (S : Seq n 0) (g : Chc n) : StateK S g (4 * n) := by
  refine ⟨1, le_rfl, fun J hJ => ?_⟩
  exfalso
  have h1 := Finset.card_le_univ J
  have h2 : Fintype.card (Ent n) = n * (2 * 2) := by simp [Ent, Fintype.card_prod, Fintype.card_fin]
  omega

def ConstState0 : Prop := ∀ (n : ℕ) (S : Seq n 0) (g : Chc n), ConstOn S g → StateK S g 0

theorem constState0_holds : ConstState0 := by
  intro n S g hc
  refine ⟨1, le_rfl, fun J hJ => ?_⟩
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (by simpa using hJ)
  filter_upwards [hc] with m hm
  obtain ⟨g₀, hg₀⟩ := hm
  refine ⟨MvPolynomial.X e - MvPolynomial.C (complexEntries g₀ e), ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => complexEntries g₀ e + 1)) h0
    simp at h1
  · intro i hi
    have h1 := MvPolynomial.vars_sub_subset _ hi
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h1
    exact h1
  · calc (MvPolynomial.X e - MvPolynomial.C (complexEntries g₀ e) : MvPolynomial (Ent n) ℂ).totalDegree
        ≤ max (MvPolynomial.X e : MvPolynomial (Ent n) ℂ).totalDegree
            (MvPolynomial.C (complexEntries g₀ e) : MvPolynomial (Ent n) ℂ).totalDegree :=
          MvPolynomial.totalDegree_sub _ _
      _ ≤ 1 := by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
  · intro x hx
    simp [hg₀ x hx]

def L4 : Prop :=
  RelationOrConstantChoice → ∀ (D : Dat) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0) (g : Chc D.n),
    TT T → Run D T N S g → Big T S → False

def PointCountOfTower : Prop :=
  ZilberPinkModular.F.TowerConstruction → G5d → PigeonholeFinite → PigeonholeCover → Start0 → G1a → G1b → G1c → G1d → BigHasMaximalBigSubset → MaximalHasLargeImaginaryPartSubset → G3 →
    G3p → G3w → G4 → ConstantOnArc → L1b → L1c → L2u → L3u → RelationOrConstantChoiceOfTower → L4 → ZilberPinkModular.PilaWilkieCount

theorem wire_pointCountingAssembly_holds : ZilberPinkModular.GL.PointCountOfTower := by
  intro tw g5 pf pc st g1a g1b g1c g1d n1 n3 g3 g3p g3w g4 l1a l1b l1c l2u l3u li l4
  exact st (l4 (li tw g5 pf pc g1a g1b g1c g1d n1 n3 g3 g3p g3w g4 l1a l1b l1c l2u l3u))

end

end ZilberPinkModular.GL
