import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational
import AbcConjecture.NumberFields.Effective.PolynomialLifts.Sites
import AbcConjecture.NumberFields.Effective.PolynomialLifts.AllSizes
import AbcConjecture.NumberFields.Effective.PolynomialLifts.Statement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcFoundations.JetTheory.Double (node lab)
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope)
open AbcNumberFields.E.LiftsP (FromLevels)

def linearOrder (n : ℕ) : ℕ := 84 * n + 94 + mW 2000 n

def LinearLifts : Prop := ∀ {A : Arith} (d : Degree A), d.HeightLaws 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (linearOrder n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  LiftsT.LiftsAt d (fun p _ _ _ 𝒥 => WittJets.HasExact (p := p) 𝒥) n 10 2 (linearOrder n) (linearOrder n * 530) J t

def halves (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def share {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def total (t : ℝ) : ℝ≥0 := 2 + halves t / 2
def lineDegree (η l : ℝ) : ℝ := lo η l * (hi η l - lo η l)
def lineNorm (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * wd η)
def normLoss (t η l ν e r : ℝ) : ℝ := lineDegree η l / (ν - 1) + 4 * e + halves t * e ^ 2 / ν + r * (halves t + 2)
def unitErr (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure Room (p n : ℕ) (t η l : ℝ) : Prop where
  par : JetTheory.Par p η l
  width : η = t⁻¹ ^ 2
  big : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def LineFamily (V : ResData p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop := ∀ σ, nrm (q σ) = ν ∧ (q σ).mean = 0 ∧
  ∀ g, g = hZ p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * lineDegree η l ≤ nrm g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def line {W : ResData p} {n : ℕ} {l η : ℝ} (T : Tower W n l η) (j : ℕ) (E₁ E₂ : NameSampleSpace → ZMod (p ^ n)) (σ : ℤ) : W.M.F :=
  lab T j 1 (ln E₁ E₂ σ) E₂
end Prime

def HalfDistance : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResData p} (x y : V.M.F) (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ nrm x → nrm y / 2 - e ^ 2 / c ≤ nrm x - dist ((1 / 2 : ℝ≥0) • y) x

def TestCurve : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResData p} {n : ℕ} {t η l ν : ℝ} {q : ℤ → V.M.F},
  Room p n t η l → 2 ≤ ν → LineFamily V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, nrm (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (halves t + 2) → V.M.F, (∀ v, (a v).mean = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (node _ v))) - lineDegree η l / (ν - 1)) ≤ ip (hZ p (node _) a σ) (γ σ)

def NormDefect : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResData p} {n : ℕ} {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (halves t + 2) → V.M.F) (σ : ℤ), Room p n t η l → 10 ≤ ν → LineFamily V t η l ν q → e ≤ ν / 5 →
  (∀ v, nrm (y v) = r ∧ dist (y v) (q (node _ v)) ≤ e - 1 ∧ (a v).mean = 0 ∧ dist (a v) (share v • y v) ≤ r₀) →
  ∑ v, nrm (a v) - nrm (hZ p (node _) a σ) ≤ normLoss t η l ν e (2 * r₀)

def TwoNodes : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : ResData p} {k : ℕ} (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → nrm (z v) ≤ r) → dist (hZ p (node _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def Lines : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n j : ℕ} {t η l : ℝ} (S : Site Wb n l η)
  {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)}, Room p n t η l → j < n → Unif (pair E₁ E₂) →
  LineFamily S.W t η l (lineNorm η l j) (line S.T j E₁ E₂) ∧
    LineFamily Wb t η l (lineNorm η l j) fun σ => S.inc (line S.T j E₁ E₂ σ)

def Consecutive : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n j : ℕ} {η l : ℝ} (S : Site Wb n l η),
  JetTheory.Par p η l → FromLevels S → j < n → ShiftLe (S.T.G j) (S.T.G (j + 1)) ∧
    (IsNormalPoint fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    ShiftLe (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def PairSum : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n j : ℕ} {η l : ℝ} (S : Site Wb n l η)
  {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (σ : ℤ), JetTheory.Par p η l → FromLevels S → j < n → Unif (pair E₁ E₂) →
  ip (line S.T j E₁ E₂ σ) (line S.T j E₁ E₂ 0 ⊞₂ line S.T j E₁ E₂ (-1)) = 2 * lineNorm η l j ^ 2 - lo η l ^ 2 * wd η ∧
    dist (line S.T j E₁ E₂ 0 ⊞₂ line S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • line S.T j E₁ E₂ σ) ^ 2 = 2 * lo η l ^ 2 * wd η

def Tracking : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n j : ℕ} {t η l : ℝ} (S : Site Wb n l η)
  {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (σ : ℤ), Room p n t η l → FromLevels S → j < n → Unif (pair E₁ E₂) →
  dist ((total t)⁻¹ • hZ p (node (halves t + 2)) (fun v => share v • line S.T j E₁ E₂ (node _ v)) σ)
    (line S.T j E₁ E₂ σ) ≤ 3 * lo η l * (unitErr t + t⁻¹ ^ 8)

def SlopeBound : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, Room p n t η l → j < n → 0 ≤ ε → ε ≤ 2 * t⁻¹ ^ 5 →
  10 ≤ lineNorm η l j ∧ lo η l * ε + 6 ≤ lineNorm η l j / 5 ∧
    (lineNorm η l j + lo η l * ε + 14) * normLoss t η l (lineNorm η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * wd η

structure Wide [K : LiftLevelAtScale] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : LiftLevelAtScale.IsScaleAtFixedLevel s

def RoomAt : Prop := ∀ [LiftLevelAtScale] {n : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)], Wide n s →
  ∀ p : PrimeWindow₂ 10 s.J, Room p.1 n (tt s) (eta s) s.lam

def HalvedLabels : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n j : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)]
  [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C] {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : AbcNumberFields.LiftsT.Setup d 𝒮 j (halves (tt s) + 2) 1 ε₁ ε₂ D₁ D₂), d.HeightLaws C → Wide n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (halves (tt s) + 2) → A.M.F) (R : ℕ) (r : ℝ), (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.Fin' (z v) ∧ HarderNarasimhan.IsIntegerLabel (z v) R ∧ |(z v).mean| ≤ 2 ∧ nrm (y v) = r ∧ dist (z v) (share v • y v) ≤ 2 ∧
      dist (z v).ctr (share v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ total (tt s) * (lo (eta s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    Most (ε₁ + ε₂ + s.ti 1) fun p => ∀ v,
      dist (A.reduceFiltration p.1 (y v)) ((𝒮 p).inc (U.x p v)) ≤ lo (eta s) s.lam * (ε₁ + ε₂) + 5

def ReducedFibre : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {s : Sc} [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.Fin' (z v)) (hz : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) R), d.HeightLaws C →
  LiftLevelAtScale.IsScaleAtFixedLevel s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
  Most (2 * s.ti 1) fun p : PrimeWindow₂ 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.reduceFiltration p.1 ((Double.zData z R hf hz).fib (qq (Q, 1))))
      (hZ (K := AlgebraicClosure (ZMod p.1)) p.1 (node k) x Q) ≤ ∑ v, dist (A.reduceFiltration p.1 (z v)) (x v) + 1

def HalvedCurve : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n j Q : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)]
  [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C] {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : AbcNumberFields.LiftsT.Setup d 𝒮 j (halves (tt s) + 2) 1 ε₁ ε₂ D₁ D₂), d.HeightLaws C → Wide n s → j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ er s 5 → ε₂ ≤ er s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (total (tt s) * lo (eta s) s.lam * (D₁ + D₂ + slope s * Real.log Q + s.lam ^ 21)) ∧
    Most (ε₁ + ε₂ + 3 * s.ti 1) fun p => dist (A.reduceFiltration p.1 h)
      ((𝒮 p).inc (hZ p.1 (node _) (fun v => share v • U.x p v) Q)) ≤ total (tt s) * (lo (eta s) s.lam * (ε₁ + ε₂) + 14)

def HalvedFibre : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n j Q : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)]
  [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C] {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : AbcNumberFields.LiftsT.Setup d 𝒮 j (halves (tt s) + 2) 1 ε₁ ε₂ D₁ D₂), d.HeightLaws C → Wide n s →
  (∀ p, FromLevels (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ er s 5 → ε₂ ≤ er s 5 → D₁ ≤ s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + slope s * Real.log Q + s.lam ^ 21) ∧
    Most (ε₁ + ε₂ + 3 * s.ti 1) fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).inc
      ((𝒮 p).T.TowerInterpolant j 1 (ln (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤ ε₁ + ε₂ + 7 / 2 * unitErr (tt s)

def Doubling : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n j : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)]
  [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C] (𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ), d.HeightLaws C →
  Wide n s → (∀ p, FromLevels (𝒮 p)) → j < n → 30 * s.Del n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ er s 5 → ε₂ ≤ er s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.Del n 10) ε₁ D₁ →
  AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floorExpHalf z)) ε₂ D₂ →
  AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * unitErr (tt s))
    (D₁ + D₂ + slope s * Real.log (floorExpHalf z) + s.lam ^ 219)

def LeastSizes : Prop := ∀ [K : LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)]
  [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C] (𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s), d.HeightLaws C → LiftsP.Admissible n 6 s →
  (∀ p, FromLevels (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.Del n 10 ≤ z → z ≤ 30 * s.Del n 10 →
  AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * er s 6) (s.lam ^ 256)

def AllSizes : Prop := ∀ [K : LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)]
  [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C] (𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s), d.HeightLaws C → LiftsP.Admissible n 6 s →
  (∀ p, FromLevels (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(tt s) → ∀ j ≤ n, ∀ z : ℝ, 10 * s.Del n 10 ≤ z →
  z ≤ 2 * s.J → AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * unitErr (tt s))
    (slope s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def NormDefectOf : Prop := TestCurve → HalfDistance → NormDefect
def PairSumOf : Prop := Consecutive → PairSum
def TrackingOf : Prop := TestCurve → HalfDistance → TwoNodes → Lines → PairSum → Tracking
def HalvedCurveOf : Prop := RoomAt → HalvedLabels → ReducedFibre → Lines → NormDefect → SlopeBound → HalvedCurve
def HalvedFibreOf : Prop := RoomAt → HalvedCurve → Tracking → HalvedFibre
def DoublingOf : Prop := HalvedFibre → Doubling
def LeastSizesOf : Prop :=
  LiftsP.PrimeNumbers → LiftsP.RoundZero → LiftsP.RoundSucc → LiftsP.SmallOfRound → LeastSizes
def AllSizesOf : Prop := LeastSizes → Doubling → AllSizes
def LinearLiftsOf : Prop := AllSizes → LinearLifts

theorem allSizes_of (num : LiftsP.PrimeNumbers) (zero : LiftsP.RoundZero) (succ : LiftsP.RoundSucc)
    (small : LiftsP.SmallOfRound) (half : HalfDistance) (test : TestCurve) (two : TwoNodes) (lines : Lines)
    (cons : Consecutive) (slo : SlopeBound) (room : RoomAt) (labels : HalvedLabels) (red : ReducedFibre)
    (defect : NormDefectOf) (pairSum : PairSumOf) (track : TrackingOf) (curve : HalvedCurveOf) (fibre : HalvedFibreOf)
    (dbl : DoublingOf) (least : LeastSizesOf) (sizes : AllSizesOf) : AllSizes :=
  sizes (least num zero succ small) (dbl (fibre room (curve room labels red lines (defect test half) slo)
    (track test half two lines (pairSum cons))))

end AbcNumberFields.E.LiftsS
