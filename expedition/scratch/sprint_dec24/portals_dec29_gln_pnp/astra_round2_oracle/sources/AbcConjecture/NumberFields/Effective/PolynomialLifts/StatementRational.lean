import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings
import AbcConjecture.NumberFields.Effective.LiftsAtScale

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope)

def ExistsNodes : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : FiniteLengthSystem.{0} K} {k m' R : ℕ} (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, HarderNarasimhan.IsIntegerLabel (z s) R) → (∀ s, nrm (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : HarderNarasimhan.Data M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = intCastMatrix₂ K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.hn.fib (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - nrm ((k : ℝ≥0)⁻¹ • E.hn.fib (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : LiftLevelAtScale] {A : Arith} (d : Degree A) (n a : ℕ)
def amp (s : Sc) : ℝ≥0 := (8 * n * tt s ^ (2 * a)).toNNReal
def etaUp (s : Sc) : ℝ := eta s + 2 / amp n a s
def gain (s : Sc) : ℝ := tt s ^ (2 * a + 2)
def eps (s : Sc) : ℝ := er s ((4 * a + 4) * (n + 1) + 1)
def tau (s : Sc) : ℝ := eps n a s * s.lam / tt s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.sz n 10 (3 * n + 51 - i)
structure Admissible (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : LiftLevelAtScale.IsScaleAtFixedLevel s
variable {n}
structure TwoTowers {s : Sc} (𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s) where
  D : ∀ p, Digits (𝒮 p).W
  low : ∀ p, Levels (D p) (eta s) s.lN
  high : ∀ p, Levels (D p) (etaUp n a s) s.lN
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} (T : TwoTowers a 𝒮)
structure State (c : Chain n (size n s)) (I : Finset Name) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F) (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, Fix (CoordinateRestriction₂ I) (uo p)
  good : Most ς fun p => dist (A.reduceFiltration p.1 u) ((𝒮 p).inc (uo p)) ≤ e ∧ Above (T.low p) c I δ (uo p)
def Round (k j : ℕ) : Prop := ∃ y : ∀ p, UniformVariablePoint (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (Most (9 * gain a s ^ k * eps n a s) fun p =>
    LeUpToDist (gain a s ^ k * √(tt s * eps n a s) * s.lam) (fun E => s.lN • (T.low p).G j E) (y p) ∧
    LeUpToDist (gain a s ^ k * √(tt s * eps n a s) * s.lam) (y p) (fun E => s.lN • upper (T.high p) (j - k) j E) ∧
    ∀ E, Unif E → nrm (pr0 (y p E)) ≤ 2 * (gain a s ^ k * eps n a s * s.lam)) ∧
  ∀ V, Fit s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.sz n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * gain a s ^ k * s.lam * tt s ^ 2) (3 * gain a s ^ k * s.lam ^ 255) ∧
      AbcNumberFields.LiftsT.IsLift 𝒮 (9 * gain a s ^ k * eps n a s) (gain a s ^ k * eps n a s * s.lam) u (fun p => (y p).up n) V
end Defs

def PrimeNumbers : Prop := ∀ [LiftLevelAtScale] {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)], Admissible n a s →
  ∀ p : PrimeWindow₂ 10 s.J, Numbers p.1 n s.lN (thetaNNReal (etaUp n a s) s.lN) (hiN (etaUp n a s) s.lN) (tt s) s.J ∧
    JetTheory.Par p.1 (eta s) s.lN ∧ JetTheory.Par p.1 (etaUp n a s) s.lN ∧ ((p.1 : ℕ) : ℝ) ^ n ≤ s.sz n 10 1

def ScaleNumbers : Prop := ∀ [LiftLevelAtScale] {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)], Admissible n a s →
  1 ≤ amp n a s ∧ 202 * (amp n a s : ℝ) ≤ gain a s ∧ tt s ^ 6 ≤ eps n a s ^ 3 * s.lam ∧
    gain a s ^ (n + 1) * √(tt s * eps n a s) = 1 ∧ n * (wd (etaUp n a s) - wd (eta s)) ≤ er s a ^ 2 / 4 ∧
    n * wd (etaUp n a s) ≤ 1 ∧ (∀ k, 2 * (s.sz n 10 k : ℝ) * s.J ^ 45 ≤ s.sz n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ tt s ^ 2

def StateStep : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]
  {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} (T : TwoTowers a 𝒮) {c : Chain n (size n s)} {I : Finset Name} {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.HeightLaws C → Admissible n a s → State d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * tt s ^ 2 → B ≤ s.J → nrm u ≤ 3 / 2 * s.lam * tt s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (uo' : ∀ p, (𝒮 p).W.M.F),
    State d T c (insert (c.name n) I) u' uo' (R + 4) (B + s.lam ^ 4) (ς + 2 * s.ti 3) (e + 5) (δ + 2) ∧
    nrm u' ^ 2 ≤ nrm u ^ 2 - Ψ + 23 * s.lam * tt s ^ 2 ∧
    Most (ς + 2 * s.ti 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def ExistsPeriodic : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]
  {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} (T : TwoTowers a 𝒮), d.HeightLaws C → Admissible n a s →
  ∃ (c : Chain n (size n s)) (I : Finset Name) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    State d T c I u uo (2 * s.lam * tt s ^ 2) (s.lam ^ 5) (eps n a s) (tau n a s) (tau n a s) ∧ c.name n ∉ I ∧
    Most (eps n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * tau n a s

def LiftMeet : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]
  {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : NameSampleSpace → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, UniformVariablePoint (𝒮 p).W j}, d.HeightLaws C → Admissible n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, Source Z x (b p) j (2 * s.sz n 10 k) s.J) → (∀ p, IsMeetRead Z x (b p) s.lN (Y p)) →
  (Most ς fun p => dist (A.reduceFiltration p.1 v) ((𝒮 p).inc (b p)) ≤ e ∧ Per Z x (b p) j (2 * s.sz n 10 k) s.J δ) →
  (Most (ς + 3 * s.ti 1) fun p => ∀ E, Unif E → nrm (pr0 (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, Fit s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.sz n 10 k) →
    ∃ u, IsRat d u (R + s.lam * tt s ^ 2 + 2) (B + s.lam ^ 138) ∧
      AbcNumberFields.LiftsT.IsLift 𝒮 (ς + 2 * s.ti 1) (e + δ + 4) u (fun p => (Y p).up n) V

def LiftCut : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]
  {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} {k j : ℕ} (B : Box (s.sz n 10 k) (s.sz n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, UniformVariablePoint (𝒮 p).W (j + 1)} {y' : ∀ p, UniformVariablePoint (𝒮 p).W j}, d.HeightLaws C →
  Admissible n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D → IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) → (∀ p, IsCutRead θ (y p) (y' p) (y₄ p)) →
  AbcNumberFields.LiftsT.IsLift 𝒮 ς e v (fun p => (y p).up n) (iv B.X) → AbcNumberFields.LiftsT.IsLift 𝒮 ς e v' (fun p => (y' p).up n) (iv B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * tt s ^ 2) (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, Fix B.X6 (b p)) ∧ Most (2 * ς + s.ti 1) fun p => dist (A.reduceFiltration p.1 u) ((𝒮 p).inc (b p)) ≤ 7 * e ∧
      (∀ E E₂, Unif (pair E E₂) → nrm (pr0 (cutPt θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Unif E → pr (fun ω => E ω ≠ rs _ (iv B.X6) ω) ≤ s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def RoundZero : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]
  {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} (T : TwoTowers a 𝒮), d.HeightLaws C → Admissible n a s →
  ∀ j ≤ n, Round d T 0 j

def RoundSucc : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]
  {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} (T : TwoTowers a 𝒮), d.HeightLaws C → Admissible n a s →
  ∀ k j, k ≤ j → j < n → Round d T k (j + 1) → Round d T k j → Round d T (k + 1) (j + 1)

def SmallOfRound : Prop := ∀ [LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n a : ℕ} {s : Sc} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]
  {𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s} (T : TwoTowers a 𝒮), d.HeightLaws C → Admissible n a s →
  ∀ j ≤ n, Round d T j j → ∀ V : NameSampleSpace → ℤ, Fit s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.sz n 10 (ex n j)) →
  ∃ y, IsRat d y (tt s + 1) (s.lam ^ 256) ∧ AbcNumberFields.LiftsT.IsLift 𝒮 (er s a) (er s a) y (fun p => (𝒮 p).T.G j) V

end AbcNumberFields.E.LiftsP
