import AbcConjecture.NumberFields.Effective.PolynomialLifts.PrimeDefs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

def ExistsFresh : Prop := ∀ {Γ Δ Θ : Type} {T : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} {E : NameSampleSpace → Θ}, Indep T Z → Loc E →
  ∃ g : Ren, variableMap₂ g T = T ∧ Indep (pair (variableMap₂ g E) T) Z

def ProjectionInBall : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n : ℕ} {lam η e : ℝ} {Γ Δ : Type}
  (S : Site Wb n lam η) {Z : NameSampleSpace → Γ} {T : NameSampleSpace → Δ} {y : S.W.M.F} {r : Wb.M.F}, Loc Z → Loc T → Fix T y →
  (∀ g : Ren, variableMap₂ g Z = Z → dist r (S.inc (g • y)) ≤ e) → dist r (S.inc (prZ Z y)) ≤ e

def LeShiftTrans : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
  [AddCommGroup Γ] {x y : (NameSampleSpace → Γ) → W.M.F} {Z : NameSampleSpace → Δ} {f : Δ → Γ} {z : W.M.F} {a b : ℝ}, Eqv x → IsNormalPoint y → Fix Z z →
  LeUpToDist a x y → LeShift b y Z f z → LeShift (2 * a + 2 * b) x Z f z

def CutDatumUpper : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : Digits W} (L : Levels D η l), Numbers p n l (thetaNNReal η l) (hiN η l) t J → JetTheory.Par p η l → j < n →
  1 ≤ ρ → CutDatum l (thetaNNReal η l) (hiN η l) t (fOf (L.G j)) (L.G j) (L.q j) ∧
    IsNormalPoint (meet W l fun E => ρ • L.q j E) ∧ ShiftLe (meet W l fun E => ρ • L.q j E) fun E => l • L.G (j + 1) E

def CutDatumLower : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : Digits W} (L : Levels D η' l), Numbers p n l (thetaNNReal η l) (hiN η l) t J → JetTheory.Par p η l →
  JetTheory.Par p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, CutDatum l (thetaNNReal η l) (hiN η l) t (L.G (j + 1)) (L.G j) q ∧ ShiftLe (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def ExistsCutRead : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ} (θ : ℝ≥0)
  {y : UniformVariablePoint W (j + 1)} {y' : UniformVariablePoint W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, IsCutRead θ y y' y₄

def CutOrder : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t d π : ℝ}
  {x y q y₄ : UniformVariablePoint W (j + 1)} {x' y' : UniformVariablePoint W j}, 7 ≤ p → CutDatum l θ R t x x' q → Eqv y → Eqv y' → IsCutRead θ y y' y₄ →
  0 ≤ t → (∀ E E₂, Unif (pair E E₂) → nrm (pr0 (cutPt θ y y' E E₂)) ≤ π) →
  (LeUpToDist d (fun E => l • x E) y → LeUpToDist d (fun E => l • x' E) y' → LeUpToDist (6 * d + 2 * √(20 * l * t * π)) q y₄) ∧
  (LeUpToDist d y (fun E => l • x E) → LeUpToDist d y' (fun E => l • x' E) → LeUpToDist (6 * d + 2 * √(20 * l * t * π)) y₄ q)

def Sandwich : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ} {l : ℝ≥0} {d η η' ν : ℝ}
  {D : Digits W} (L : Levels D η l) (L' : Levels D η' l) {y : UniformVariablePoint W j}, JetTheory.Par p η l → JetTheory.Par p η' l →
  j * wd η ≤ 1 → j * wd η' ≤ 1 → Eqv y → LeUpToDist d (fun E => l • L'.G j E) y → (LeUpToDist d y fun E => l • L.G j E) →
  (∀ E, Unif E → nrm (pr0 (y E)) ≤ ν) → ∀ E, Unif E →
  dist (y E) (l • L'.G j E) ^ 2 ≤ l ^ 2 * (j * (wd η - wd η')) + (d + ν) * (4 * l + (d + ν))

def PrefixBox : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ} {c : ℝ≥0} {x x' : UniformVariablePoint W j},
  IsNormalPoint x → (ShiftLe x fun E => c • FZ W E) → IsNormalPoint x' → ∀ A₁ A₂, Unif (pair A₁ A₂) → ∀ s : ℤ,
  pre c x (ln A₁ A₂ s) ⊞₂ pre c x' A₂ =
    c • FZ W (pair (dig p 0 ∘ A₁) (dig p 0 ∘ A₂)) ⊞₂ (x (ln (hiD p j ∘ A₁) (hiD p j ∘ A₂) s) ⊞₂ x' (hiD p j ∘ A₂))

def PrefixOrder : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ} {c : ℝ≥0} {x : UniformVariablePoint W j},
  IsNormalPoint x → (ShiftLe x fun E => c • FZ W E) →
  IsNormalPoint (pre c x) ∧ ShiftLe (pre c x) (fun E => c • FZ W E) ∧ ∀ x', IsNormalPoint x' → ShiftLe x x' → ShiftLe (pre c x) (pre c x')

def PrefixCutDatum : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t : ℝ}
  {x q : UniformVariablePoint W (j + 1)} {x' : UniformVariablePoint W j}, 7 ≤ p → θ + R = 3 * l → CutDatum l θ R t x x' q →
  CutDatum l θ R t (fOf x) (fOf x') (pre R q)

def PrefixMeet : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ} {l R ρ : ℝ≥0} {q : UniformVariablePoint W j},
  l ≤ ρ * R → IsNormalPoint q → ∀ E, Unif E → meet W l (fun E => ρ • pre R q E) E = pre l (meet W l fun E => ρ • q E) E

def UpperSelf : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ} {l : ℝ≥0} {η : ℝ}
  {D : Digits W} (L : Levels D η l) (E : NameSampleSpace → ZMod (p ^ j)), Unif E → upper L j j E = FZ W E

def ExistsUpper : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : Digits W} (L : Levels D η l), Numbers p n l (thetaNNReal η l) (hiN η l) t J → JetTheory.Par p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, CutDatum l (thetaNNReal η l) (hiN η l) t (upper L (i + 1) (j + 1)) (upper L i j) q ∧
    IsNormalPoint (meet W l fun E => ρ • q E) ∧ ShiftLe (meet W l fun E => ρ • q E) fun E => l • upper L i (j + 1) E

def ExistsMeetRead : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j Q : ℕ} [NeZero Q] {Δ : Type}
  (l : ℝ≥0) {J m : ℝ} {Z : NameSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F}, Source Z x a j m J → ∃ Y : UniformVariablePoint W j, IsMeetRead Z x a l Y

def MeetNear : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : NameSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : UniformVariablePoint W j}, Numbers p n l θ R t J → j ≤ n →
  Source Z x a j m J → IsMeetRead Z x a l Y → Per Z x a j m J d → ∀ V : NameSampleSpace → ℤ, Indep V Z → (∀ ω, 2 * |(V ω : ℝ)| ≤ m) →
  ∀ E, Unif E → pr (fun ω => E ω ≠ rs _ V ω) ≤ J⁻¹ ^ 4 → dist (meetAt Z x a l V) (Y E) ≤ d + 1

def MeetLeFree : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : NameSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : UniformVariablePoint W j}, Numbers p n l θ R t J → j ≤ n →
  Source Z x a j m J → IsMeetRead Z x a l Y → Per Z x a j m J d → LeUpToDist (d + 1) Y fun E => l • FZ W E

def LeMeet : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : NameSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y r : UniformVariablePoint W j}, Numbers p n l θ R t J → j ≤ n →
  Source Z x a j m J → IsMeetRead Z x a l Y → IsNormalPoint r → (ShiftLe r fun E => l • FZ W E) → Lo Z x a r d → LeUpToDist (d + 1) r Y

def MeetLeMeet : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R ρ : ℝ≥0} {t J m d ν : ℝ} {Z : NameSampleSpace → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : UniformVariablePoint W j}, Numbers p n l θ R t J →
  j ≤ n → Source Z x a j m J → IsMeetRead Z x a l Y → IsNormalPoint q → 1 ≤ ρ → (∀ E, Unif E → nrm (q E) ≤ 2 * ρ * l * t) →
  IsNormalPoint (meet W l q) → IsNearlyBelow Z x a q m J d → (∀ E, Unif E → nrm (pr0 (Y E)) ≤ ν) →
  LeUpToDist (d + 1 + 2 * √(6 * ρ * l * t * ν)) Y (meet W l q)

def SourceOfRead : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j Q : ℕ} [NeZero Q]
  {l θ R : ℝ≥0} (ρ : ℝ≥0) {t J m e : ℝ} {X : NameSampleSpace → ZMod Q} {a : W.M.F} {y : UniformVariablePoint W j}, Numbers p n l θ R t J → j ≤ n →
  Source X id a j m J → Eqv y → (p : ℝ) ^ n ≤ m →
  (∀ E : NameSampleSpace → ZMod (p ^ n), Unif E → pr (fun ω => E ω ≠ rs _ (iv X) ω) ≤ J⁻¹ ^ 4 / 2 → dist a (y.up n E) ≤ e) →
  Per X id (ρ • a) j m J (2 * ρ * e) ∧
  (∀ (r : UniformVariablePoint W j) (c : ℝ), Eqv r → ShiftLe r (fun E => l • FZ W E) → LeUpToDist c r (fun E => ρ • y E) →
    Lo X id (ρ • a) r (c + 2 * ρ * e + 1)) ∧
  ∀ (q : UniformVariablePoint W j) (b : ℝ), LeUpToDist b y q → IsNearlyBelow X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e))

def AboveStart : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ}
  {D : Digits W} (L : Levels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain n q) {I : Finset Name},
  Numbers p n l θ R t J → JetTheory.Par p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  Above L c I 0 (loNNReal η l • FZ W fun ω (i : Fin n) => c.X i ω)

def BoxPeel : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {σ Γ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → NameSampleSpace → Γ} {x : σ → W.M.F} {s : Finset σ} {i : σ}, IndepF Z → (∀ α, InInvariantPolarCone (x α) ∧ Fix (Z α) (x α)) → i ∈ s →
  finsetBoxSum s x = x i ⊞₂ finsetBoxSum (s.erase i) x

def CurveJet : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j k : ℕ} {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : Digits W} (L : Levels D η l) {c : Fin k → ℤ} {E : NameSampleSpace → ZMod (p ^ n)} {Z : NameSampleSpace → Δ} {y : Fin k → W.M.F},
  JetTheory.Par p η l → j ≤ n → (Function.Injective fun i => (c i : ZMod p)) → Unif E → Indep E Z → (∀ v, Fix Z (y v)) →
  ∀ (α : ℝ≥0) (s : ℤ), hZ p c (fun v => α • (L.G j).up n E ⊞₂ y v) s = ((k : ℝ≥0) * α) • (L.G j).up n E ⊞₂ hZ p c y s

def CurvePair : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j k : ℕ} {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : Digits W} (L : Levels D η l) {c : Fin k → ℤ} {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} {Z : NameSampleSpace → Δ} {y : Fin k → W.M.F}
  {x : ℤ → W.M.F}, JetTheory.Par p η l → j < n → 3 ≤ k → (Function.Injective fun i => (c i : ZMod p)) →
  Unif (pair E₁ E₂) → Indep (pair E₁ E₂) Z → (∀ v, Fix Z (y v)) →
  (∀ s, x s = loNNReal η l • (L.G (j + 1)).up n (ln E₁ E₂ s) ⊞₂ loNNReal η l • (L.G j).up n E₂) → ∀ s : ℤ,
  hZ p c (fun v => x (c v) ⊞₂ y v) s = hZ p c (fun v => x (c v)) s ⊞₂ hZ p c y s ∧
    dist (hZ p c (fun v => x (c v)) s) ((k : ℝ≥0) • x s) ^ 2 = hi η l ^ 2 - lo η l ^ 2

def slide {N n : ℕ} (E : NameSampleSpace → Fin (n + 1) → ZMod N) (i : Fin n) (v : ℤ) : NameSampleSpace → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc + v * E ω i.succ else E ω a.castSucc

def CurveLadder : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n k : ℕ} {l : ℝ≥0} {t η : ℝ}
  {Δ : Type} {D : Digits W} (L : Levels D η l) {c : Fin k → ℤ} {E : NameSampleSpace → Fin (n + 1) → ZMod (p ^ n)} {Z : NameSampleSpace → Δ}
  {y : Fin k → W.M.F} (i : Fin n), JetTheory.Par p η l → 0 < t → η ≤ t⁻¹ ^ 2 → 3 ≤ k → (l : ℝ) ≤ k →
  (Function.Injective fun a => (c a : ZMod p)) → Unif E → Indep E Z → (∀ v, Fix Z (y v)) →
  dist ((k : ℝ≥0)⁻¹ • hZ p c (fun v => ladder L n (slide E i (c v)) ⊞₂ y v) 0)
    (ladder L n (slide E i 0) ⊞₂ (k : ℝ≥0)⁻¹ • hZ p c y 0) ≤ 2 / t

def AboveShift : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : Digits W} (L : Levels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain n q) {I : Finset Name}
  {u : W.M.F} (i : Fin n) (v : ℕ) {E : NameSampleSpace → Fin (n + 1) → ZMod (p ^ n)}, Numbers p n l θ R t J → JetTheory.Par p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) → Fix (CoordinateRestriction₂ I) u →
  Above L c I δ u → (v : ℝ) ≤ J ^ 40 → Unif E → Indep E (CoordinateRestriction₂ I) →
  dist (ladder L n (slide (fun ω a => E ω a + rs _ (iv (c.X a)) ω) i v) ⊞₂ (c.box i).g v • u)
    (ladder L n (slide E i v) ⊞₂ (c.box i).g v • u) ≤ δ + 1 / 2

def AboveCurve : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n k : ℕ} {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : Digits W} (L : Levels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain n q) {I : Finset Name}
  {u : W.M.F} (i : Fin n) (v : Fin k → ℕ), Numbers p n l θ R t J → JetTheory.Par p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹ ^ 2 → (∀ i ≤ n, c.name i ∈ I) → Fix (CoordinateRestriction₂ I) u →
  Above L c I δ u → 3 ≤ k → (l : ℝ) ≤ k → (∀ a, (v a : ℝ) ≤ J ^ 40) → (Function.Injective fun a => (v a : ZMod p)) →
  Fix (CoordinateRestriction₂ I) ((k : ℝ≥0)⁻¹ • hZ p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    Above L c I (δ + 2) ((k : ℝ≥0)⁻¹ • hZ p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0)

def LadderSource : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0}
  {t J m η δ e : ℝ} {D : Digits W} (L : Levels D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain n q) {I : Finset Name}
  {u : W.M.F}, Numbers p n l θ R t J → JetTheory.Par p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → Fix (CoordinateRestriction₂ I) u → Above L c I δ u →
  (∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) → m * J ^ 5 ≤ q n → (n : ℝ) ≤ J → ∀ (i : Fin n) (x : _ → ZMod (q i)),
  x ∘ CoordinateRestriction₂ (insert (c.name n) I) = c.X i →
  Per (CoordinateRestriction₂ (insert (c.name n) I)) x ((l / loNNReal η l) • u) (n - i) m J (4 * n * e) ∧
    Lo (CoordinateRestriction₂ (insert (c.name n) I)) x ((l / loNNReal η l) • u) (fun E => l • L.G (n - i) E) (2 * δ)

end AbcNumberFields.E.LiftsP
