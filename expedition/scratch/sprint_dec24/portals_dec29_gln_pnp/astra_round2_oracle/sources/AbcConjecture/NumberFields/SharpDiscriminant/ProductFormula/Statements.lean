module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Master
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.Rat

def Cancel : Prop := RationalSystemLocalFacts → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : Jet K n (α ⊕ β))
  (I : Mon fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ weightedDegreeLE p _ K 1 b →
  denBar p K n den ^ e * A - C * Y ∈ thick p K n (θ + 1 : ℕ) b (rel p K n den num) * weightedDegreeLE p _ K 1 b → deg p 1 I ≤ θ →
  denBar p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', deg p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ null₀ p K n b (rel p K n den num)) *
      weightedDegreeLE p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)

def places {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
def ThreeStages : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : Pt p κ (Jet K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : Jet K n ι) (u : φ → Jet K n ι) (𝒳 : Submodule K (Jet K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ null₀ p K n k r * weightedDegreeLE p _ K 1 k → a ∈ weightedDegreeLE p _ K 1 1 → g ∈ weightedDegreeLE p _ K 1 k → t ∈ weightedDegreeLE p _ K 1 1 →
  w ∈ weightedDegreeLE p _ K 1 1 → h ∈ weightedDegreeLE p _ K 1 k → ℓ ∈ weightedDegreeLE p _ K 1 1 → ℓ ∈ weightedDegreeLE p _ K τ (γ 2) → 𝒳 ≤ weightedDegreeLE p _ K 1 k → 𝒳 ≤ weightedDegreeLE p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ weightedDegreeLE p _ K 1 k, X - u f * B ∈ weightedDegreeLE p _ K 1 k ∧ X - u f * B ∈ weightedDegreeLE p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ null₀ p K n k r * weightedDegreeLE p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ null₀ p K n k r) * weightedDegreeLE p _ K 1 k → ℓ - (t * h + v * w) ∈ null₀ p K n k r →
  ℓ ∈ null p K n k' r τ γ (places v u) 3
def BarFacts : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, bar p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (uni p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : Pt p κ (Jet K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ null₀ p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    bar p (fun _ : ι => n) K F ∈ weightedDegreeLE p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (auxiliaryPoint p K z) (bar p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
def BigPlace : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ lp (1 + a * d ^ E) ∧ lp (1 + a * d ^ E) ≤ X + E * lp d + 2 ∧ lp a ≤ X + 1
def ValueBound : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, lp (F.coeff a) ≤ A) → (∀ l, lp (z l) ≤ B) → lp (eval z F) ≤ A + k * B + k * Fintype.card ι
abbrev Exps (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
def ShortForms : Prop := ShortMultiples → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (Exps σ κ))
  (_ : DecidableEq (Exps σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, lp (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ lp v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ Slow κ m J H ∧ eval x H = 0) →
    ∃ (t : Exps σ κ → ℤ) (w y : Exps σ κ → Exps σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ lp (Matrix.of y).det ≤ C * lp v ∧
      ∀ b i, lp (y b i) ≤ lp v - J / (4 * m) ∧ lp (t b) ≤ lp v ∧ lp (w b i) ≤ lp v
def MasterAt (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, lp (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → Slow k Q J den → (∀ l, Slow k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, lp (z (.inl (u f))) / J → M ≠ 0 → lp M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ weightedDegreeLE p _ (JetTheory.Kb p) τ γ,
      Input p (JetTheory.Kb p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ Slow κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def AlgMainAt (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : Jet K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    denBar p K n (β := β) den ≠ 0 → Input p K n den num e u k P → ∃ 𝒳, Output p K n den num e u a t κ E k' P 𝒳

def ShortFormsAt (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (Exps σ κ)] [DecidableEq (Exps σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, lp (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ lp v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ Slow κ m J H ∧ eval x H = 0) →
    ∃ (t : Exps σ κ → ℤ) (w y : Exps σ κ → Exps σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ lp (Matrix.of y).det ≤ C * lp v ∧
      ∀ b i, lp (y b i) ≤ lp v - J / (4 * m) ∧ lp (t b) ≤ lp v ∧ lp (w b i) ≤ lp v

abbrev ThreeStageTower (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ Exps σ κ ⊕ Exps σ κ × Exps σ κ ⊕ Exps σ κ × Exps σ κ)
abbrev Rl (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ Exps σ κ × Exps σ κ)
def kBound (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2

def MasterInner : Prop := RationalSystemLocalFacts → ThreeStages → BarFacts → BigPlace → ValueBound →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ kC J₀c Qc : ℕ)
    [Fintype (Exps σ κ)] [DecidableEq (Exps σ κ)], 0 < n → 0 < k → 0 < m →
    AlgMainAt (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → ShortFormsAt σ κ m k J₁ C₁ →
    CalcWide (ThreeStageTower α β σ κ) (Rl β σ κ) (Option φ) n 3 kC J₀c Qc → kBound k κ E k' m C₁ (k * (k * t + 1)) ≤ kC →
    MasterAt α β σ φ n k κ m (J₀c + J₁ + k * Fintype.card α + 4 * Qc + 1) (2 * Qc + 1)

def MasterGlue : Prop := ThreeStages → BarFacts → BigPlace → ValueBound → ShortForms → MasterOf

def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
def HomFacts : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → Slow k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → Rel k m J t
def SlowFacts : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → Slow k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  Slow k' Q J (rename e F * monomial a 1) ∧ Slow k' Q J (rename e F * (monomial a 1 - monomial a' 1))
def CommonDen : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ lp N ≤ Fintype.card ι * B ∧ (∀ l, lp (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
def Parts : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      lp (u f) ≤ lp (a f) ∧ lp (A f) ≤ lp (a f) ∧ lp (B f) ≤ lp b ∧ lp (lam f) ≤ lp (a f) ∧ lp (mu f) ≤ lp b + lp (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, lp (u f)
def ProductRat : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
abbrev Free (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
abbrev Dep (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def mon (σ ν : Type) (T : Finset φ) : MvPolynomial (Free σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
def nb (σ : Type) (f : Option φ) : MvPolynomial (Free σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
def sysDen : MvPolynomial (Free σ ν φ) ℤ := rename .inl (hom k D) * (nb bi σ none * mon σ ν Finset.univ)
def sysNum : Dep ζ φ → MvPolynomial (Free σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * nb bi σ none * mon σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (mon σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * nb bi σ (some f) * X (.inr (.inl none)) ^ a
      else nb bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
def InputOf : Prop := RationalSystemLocalFacts → HomFacts → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : Jet (JetTheory.Kb p) n σ)
    (R : Option φ → Jet (JetTheory.Kb p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ weightedDegreeLE p _ _ 1 k → (∀ f, R f ∈ weightedDegreeLE p _ _ 1 k ∧ FormQ p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, Input p (JetTheory.Kb p) n (up p (sysDen k D bi)) (fun l => up p (sysNum k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : Free σ ν φ ⊕ Dep ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weightedDegreeLE p _ _ τ (t₀ * (n * k : ℕ))
def InputOfAt (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : Jet (JetTheory.Kb p) n σ)
    (R : Option φ → Jet (JetTheory.Kb p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ weightedDegreeLE p _ _ 1 k → (∀ f, R f ∈ weightedDegreeLE p _ _ 1 k ∧ FormQ p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, Input p (JetTheory.Kb p) n (up p (sysDen k D bi)) (fun l => up p (sysNum k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : Free σ ν φ ⊕ Dep ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weightedDegreeLE p _ _ τ (t₀ * (n * k : ℕ))

def productFormulaSizeBound (n k k' cσ cν cζ cφ : ℕ) : ℕ :=
  8 * (n * k + 2) * (cζ + 1) * (cσ + cν + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * cφ + n * k + 3

def RatProductFormulaAtValues : Prop := HomFacts → SlowFacts → CommonDen → Parts → ProductRat → ValueBound →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' kM κ m J₀M QM : ℕ),
    0 < n → 0 < k → InputOfAt σ ν ζ φ n k k' →
    MasterAt (Free σ ν φ) (Dep ζ φ) (Option σ) φ n kM κ m J₀M QM →
    productFormulaSizeBound n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ kM →
    RatProductFormulaAt σ ν ζ φ n k κ m (J₀M + kM * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * QM + 1)
      (3 * QM + 2 * n * k ^ 2 + 1)

def ProductFormulaAssembly : Prop := RatProductFormulaAtValues → HomFacts → SlowFacts → CommonDen → Parts → ProductRat → ValueBound → InputOf → ProductFormulaOfLocalFacts

end AbcNumberFields.SharpDiscriminant.Master
