import AbcConjecture.NumberFields.AllDegrees.SingleScale.PairFamily

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)

structure MostLaws {A : Host} {n : ℕ} (S : Window A n) : Prop where
  mono : ∀ {m m' q q'}, S.Most m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.Most m' q'
  and : ∀ {m m' q q'}, S.Most m q → S.Most m' q' → S.Most (m + m') fun P => q P ∧ q' P
  all : ∀ {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → A.FieldPair → Prop), (∀ i ∈ s, S.Most m (r i)) →
    S.Most (s.card * m) fun P => ∀ i ∈ s, r i P
  exist : ∀ {m q}, S.Most m q → m < S.card → ∃ P ∈ S.W, q P
  of_forall : ∀ {q}, (∀ P ∈ S.W, q P) → S.Most 0 q
  of_below : ∀ {f g} {X ε : ℝ}, A.Below f g → LogSum g X → 0 < ε → S.Most (2 * X / ε) fun P => f P ≤ ε
  of_prime : ∀ {g} {X ε : ℝ}, LogSum g X → 0 < ε → S.Most (2 * X / ε) fun P => g P.1 ≤ ε
  unit : ∀ (u : A.O) (X : ℝ), u ≠ 0 → logNorm u ≤ X → S.Most (2 * X) fun P => IsUnit (P.2 u)
  ne : ∀ q : Nat.Primes, S.Most 1 fun P => P.1 ≠ q
  depth : ∀ (M : A.O) (X : ℝ), M ≠ 0 → logNorm M ≤ X → S.Most (2 * X) fun P =>
    ∀ (u : A.O) (G : ℕ), u ∣ M → logNorm (u ^ G) = G * logNorm u ∧ G * (logNorm u - S.lP) ≤ depthOff P.1 (u ^ G)
def PairCountingLaws : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n), MostLaws S
def HouseFacts : Prop := ∀ {F : Type} [Field F] [NumberField F] (x y : 𝓞 F), 0 ≤ logNorm x ∧ logNorm x ≤ lh x ∧
  lh (x * y) ≤ lh x + lh y ∧ lh (x + y) ≤ lh x + lh y + 1 ∧ lh (-x) = lh x ∧ (y ≠ 0 → x ∣ y → logNorm x ≤ logNorm y) ∧
  (∀ (N : ℤ) (X : ℝ), 0 ≤ X → |(N : ℝ)| ≤ Real.exp X → lh (N : 𝓞 F) ≤ X) ∧ 0 ≤ fieldLoss F ∧
  ∀ {ι : Type} [Fintype ι] (f : ι → 𝓞 F) (X : ℝ), 0 ≤ X → (∀ i, lh (f i) ≤ X) →
    lh (∑ i, f i) ≤ X + Real.log (Fintype.card ι + 1) ∧ lh (∏ i, f i) ≤ Fintype.card ι * X
def Transfer : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) (y y' : A.M.F), S.Low y → S.Low y' →
  A.D (y ⊞₂ y') ≤ A.D y + A.D y' + S.mg ∧ 0 ≤ S.lost ∧ S.Most S.lost fun P => A.B.col P.1 y y' ≤ S.η ∧
    dist (A.reduceFiltration₂ P (y ⊞₂ y')) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P y') ≤ S.tr ∧
    dist y y' ≤ dist (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P y') + S.tr ∧ ip (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P y') ≤ ip y y' + S.tr ^ 2 / 2
def GramBounds : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) {σ : Type} [Fintype σ] [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
  gd S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ∧ gd S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) ∧ gd S a a = 0
structure PointLaws {A : Host} {n : ℕ} (S : Window A n) (P : A.FieldPair) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (w : σ → 𝒜 → A.O) (E : Hat A n P 𝒜) : Prop where
  metric : ∀ a b, dist (S.pt w a P E) (S.pt w b P E) = gd S a b ∧ nrm (S.pt w a P E) = gd S a 0 ∧ (S.pt w a P E).mean = 0 ∧
    ip (S.pt w a P E) (S.pt w b P E) = Gam S (fun x => (a x : ℝ)) fun x => (b x : ℝ)
  fix : ∀ a (h : GG), (∀ α, variableMap₂ h (E α) = E α) → h • S.pt w a P E = S.pt w a P E
  sub : ∀ {τ : Type} [Fintype τ] (f : τ → σ) (a : σ × Fin n → ℝ≥0) b, Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) →
    (∀ x, x.1 ∉ Set.range f → a x = 0) → FrameAt P (w ∘ f) ∧ S.pt w a P E = S.pt (w ∘ f) b P E
  shear : ∀ {B : Type} [Fintype B] (top bot : B → σ) (c : B → A.O), Sep top bot → FrameAt P (shearO top bot c w) ∧
    ∀ a : σ × Fin n → ℝ≥0, (∀ β, c β = 0 ∨ ∀ l, lev (fun j => a (top β, j)) l ≤ lev (fun j => a (bot β, j)) l) →
      S.pt (shearO top bot c w) a P E = S.pt w a P E
  clip : ∀ a (x : ℝ≥0), 0 < x → dist ((S.pt w a P E).clip x) (S.pt w a P E) ≤ 2 * gd S a 0 ^ 2 / x
def ExactPointLaws : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) (P : A.FieldPair) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (w : σ → 𝒜 → A.O) (E : Hat A n P 𝒜), P ∈ S.W → FrameAt P w → Unif (fun ω α => E α ω) → PointLaws S P w E
structure MoveLaws {A : Host} {n : ℕ} (S : Window A n) (P : A.FieldPair) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [DecidableEq σ] (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ) : Prop where
  near : ∀ y' e' p', dist y' y + e ≤ e' → p' ≤ p → S.RepAt P Z w a y' e' p'
  smul : ∀ x : ℝ≥0, S.RepAt P Z w (x • a) (x • y) (x * e) p
  box : ∀ b y' e' t, S.RepAt P Z w b y' e' p → dist (A.reduceFiltration₂ P (y ⊞₂ y')) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P y') ≤ t →
    S.RepAt P Z w (a + b) (y ⊞₂ y') (e + e' + t) p
  carry : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → IVar) (φ : (𝒜' → ℤ) → 𝒜 → ℤ) (w' : σ → 𝒜' → A.O) (g : GG)
    (p' : ℝ), (∀ α, Loc (Z α)) → Off (mvF g Z) (app φ Z') p' → Pulls φ w w' → S.RepAt P Z' w' a (g • y) e (p - p')
  reset : ∀ {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (Z' : 𝒜' → IVar) (φ : (𝒜 → ℤ) → 𝒜' → ℤ) (w' : σ → 𝒜' → A.O) (g : GG)
    (p' p'' : ℝ), (∀ α, Loc (Z α)) → (∃ E : Hat A n P 𝒜, HatAt ((P.1 : ℕ) ^ n) Z E p) → Off (mvF g (app φ Z)) Z' p' →
    Pulls φ w' w → p + p' + p'' ≤ 1 / 2 →
    S.RepAt P Z' w' a (g • y) (e + (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * S.fano (p + p' + p'')) p''
def RepresentativeMoveLaws : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) (P : A.FieldPair) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p : ℝ), P ∈ S.W → S.RepAt P Z w a y e p →
  MoveLaws S P Z w a y e p
def BoxFacts : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → IVar) (z : 𝒜 → ℝ) (x : ℝ), IsConfiguration₂ Z z 0 →
  (∀ {A : Host} {n : ℕ} (S : Window A n), (∀ α, x ≤ z α) → S.Fam Z (2 * Fintype.card 𝒜 * Real.exp (n * S.lP - x))) ∧
  ∀ (s : Set 𝒜) (f : (𝒜 → ℤ) → 𝒜 → ℤ), (∀ α, DependsOn (fun v => f v α) sᶜ) → (∀ v, ∀ α ∉ s, f v α = 0) →
    (∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x)) →
    ∃ g : GG, Off (mvF g Z) (app (fun v => v + f v) Z) (2 * Fintype.card 𝒜 * Real.exp (-x))
def ScaleBox : Prop := ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 ⊕ 𝒜 → IVar) (z z₁ : 𝒜 → ℝ) (u : ℕ) (x : ℝ), 0 < u →
  0 ≤ x → IsConfiguration₂ Z (Sum.elim z₁ fun α => z α - Real.log u) 0 → (∀ α, Real.log u + x ≤ z₁ α ∧ z₁ α + x ≤ z α) →
  IsConfiguration₂ (app (fun v α => v (.inl α) + u * v (.inr α)) Z) z (20 * Fintype.card 𝒜 * Real.exp (-x))
def RepMetric : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
  (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ), S.Fam Z p → S.Low y → S.Low y' →
  S.IsRep Z w a y e p m → S.IsRep Z w b y' e' p m' → m + m' + S.lost < S.card →
  |dist y y' - gd S a b| ≤ e + e' + S.tr ∧ |ip y.ctr y'.ctr - Gam S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
    e * gd S b 0 + e' * (gd S a 0 + 2 * e) + S.tr ^ 2 / 2 ∧ |nrm y.ctr - gd S a 0| ≤ e ∧ |nrm y - gd S a 0| ≤ e ∧ |y.mean| ≤ e
def RepSum : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {ι : Type} [Fintype ι]
  (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (a : ι → σ × Fin n → ℝ≥0) (y : ι → A.M.F) (R : ℕ) (D e : ι → ℝ) (p m : ℝ),
  (∀ i, A.Obj R (D i) (y i)) → Fintype.card ι * R ≤ S.Rm → ∑ i, (D i + S.mg) ≤ S.Dm →
  S.Most m (fun P => FrameAt P w ∧ ∀ i, S.RepAt P Z w (a i) (y i) (e i) p) →
  ∃ x, A.Obj (Fintype.card ι * R) (∑ i, (D i + S.mg)) x ∧
    S.IsRep Z w (∑ i, a i) x (∑ i, (e i + S.tr)) p (m + Fintype.card ι * S.lost)
def FibreRed : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z)
  (s : A.O) (X T : ℝ), (∀ v, s ≠ N v) → 2 * H < S.pmin → ∑ v, A.D (z v) + curveMargin S.c₀ k R H ≤ X → lh s + H + 1 ≤ T →
  S.Most (4 * (k * R) * X / S.η + 2 * k * T) fun P => Function.Injective (fun v => (N v : ZMod P.1)) ∧
    (∀ v, IsUnit (P.2 s - (N v : Witt P.1))) ∧ dist (A.reduceFiltration₂ P (C.fib s))
      (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (z v)) (residuePoint (P.2 s))) ≤ √(4 * (k * R) * S.η)
def FibreRep : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
  (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0) (top bot : B → σ) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}
  (C : A.Curve k R H N z) (s : A.O) (e p m X T μ : ℝ), Function.Injective (Sum.elim top bot) →
  (∀ β, Interlace (fun j => a (top β, j)) fun j => a (bot β, j)) →
  ∑ β, (mass n S.κ (fun j => a (top β, j)) - mass n S.κ fun j => a (bot β, j)) ≤ μ → (∀ v, s ≠ N v) → 2 * H < S.pmin →
  ∑ v, A.D (z v) + curveMargin S.c₀ k R H ≤ X → lh s + H + 1 ≤ T →
  S.Most m (fun P => FrameAt P w ∧ ∀ v, S.RepAt P Z (shearO top bot (fun _ => N v) w) a (z v) e p) →
  S.IsRep Z (shearO top bot (fun _ => s) w) ((k : ℝ≥0) • a) (C.fib s) (k * e + √(4 * (k * R) * S.η) + √(2 * k * μ)) p
    (m + (4 * (k * R) * X / S.η + 2 * k * T))

structure ShapedLaws {A : Host} {n : ℕ} (S : Window A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → IVar) : Prop where
  rep : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → 𝒜 → A.O) a y e p m, S.IsRep F w a y e p m → S.Shaped F y e p m
  mono : ∀ y e p m e' p' m', S.Shaped F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → S.Shaped F y e' p' m'
  box : ∀ y y' e e' p m m', S.Shaped F y e p m → S.Shaped F y' e' p m' → S.Low y → S.Low y' →
    S.Shaped F (y ⊞₂ y') (e + e' + S.tr) p (m + m' + S.lost)
  comp : ∀ y e p m (φ : ℝ → ℝ) (hφ : Fil.Lev φ), LipschitzWith 1 φ → S.Shaped F y e p m → S.Shaped F (Fil.comp φ hφ y) e p m
  move : ∀ (φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ) (g : GG) y e p p' m, (∀ α, Loc (F α)) → Off (mvF g F) (app φ F) p' → Onto ψ →
    (∀ v, ψ (φ v) = v) → S.Shaped F y e (p + p') m → S.Shaped F (g⁻¹ • y) e p m
  sym : ∀ I (g : GG) y e p m m', S.Shaped F y e p m → S.Free I F g p m' → S.Sym I (g • y) (2 * (nrm y.ctr + e)) e (m + m')
def ShapedFiltrationLaws : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → IVar), ShapedLaws S F
def SpreadDouble : Prop := ∀ {K : Type} [Field K] (W : LeveledPartitionPartyModel K) {Γ : Type} (E : NameSampleSpace → Γ) (x : W.M.F) (δ : ℝ), Loc E →
  (∀ h : GG, variableMap₂ h E = E → h • x = x) → (∀ g : GG, Indep (variableMap₂ g E) E → dist x (g • x) ≤ δ) →
  (∀ h : GG, dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : GG, Indep (variableMap₂ g E) E →
    Indep (variableMap₂ g' (JetTheory.pair (variableMap₂ g E) E)) (JetTheory.pair (variableMap₂ g E) E) → dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def SymDouble : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) (I : Finset Name) (y : A.M.F) (δ e m : ℝ), S.Low y → S.Sym I y δ e m →
  (∃ g : GG, E.Spread.FixesNamesIn I g ∧ S.Sym I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.tr) (m + S.lost)) ∧
  (m + S.lost < S.card → ∀ h : GG, dist y (h • y) ≤ 2 * δ + 2 * e + S.tr)
def SlopeTop : Prop := ∀ {A : Host} {n : ℕ} (S : Window A n) (I : Finset Name) (Φ : A.M.F → ℝ) {j₀ : ℕ} (h : Fin j₀ → GG) (a₀ a₁ a' μ : ℝ),
  S.Slope I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' → 0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.Obj ρ D y →
  2 ^ j * ρ ≤ S.Rm → 2 ^ j * (D + S.mg) ≤ S.Dm → S.Sym I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.lost < S.card →
  Φ y ≤ (a₀ + j * a') * nrm y.ctr + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.tr)) + μ
def Midpoint : Prop := ∀ {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏) (x x' T : Fil 𝔏) (c : ℝ),
  v.b x' (v.nu x) - ip x.ctr x'.ctr ≤ c → v.b x (v.nu x') - ip x'.ctr x.ctr ≤ c →
  (v.b T (v.nu x) + v.b T (v.nu x')) / 2 - nrm T.ctr * √(2 * c + nrm x.ctr * √c) ≤ v.b T (v.nu ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')))

end AbcNumberFields.DegreeFree.Layer
