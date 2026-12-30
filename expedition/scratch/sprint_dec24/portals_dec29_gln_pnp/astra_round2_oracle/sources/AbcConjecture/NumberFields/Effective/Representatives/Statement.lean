import AbcConjecture.NumberFields.Effective.Representatives.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep
open AbcFoundations AbcFoundations.Heights HCone

def FamilyOfConfiguration : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (π : ℝ),
    IsConfiguration₂ Z z π → Fam S Z (π + ∑ α, 2 * Real.exp (n * S.lP - z α)) 0

def FamilyShear : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    Fam S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → Fam S (variableShear Z α γ β χ) p (m + 2 * T)

def FamLin : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → IVar) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    Fam S Z p m → S.Most m' (fun P => Function.Surjective (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    Fam S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

def Transfer : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (y y' : A.M.F), S.Low y → S.Low y' →
    S.Most S.lost fun P => A.col P y y' ≤ S.η ∧
      dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ≤ S.tr ∧
      dist y y' ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') + S.tr ∧
      ip (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ ip y y' + S.tr ^ 2 / 2

def ZetaNear : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (P : Nat.Primes) (E E' : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → HatAt ((P : ℕ) ^ n) Z E p → HatAt ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.fano (p + p')

def DistZeta : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (E : σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → Unif (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = gd S a b ∧ nrm (S.ζ P E a) = gd S a 0 ∧
      ip (S.ζ P E a) (S.ζ P E b) = Gam S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

def GramDistanceLe : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (a b : σ × Fin n → ℝ≥0),
    gd S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

def KOne : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → Sized (Z α) (z α) π → S.πL + π + p ≤ 1 / 2 →
    ∃ y, A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y (⌈(ξ : ℝ) * S.ρL⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.aL) ∧
      ∀ P ∈ S.W, ∀ E, HatAt ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFiltration P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.fano (S.πL + π + p)) + 2

def ExistsK : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ Sized (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.ρL⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.Rm → S.πL + π + p ≤ 1 / 2 →
    ∃ y, A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ htK S z a ∧
      IsRep S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.fano (S.πL + π + p)) + Fintype.card (σ × Fin n) * (2 + S.tr)) p
        (2 * htK S z a / S.η)

def ZetaEquivariant : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin n → ℝ≥0), IsEquivariantAtPrimes S (fun P E => S.ζ P E a) ∧ IsEquivariantAtPrimes S fun P E => S.ζ' P E a

def TrackingMono : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), Trk S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → Trk S Z w y e' p' m'

def TrackingCentred : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ), Trk S Z w y e p m → Trk S Z (fun P E => (w P E).ctr) y.ctr e p m

def TrackingMoveAll : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ), Trk S Z w y e p m → IsEquivariantAtPrimes S w → (∀ α, Loc (Z α)) →
    S.Most m fun P => ∀ (g : GG) E, HatAt ((P : ℕ) ^ n) (mvF g Z) E p → dist (A.reduceFiltration P (g • y)) (w P E) ≤ e

def TrackingMove : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ) (g : GG), Trk S Z w y e p m → IsEquivariantAtPrimes S w → (∀ α, Loc (Z α)) → Trk S (mvF g Z) w (g • y) e p m

def TrackingOffProbability : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → IVar) (π : ℝ), Trk S Z w y e p m → Off Z Z' π → Trk S Z' w y e (p - π) m

def TrackingNear : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ), Trk S Z w y e p m → dist y' y ≤ e' → Trk S Z w y' (e + e') p m

def TrackingCongr : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ) (w' : PtF A n σ) (e' : ℝ), Trk S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, Unif (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') → Trk S Z w' y (e + e') p m

def TrackingPullback : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → IVar) (Y : τ → IVar) (v : PtF A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    Trk S Y v y e p m →
    S.Most m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    Trk S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

def TrackingBox : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ) (w' : PtF A n σ) (y' : A.M.F) (e' m' : ℝ),
    Trk S Z w y e p m → Trk S Z w' y' e' p m' → S.Low y → S.Low y' →
    Trk S Z (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.tr) p (m + m' + S.lost)

def TrackingExistsPrime : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ) (w' : PtF A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    Trk S Z w y e p m → Trk S Z w' y' e' p m' → S.Low y → S.Low y' → Fam S Z p m'' →
    m + m' + m'' + S.lost < S.W.card →
    ∃ P ∈ S.W, ∃ E, Unif (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.tr

def RepresentativeCentred : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    IsRep S Z a y e p m → IsRep S Z a y.ctr e p m

def RepExt : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    IsRep S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) → IsRep S Z a y e p m

def RepresentativeShear : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → (∀ l, lev (fun j => a (α, j)) l ≤ lev (fun j => a (γ, j)) l) →
    (IsRep S Z a y e p m → IsRep S (variableShear Z α γ β χ) a y e p (m + 2 * T)) ∧
      (IsRep S (variableShear Z α γ β χ) a y e p m → IsRep S Z a y e p (m + 2 * T))

def RepUnit : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    IsRep S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    IsRep S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

def RepBox : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    IsRep S Z a y e p m → IsRep S Z b y' e' p m' → S.Low y → S.Low y' →
    IsRep S Z (a + b) (y ⊞₂ y') (e + e' + S.tr) p (m + m' + S.lost)

def RepSmul : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    IsRep S Z a y e p m → IsRep S Z (ξ • a) (ξ • y) (ξ * e) p m

def RepresentativeDistInner : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    IsRep S Z a y e p m → IsRep S Z b y' e' p m' → S.Low y → S.Low y' → Fam S Z p m'' →
    m + m' + m'' + S.lost < S.W.card →
    |dist y y' - gd S a b| ≤ e + e' + S.tr ∧
      |ip y y' - Gam S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * gd S b 0 + e' * nrm y + S.tr ^ 2 / 2

def TrackingMap : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (w : PtF A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F) (fP : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (fP P)) → (∀ P ∈ S.W, ∀ x, A.reduceFiltration P (f x) = fP P (A.reduceFiltration P x)) →
    Trk S Z w y e p m → Trk S Z (fun P E => fP P (w P E)) (f y) e p m

def RepresentativeInnerCentred : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    IsRep S Z a y e p m → IsRep S Z b y' e' p m' → S.Low y → S.Low y' → Fam S Z p m'' →
    m + m' + m'' + S.lost < S.W.card →
    |ip y.ctr y'.ctr - Gam S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * gd S b 0 + e' * nrm y + S.tr ^ 2 / 2 + e * e'

def RepNrmMean : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    IsRep S Z a y e p m → Fam S Z p m'' → m + m'' < S.W.card →
    |nrm y - gd S a 0| ≤ e ∧ |nrm y.ctr - gd S a 0| ≤ e ∧ |y.mean| ≤ e

def RepExact : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IVar) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    IsRep S Z a y e p m → Trk S Z (fun P E => S.ζ' P E a) y (e + S.eX * ∑ x, (a x : ℝ)) p m

def LowMv : Prop :=
  ∀ {A : Arith} (d : Degree A) (y : A.M.F) (R : ℕ) (g : GG), A.Fin' y → HarderNarasimhan.IsIntegerLabel y R →
    A.Fin' (g • y) ∧ HarderNarasimhan.IsIntegerLabel (g • y) R ∧ d.D (g • y) = d.D y

def LowSmul : Prop :=
  ∀ {A : Arith} (d : Degree A) (y : A.M.F) (R k : ℕ), A.Fin' y → HarderNarasimhan.IsIntegerLabel y R →
    A.Fin' ((k : ℝ≥0) • y) ∧ HarderNarasimhan.IsIntegerLabel ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

def RepresentativeLaws : Prop :=
  FamilyOfConfiguration ∧ FamilyShear ∧ FamLin ∧ Transfer ∧ ZetaNear ∧ DistZeta ∧ GramDistanceLe ∧ KOne ∧ ExistsK ∧ ZetaEquivariant ∧
  TrackingMono ∧ TrackingCentred ∧ TrackingMoveAll ∧ TrackingMove ∧ TrackingOffProbability ∧ TrackingNear ∧ TrackingCongr ∧ TrackingPullback ∧ TrackingBox ∧ TrackingExistsPrime ∧
  RepresentativeCentred ∧ RepExt ∧ RepresentativeShear ∧ RepUnit ∧ RepBox ∧ RepSmul ∧ RepresentativeDistInner ∧ RepNrmMean ∧ RepExact ∧ TrackingMap ∧ RepresentativeInnerCentred ∧ LowMv ∧ LowSmul

def NumFam : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (b C : ℕ) (J t : ℝ) (Z : σ → IVar) (z : σ → ℝ) (π : ℝ),
    Num S b J t → Big n b C S.c₀ J t → IsConfiguration₂ Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    Fam S Z (π + J⁻¹) 0

def NumExistsK : Prop :=
  ∀ {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) {σ : Type} [Fintype σ] [DecidableEq σ] (b C : ℕ) (J t : ℝ) (Z : σ → IVar) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    Num S b J t → Big n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ Sized (Z α) (z α) π) → π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.Fin' y ∧ HarderNarasimhan.IsIntegerLabel y ⌊t ^ (b + 16)⌋₊ ∧ S.Low y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, mass n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      IsRep S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

def RepNum : Prop := NumFam ∧ NumExistsK

end AbcNumberFields.E.Rep
