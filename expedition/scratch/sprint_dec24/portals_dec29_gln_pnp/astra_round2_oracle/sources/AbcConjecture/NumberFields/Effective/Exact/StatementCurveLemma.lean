import AbcConjecture.NumberFields.Effective.Exact.Defs

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone
open AbcFoundations.WittJets (LatticeWord)

def C1 : Prop := ∀ (A : Arith) (d : Degree A) (k : ℕ) (E : IntegerNodeData A k), E.Off (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, Contact.evalZeroTorsion E ℓ * Real.log ℓ ≤ Tot d E

def C2 : Prop := ∀ (A : Arith) (k : ℕ) (E : IntegerNodeData A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.Off ((s : ℚ), 1) →
  E.Gam (j + 1) ≤ img (HarderNarasimhan.formMat !![1, -s; 0, 1] (j + 1))
    (HarderNarasimhan.directSumSub fun i : Fin (j + 1) => (E.fib ((s : ℚ), 1)).step ((E.RR : ℝ) - j - (i : ℕ) * k))

def C3 : Prop := ∀ (A : Arith) (k : ℕ) (E : IntegerNodeData A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.Off ((s : ℚ), 1) →
  (A.bar ℓ (E.Gam (j + 1))).map (Contact.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.pw (((E.RR : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).joinMap ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.fib ((s : ℚ), 1))).pt.1

def IndexSubadditiveOverLevels : Prop := ∀ (A : Arith) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), HarderNarasimhan.IsIntegerLabel y R →
  (A.pl ℓ).T.Bounded ((A.pl ℓ).joinMap (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.pw (-((ξ : ℝ) * a)) (A.bar ℓ (y.step a)) ≤ ((A.pl ℓ).joinMap (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.pw (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).joinMap (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.pw (-((ξ : ℝ) * a)) (A.bar ℓ (y.step a))) G

def C4 : Prop := ∀ (A : Arith) (_ : Degree A) (k : ℕ) (E : IntegerNodeData A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.Off (0, 1) → E.Off ((s : ℚ), 1) →
  dist ((A.pl ℓ).nu ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.fib (0, 1)))
    ((A.pl ℓ).nu ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.fib ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.RR / k) * Contact.evalZeroTorsion E ℓ

def C5 : Prop := ∀ (A : Arith) (k : ℕ) (E : IntegerNodeData A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.Off (0, 1) → E.Off ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.bar ℓ ((E.fib (0, 1)).step ((E.RR : ℝ) - j)))
    ((A.pl ℓ).T.win ((G : ℝ) * padicValInt ℓ u) (A.bar ℓ ((E.fib ((s : ℚ), 1)).step ((E.RR : ℝ) - j - G * k)))) ≤
    A.tauAtE ℓ (Contact.ev 0 (j + 1)) (E.Gam (j + 1))

def C6 : Prop := ∀ (A : Arith) (d : Degree A) (k : ℕ) (E : IntegerNodeData A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.Off (0, 1) → E.Off ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * Steps.lenAt A u G ((E.fib (0, 1)).step a) ((E.fib ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ Tot d E

def T1 : Prop := ∀ (A : Arith) (d : Degree A) (q : Nat.Primes) (g : GG Name) (n : A.X q),
  (∀ T, A.bAt q (mvS A g T) (g • n) = A.bAt q T n) ∧ (∀ T, A.Word T → Phi d q (g • n) (mvS A g T) = Phi d q n T) ∧
  (∀ y, A.Fin' y → TwistedHeight₂ d q (g • n) (A.toLeveledPartitionPartyModel.mv g y) = TwistedHeight₂ d q n y) ∧
  ∀ y z, A.col q (A.toLeveledPartitionPartyModel.mv g y) (A.toLeveledPartitionPartyModel.mv g z) = A.col q y z

def T2 : Prop := ∀ (A : Arith) (d : Degree A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).vol n = 0 → (A.pl q).vol n' = 0 →
  (∀ T, |Phi d q n T - Phi d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |TwistedHeight₂ d q n y - TwistedHeight₂ d q n' y| ≤ Real.log q * (nrm y.ctr * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.bAt q S n - A.bAt q T n| ≤ √(ValLat.d1 S T) * dist n Chain.o) ∧
  (∀ y, A.Fin' y → -TwistedHeight₂ d q n y ≤ Real.log q * dist n Chain.o * nrm y.ctr) ∧
  ∀ y w : A.M.F, TwistedHeight₂ d q ((A.pl q).nu w) y ≤ d.D y - Real.log q * ip y.ctr w.ctr

def T3 : Prop := ∀ (A : Arith) (d : Degree A) (q : Nat.Primes) (n : A.X q), (A.pl q).vol n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), TwistedHeight₂ d q n (c • Fil.ind T) = -(c * Phi d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.BoxLaw C → 1 ≤ R → A.Fin' y → A.Fin' z → HarderNarasimhan.IsIntegerLabel y R → HarderNarasimhan.IsIntegerLabel z R →
    TwistedHeight₂ d q n (y ⊞₂ z) ≤ TwistedHeight₂ d q n y + TwistedHeight₂ d q n z + C * R * Real.log (2 * R)

def T4 : Prop := ∀ (A : Arith) (d : Degree A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.Word S → A.Word T →
  0 ≤ iotaOff A q S T ∧ Phi d q n S + Phi d q n T + iotaOff A q S T ≤ Phi d q n (S ⊔ T) + Phi d q n (S ⊓ T) + 4

def T5 : Prop := ∀ (A : Arith) (d : Degree A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).vol n = 0 → A.Fin' y → HarderNarasimhan.IsIntegerLabel y R → 0 < L →
  A.Fin' (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) ∧ HarderNarasimhan.IsIntegerLabel (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ nrm (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y).ctr ≤ nrm y.ctr ∧
  (∀ P, A.reduceFiltration P (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) = Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) (A.reduceFiltration P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    TwistedHeight₂ d q n (Heights.FiltrationInterval.rest (a : ℝ) (L : ℝ≥0) y) - TwistedHeight₂ d q n y ≤ L * Phi d q n (y.step c)

def T6 : Prop := ∀ (A : Arith) (_ : Degree A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.Word U → A.Word U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → Steps.lenAt A m φ U U' ≤ Steps.lenAt A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    Steps.lenAt A m φ (U ⊔ U') V ≤ Steps.lenAt A m φ U V + Steps.lenAt A m φ U' V + iotaOff A q U U' ∧
    Steps.lenAt A m φ V (U ⊓ U') ≤ Steps.lenAt A m φ V U + Steps.lenAt A m φ V U' + iotaOff A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * ValLat.rel U U' - Steps.lenAt A (m f) (φ f) U U') ≤ iotaOff A q U U'

def T7 : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : LatticeWord α, x.All ok → Steps.nAt x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : LatticeWord α, x.All ok → x'.All ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : LatticeWord α, x.All ok → Steps.nAt x ≤ N → -f (x.eval v) ≤ (3 * Steps.nAt x - 2) * e) ∧
  ∀ x x' : LatticeWord α, x.All ok → x'.All ok → Steps.nAt x + Steps.nAt x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (Steps.nAt x + Steps.nAt x') * e

end AbcNumberFields.E.Exact
