import AbcConjecture.NumberFields.RootDiscriminantBound.Degree
import AbcConjecture.NumberFields.RootDiscriminantBound.FibreLaws

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality

def IsSharp (A : Host) : Prop := OperatorLaws A.B ∧ VolumeLaw A.dg

def twistedDegree (A : Host) (q : Nat.Primes) (n : A.X q) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : ℝ :=
  A.dg.deg S + Real.log q * A.B.bAt q S n

def volumeMargin (F : Type) [Field F] [NumberField F] (m r : ℕ) : ℝ :=
  r * sharpLoss F + 2 * (mg m + m * (1 + Real.log (Module.finrank ℚ F)))

def CoprimeAt {R : Type} [CommRing R] (ℓ : ℕ) (a b : R) : Prop := ∃ (x y : R) (m : ℕ), ¬ ℓ ∣ m ∧ x * a + y * b = m

def DvdAt {R : Type} [CommRing R] (ℓ : ℕ) (a u : R) : Prop := ∃ m : ℕ, ¬ ℓ ∣ m ∧ a ∣ m * u

def MoveToZero : Prop := ∀ (R : Type) [CommRing R] (s Q : R), IsCoprime s Q →
  ∃ t t' : ∀ e : ℕ, Matrix (Fin e) (Fin e) R, ∀ e, t' e * t e = 1 ∧ HarderNarasimhan.evRow (s, Q) e = HarderNarasimhan.evRow ((0 : R), (1 : R)) e * t e ∧
    t (e + 1) * HarderNarasimhan.mulLin Q (-s) e = HarderNarasimhan.mulLin (1 : R) 0 e * t e

def DivisionMatrix : Prop := ∀ (R : Type) [CommRing R] (s Q : R) (e : ℕ), ∃ r : Matrix (Fin e) (Fin (e + 1)) R,
  r * HarderNarasimhan.mulLin Q (-s) e = Q ^ e • (1 : Matrix (Fin e) (Fin e) R) ∧ ∀ i j, r i j = 0 ∨ ∃ a < e, r i j = s ^ a * Q ^ (e - 1 - a)

def TwistedHeightSum : Prop := ∀ (A : Host) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R : ℕ), (A.pl q).vol n = 0 → A.Fin' y →
  HarderNarasimhan.IsIntegerLabel y R → A.TwistedHeight q n y = -∑ j ∈ Finset.range (2 * R), twistedDegree A q n (y.step ((R : ℝ) - j))

def TwistedSections : Prop := ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (q : Nat.Primes) (n : A.X q), (A.pl q).vol n = 0 →
  ∑ v, -A.TwistedHeight q n (E.z v) - 720 * (E.RR : ℝ) ^ 2 * Real.log (2 * E.H * E.RR) ≤ twistedDegree A q n (E.Gam (2 * E.RR))

def TwistedDivision : Prop := ∀ (A : Host) (q : Nat.Primes) (n : A.X q) (s : A.O) (Q e : ℕ) (S : A.M.Sub (Fin e)), IsSharp A →
  A.B.IsStable q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q → A.B.toLeveledPartitionPartyModel.Word S →
  twistedDegree A q n (S.map (toField (HarderNarasimhan.mulLin (Q : A.O) (-s) e)) : A.M.Sub (Fin (e + 1))) ≤
    twistedDegree A q n S - FiniteLengthSystem.lg S * Real.log Q + volumeMargin A.F (2 * e + 1) e

def TwistedEvaluation : Prop := ∀ (A : Host) (q : Nat.Primes) (n : A.X q) (s : A.O) (Q j : ℕ) (S : A.M.Sub (Fin (j + 1)))
  (𝔓 : Finset Nat.Primes), IsSharp A → A.B.IsStable q n → 0 < Q → IsCoprime s Q → house (s : A.F) ≤ Q →
  A.B.toLeveledPartitionPartyModel.Word S → q ∉ 𝔓 → let t := HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1)
  twistedDegree A q n S - twistedDegree A q n (S ⊓ PP.Sub.comap (toField t) (⊥ : A.M.Sub Unit)) -
      twistedDegree A q n (S.map (toField t) : A.M.Sub Unit) + ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.tauOver ℓ t S).toReal ≤
    j * Real.log Q * FiniteLengthSystem.lg (S.map (toField t) : A.M.Sub Unit) + volumeMargin A.F (j + 2) 1

def towerLattice (A : Host) (ℓ : Nat.Primes) (a : A.O) (Z : ℕ → A.M.Sub Unit) (r : ℕ) : (A.pl ℓ).T.toPP.Sub Unit :=
  ((Finset.range r).sup fun i => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ i) (A.B.bar ℓ (Z i))) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.pl ℓ).T.o

def TowerIndex : Prop := ∀ (A : Host) (ℓ : Nat.Primes) (a : A.O) (Z : ℕ → A.M.Sub Unit) (r : ℕ) (U : A.M.Sub Unit), a ≠ 0 →
  Monotone Z → ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / A.dim *
    ∑ i ∈ Finset.range r, max (FiniteLengthSystem.lg U - FiniteLengthSystem.lg (Z i)) 0) ≤ (A.pl ℓ).T.rel (A.B.bar ℓ U) (towerLattice A ℓ a Z r)

def CoprimeIndex : Prop := ∀ (A : Host) (ℓ : Nat.Primes) (k : ℕ) (a : Fin k → A.O) (Y : Fin k → (A.pl ℓ).T.toPP.Sub Unit)
  (X : (A.pl ℓ).T.toPP.Sub Unit) (U : A.M.Sub Unit), (Pairwise fun v w => CoprimeAt ℓ (a v) (a w)) →
  (∀ v, A.B.op ℓ (Matrix.of fun _ _ : Unit => a v) (A.pl ℓ).T.o ≤ Y v ∧ X ≤ Y v) →
  ∑ v, (A.pl ℓ).T.rel (A.B.bar ℓ U) (Y v) ≤ (A.pl ℓ).T.rel (A.B.bar ℓ U) X

def ValuesInTower : Prop := ∀ (A : Host) {k R H N z} (C : A.Curve k R H N z) (ℓ : Nat.Primes) (s a : A.O) (Q e : ℕ) (v : Fin k),
  DvdAt ℓ a (s - N v * Q) → A.B.op ℓ (HarderNarasimhan.evRow (s, (Q : A.O)) e) (A.B.bar ℓ (C.E.Gam e)) ≤
    towerLattice A ℓ a (fun i => (z v).step ((R : ℝ) - i)) (2 * R)

def ShareIdeals : Prop := ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (u : Fin k → 𝓞 F) (X : ℝ), (∀ v, u v ≠ 0) → 0 ≤ X →
  (Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ X ∧ (D : 𝓞 F) ∈ Ideal.span {u v, u w}) →
  ∃ (𝔓 : Finset Nat.Primes) (a : Nat.Primes → Fin k → 𝓞 F), (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (u v)) ∧
    (∀ ℓ v, a ℓ v ≠ 0 ∧ DvdAt ℓ (a ℓ v) (u v)) ∧ (∀ ℓ : Nat.Primes, Pairwise fun v w => CoprimeAt ℓ (a ℓ v) (a ℓ w)) ∧
    ∀ v, let x := ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ F)
      logNorm (u v) - k * X ≤ x ∧ x ≤ logNorm (u v)

def ComonotoneBound : Prop := ∀ (A : Host) (y z : A.M.F) (R' R : ℕ), HarderNarasimhan.IsIntegerLabel y R' → HarderNarasimhan.IsIntegerLabel z R →
  (R' + y.mean) * (R - z.mean) - nrm y.ctr * nrm z.ctr ≤ ∑ j ∈ Finset.range (2 * R'), ∑ i ∈ Finset.range (2 * R),
    max (FiniteLengthSystem.lg (y.step ((R' : ℝ) - j)) - FiniteLengthSystem.lg (z.step ((R : ℝ) - i))) 0

def FibreShape : Prop := ∀ (A : Host) {k R H N z} (C : A.Curve k R H N z) (s : A.O) (Q : ℕ), (∀ v, s ≠ N v * Q) → 0 < Q →
  A.Fin' (fibAt C s Q) ∧ HarderNarasimhan.IsIntegerLabel (fibAt C s Q) (k * R) ∧ (fibAt C s Q).mean = ∑ v, (z v).mean ∧
  (∀ j : ℕ, C.E.Gam (j + 1) ⊓ PP.Sub.comap (toField (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.Gam j).map (toField (HarderNarasimhan.mulLin (Q : A.O) (-s) j)) ∧
    (C.E.Gam (j + 1)).map (toField (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1))) = (fibAt C s Q).step ((k * R : ℕ) - (j : ℝ))) ∧
  ∑ j ∈ Finset.range (2 * (k * R)), (FiniteLengthSystem.lg (C.E.Gam j) - j * FiniteLengthSystem.lg ((fibAt C s Q).step ((k * R : ℕ) - (j : ℝ)))) =
    nrm (fibAt C s Q) ^ 2 - (k * R : ℝ) ^ 2

def TorsionGain : Prop := ∀ (A : Host) {k R H N z} (C : A.Curve k R H N z) (s : A.O) (Q : ℕ), IsSharp A → (∀ v, s ≠ N v * Q) →
  0 < Q → IsCoprime s Q → ∃ (𝔓 : Finset Nat.Primes) (x : Fin k → ℝ),
    (∀ ℓ ∈ 𝔓, ∃ v, ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ (s - N v * Q)) ∧
    (∀ v, logNorm (s - (N v : A.O) * (Q : A.O)) - k * Real.log (2 * H) ≤ x v ∧ x v ≤ logNorm (s - (N v : A.O) * (Q : A.O))) ∧
    ∑ v, x v * ((k * R + (fibAt C s Q).mean) * (R - (z v).mean) - nrm (fibAt C s Q).ctr * nrm (z v).ctr) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.tauOver ℓ (HarderNarasimhan.evRow (s, (Q : A.O)) (j + 1)) (C.E.Gam (j + 1))).toReal

def FibreReduction : Prop := ∀ (A : Host) {k R H N z} (C : A.Curve k R H N z), ∃ (f : A.FieldPair → ℝ) (g : Nat.Primes → ℝ),
  A.Below f g ∧ LogSum g (2 * (k * R) * (∑ v, A.D (z v) + curveMargin 2000 k R H)) ∧
  ∀ (P : A.FieldPair) (s : A.O) (Q : ℕ) (σ : Witt P.1), 2 * H < (P.1 : ℕ) → IsUnit (Q : Witt P.1) → Q * σ = P.2 s →
    (∀ v, IsUnit (σ - (N v : Witt P.1))) → dist (A.reduceFiltration₂ P (fibAt C s Q))
      (hS P.1 (fun v => ptK (N v : ZMod P.1)) (fun v => A.reduceFiltration₂ P (z v)) (residuePoint σ)) ^ 2 ≤ 4 * (k * R) * f P

def TwistedDivisionOf : Prop := MoveToZero → DivisionMatrix → TwistedDivision
def TwistedEvaluationOf : Prop := MoveToZero → TwistedEvaluation
def TorsionGainOf : Prop := TowerIndex → CoprimeIndex → ValuesInTower → ShareIdeals → ComonotoneBound → FibreShape →
  TorsionGain
def SharpLawsOf : Prop := TwistedHeightSum → TwistedSections → TwistedDivision → TwistedEvaluation → FibreShape →
  TorsionGain → FibreReduction → ∀ A : Host, IsSharp A → SharpLaws A 2000

theorem existsSharpDegree_of_existsSharpOver (h : ExistsSharpOver) (laws : ∀ A : Host, IsSharp A → SharpLaws A 2000) : ExistsSharpDegree :=
  fun A₀ d₀ F _ _ frob =>
    let ⟨B, dg, h₁, h₂⟩ := h A₀ d₀ F frob
    ⟨B, dg, laws _ ⟨h₁, h₂⟩⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
