/- Reading edition
Encodes integer polynomials as sparse lists, defines a computable checker for certificates
covering a variety by separating linear-form charts, and states soundness, completeness,
computability and a resulting height-gap bound.
-/

module
public import P.AbelianHeights.S.SeparatingReductionEffectiveBounds
public import P.AbelianHeights.C.ComputableAuxiliaryPolynomialHeightGap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

abbrev SparsePoly := List (List ℕ × ℤ)

namespace SparsePoly

def toMvPolynomial2 (n : ℕ) (c : SparsePoly) : MvPolynomial (Fin n) ℤ :=
  (c.map fun t => C t.2 * ∏ i : Fin n, X i ^ t.1.getD i 0).sum

def add (p q : SparsePoly) : SparsePoly := p ++ q

def neg2 (p : SparsePoly) : SparsePoly := p.map fun t => (t.1, -t.2)

def sub2 (p q : SparsePoly) : SparsePoly := add p (neg2 q)

def addExponents (e f : List ℕ) : List ℕ :=
  (List.range (max e.length f.length)).map fun i => e.getD i 0 + f.getD i 0

def mul (p q : SparsePoly) : SparsePoly :=
  p.flatMap fun s => q.map fun t => (addExponents s.1 t.1, s.2 * t.2)

def const (a : ℤ) : SparsePoly := [([], a)]

def pow (p : SparsePoly) : ℕ → SparsePoly
  | 0 => const 1
  | k + 1 => mul p (pow p k)

def coord3 (i : ℕ) : SparsePoly := [(List.replicate i 0 ++ [1], 1)]

def pderiv2 (i : ℕ) (p : SparsePoly) : SparsePoly :=
  p.map fun t => ((List.range (max t.1.length (i + 1))).map
    (fun j => if j = i then t.1.getD j 0 - 1 else t.1.getD j 0), t.2 * (t.1.getD i 0 : ℤ))

def trunc (n : ℕ) (p : SparsePoly) : SparsePoly := p.map fun t => (t.1.take n, t.2)

def sumProducts (l : List (SparsePoly × SparsePoly)) : SparsePoly :=
  (l.map fun x => mul x.1 x.2).foldr add []

def linearForm8 (lam : List ℤ) : SparsePoly :=
  (List.range lam.length).map fun i => (List.replicate i 0 ++ [1], lam.getD i 0)

def substituteLinearForm (n : ℕ) (lam : List ℤ) (p : SparsePoly) : SparsePoly :=
  p.flatMap fun t => mul [(t.1.take n, t.2)] (pow (linearForm8 lam) (t.1.getD n 0))

def coeff6 (n : ℕ) (p : SparsePoly) (e : List ℕ) : ℤ :=
  ((p.filter fun t => (List.range n).all fun i => t.1.getD i 0 == e.getD i 0).map
    Prod.snd).sum

def polyEqCheck (n : ℕ) (p q : SparsePoly) : Bool :=
  (p ++ q).all fun t => coeff6 n p t.1 == coeff6 n q t.1

def usesOnlyAllowed (n : ℕ) (ok : ℕ → Bool) (p : SparsePoly) : Bool :=
  p.all fun t => (List.range n).all fun i => ok i || t.1.getD i 0 == 0

def size (n : ℕ) (p : SparsePoly) : ℕ :=
  (p.map fun t => ((t.1.take n).sum + t.2.natAbs)).sum

end SparsePoly

structure ChartCertificate2 where
  coefficients4 : List ℤ
  others : List ℕ
  degree : ℕ
  leading : SparsePoly
  remainder : SparsePoly
  denominator : SparsePoly
  relations3 : List SparsePoly
  delta : SparsePoly
  discriminant : SparsePoly
  derivationLaw : SparsePoly × SparsePoly
  coeffs16 : SparsePoly × SparsePoly × SparsePoly × SparsePoly
  membership : List (List SparsePoly)
  coverSize : ℕ
  cover : List (List SparsePoly × List SparsePoly)

abbrev ChartTuple :=
  List ℤ × List ℕ × ℕ × SparsePoly × SparsePoly × SparsePoly × List SparsePoly × SparsePoly × SparsePoly ×
    (SparsePoly × SparsePoly) × (SparsePoly × SparsePoly × SparsePoly × SparsePoly) × List (List SparsePoly) ×
      ℕ × List (List SparsePoly × List SparsePoly)

def ChartCertificate2.equivTuple : ChartCertificate2 ≃ ChartTuple where
  toFun s := (s.coefficients4, s.others, s.degree, s.leading, s.remainder, s.denominator,
    s.relations3, s.delta, s.discriminant, s.derivationLaw, s.coeffs16, s.membership, s.coverSize,
    s.cover)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable ChartCertificate2 := Primcodable.ofEquiv _ ChartCertificate2.equivTuple

instance : Inhabited ChartCertificate2 :=
  ⟨⟨[], [], 0, [], [], [], [], [], [], ([], []), ([], [], [], []), [], 0, []⟩⟩

namespace ChartCertificate2

variable (n : ℕ) (s : ChartCertificate2)

open SparsePoly

def mainEquation : SparsePoly :=
  add (mul s.leading (pow (coord3 n) s.degree)) s.remainder

def equations : List SparsePoly :=
  s.mainEquation n :: (s.others.zip s.relations3).map fun x => sub2 (mul s.denominator (coord3 x.1)) x.2

def isFreeIndex (i : ℕ) : Bool := i != n && !(s.others.contains i)

def check (ρ : List SparsePoly) (target8 : List SparsePoly) : Bool :=
  let m := n + 1
  let G := s.mainEquation n
  let eqs := s.equations n
  let allowedIndex := fun i => s.isFreeIndex n i || i == n
  s.coefficients4.length == n && s.others.Nodup && s.others.all (· < n) && 0 < s.degree &&
    s.relations3.length == s.others.length &&
    usesOnlyAllowed m (s.isFreeIndex n) s.leading && usesOnlyAllowed m allowedIndex s.remainder &&
    s.remainder.all (fun t => t.1.getD n 0 < s.degree) &&
    usesOnlyAllowed m (s.isFreeIndex n) s.denominator && s.relations3.all (usesOnlyAllowed m allowedIndex) &&
    usesOnlyAllowed m (s.isFreeIndex n) s.discriminant &&
    polyEqCheck m (add (mul s.derivationLaw.1 G) (mul s.derivationLaw.2 (pderiv2 n G))) s.discriminant &&
    polyEqCheck m (mul s.leading s.coeffs16.1) s.delta &&
    polyEqCheck m (mul s.denominator s.coeffs16.2.1) s.delta &&
    polyEqCheck m (mul s.discriminant s.coeffs16.2.2.1) s.delta &&
    polyEqCheck m (mul (mul (pderiv2 n G) (pow s.denominator s.others.length)) s.coeffs16.2.2.2) s.delta &&
    s.membership.length == ρ.length &&
    ((ρ.map (trunc n)).zip s.membership).all (fun x => x.2.length == eqs.length &&
      polyEqCheck m (mul s.delta x.1) (sumProducts (x.2.zip eqs))) &&
    s.cover.length == eqs.length &&
    (eqs.zip s.cover).all (fun x => x.2.1.length == ρ.length && x.2.2.length == target8.length &&
      polyEqCheck n (mul (pow (substituteLinearForm n s.coefficients4 s.delta) s.coverSize)
              (pow (substituteLinearForm n s.coefficients4 x.1) s.coverSize))
        (add (sumProducts (x.2.1.zip ρ)) (sumProducts (x.2.2.zip target8))))

def substitutedDelta : SparsePoly := substituteLinearForm n s.coefficients4 s.delta

def size : ℕ :=
  n + 1 + (s.coefficients4.map Int.natAbs).sum + ((s.delta :: s.equations n).map (SparsePoly.size (n + 1))).sum

end ChartCertificate2

abbrev CoverCertificate := List ChartCertificate2 × List SparsePoly × List SparsePoly × ℤ

def checkCover (n : ℕ) (ρ : List SparsePoly) (c : CoverCertificate) : Bool :=
  let validComponent := c.1.map (ChartCertificate2.substitutedDelta n)
  c.2.2.2 != 0 && c.2.1.length == ρ.length && c.2.2.1.length == c.1.length &&
    SparsePoly.polyEqCheck n (SparsePoly.add (SparsePoly.sumProducts (c.2.1.zip ρ))
      (SparsePoly.sumProducts (c.2.2.1.zip validComponent))) (SparsePoly.const c.2.2.2) &&
    (List.range c.1.length).all fun t =>
      ((c.1.getD t default).check n ρ (validComponent.take t))

def sizeBound9 (n : ℕ) (c : CoverCertificate) : ℕ := (c.1.map (ChartCertificate2.size n)).sum + n + 1

def checkCover_sound : Prop :=
  ∀ (n : ℕ) (ρ : List SparsePoly) (c : CoverCertificate), checkCover n ρ c = true →
    ∃ (V : Fin c.1.length → JacobianPresentation (Fin (n + 1))) (lam : Fin c.1.length → Fin n → ℤ),
      (∀ t, (V t).HasRealization ∧ (V t).HasComplexityAtMost (sizeBound9 n c) ∧ ∀ l, |lam t l| ≤ sizeBound9 n c) ∧
      (∀ t (j : Fin ρ.length), (V t).Δ * rename Fin.castSucc ((ρ.get j).toMvPolynomial2 n) ∈
        Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin n → K),
        (∀ j : Fin ρ.length, aeval x ((ρ.get j).toMvPolynomial2 n) = 0) →
        ∃ t, (∀ i, aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) ((V t).eqn i) = 0) ∧
          aeval (Fin.lastCases (∑ l, (lam t l : K) * x l) x) (V t).Δ ≠ 0

def checkCover_complete : Prop :=
  ∀ (n : ℕ) (ρ : List SparsePoly), ∃ c : CoverCertificate, checkCover n ρ c = true

def checkCover_computable : Prop :=
  Computable (fun x : ℕ × List SparsePoly × CoverCertificate => checkCover x.1 x.2.1 x.2.2) ∧
    Computable (fun x : ℕ × CoverCertificate => sizeBound9 x.1 x.2)


def interpretationLemmas : Prop :=
  (∀ (n : ℕ) (p q : SparsePoly), (SparsePoly.add p q).toMvPolynomial2 n = p.toMvPolynomial2 n + q.toMvPolynomial2 n) ∧
  (∀ (n : ℕ) (p q : SparsePoly), (SparsePoly.sub2 p q).toMvPolynomial2 n = p.toMvPolynomial2 n - q.toMvPolynomial2 n) ∧
  (∀ (n : ℕ) (p q : SparsePoly), (SparsePoly.mul p q).toMvPolynomial2 n = p.toMvPolynomial2 n * q.toMvPolynomial2 n) ∧
  (∀ (n : ℕ) (p : SparsePoly) (k : ℕ), (SparsePoly.pow p k).toMvPolynomial2 n = p.toMvPolynomial2 n ^ k) ∧
  (∀ (n : ℕ) (a : ℤ), (SparsePoly.const a).toMvPolynomial2 n = C a) ∧
  (∀ (n i : ℕ) (hi : i < n), (SparsePoly.coord3 i).toMvPolynomial2 n = X ⟨i, hi⟩) ∧
  (∀ (n i : ℕ) (hi : i < n) (p : SparsePoly),
    (SparsePoly.pderiv2 i p).toMvPolynomial2 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.toMvPolynomial2 n)) ∧
  (∀ (n : ℕ) (lam : List ℤ) (p : SparsePoly), lam.length = n →
    (SparsePoly.substituteLinearForm n lam p).toMvPolynomial2 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.toMvPolynomial2 (n + 1))) ∧
  (∀ (n : ℕ) (p : SparsePoly), (SparsePoly.trunc n p).toMvPolynomial2 (n + 1) = rename Fin.castSucc (p.toMvPolynomial2 n)) ∧
  (∀ (n : ℕ) (l : List (SparsePoly × SparsePoly)),
    (SparsePoly.sumProducts l).toMvPolynomial2 n = (l.map fun x => x.1.toMvPolynomial2 n * x.2.toMvPolynomial2 n).sum) ∧
  (∀ (n : ℕ) (p q : SparsePoly), SparsePoly.polyEqCheck n p q = true ↔ p.toMvPolynomial2 n = q.toMvPolynomial2 n) ∧
  (∀ (n : ℕ) (ok : ℕ → Bool) (p : SparsePoly), SparsePoly.usesOnlyAllowed n ok p = true →
    ∀ v ∈ (p.toMvPolynomial2 n).vars, ok v = true) ∧
  (∀ (n : ℕ) (p : SparsePoly), (p.toMvPolynomial2 n).totalDegree ≤ SparsePoly.size n p ∧
    ∀ a, |(p.toMvPolynomial2 n).coeff a| ≤ SparsePoly.size n p) ∧
  (∀ (n : ℕ) (i : Fin n) (d : ℕ) (p : SparsePoly), 0 < d → (∀ t ∈ p, t.1.getD i 0 < d) →
    (p.toMvPolynomial2 n).degreeOf i < d)

def soundFromInterpretation : Prop := interpretationLemmas → checkCover_sound

def sparsePolyOpsComputable : Prop :=
  Computable₂ SparsePoly.add ∧ Computable SparsePoly.neg2 ∧ Computable₂ SparsePoly.mul ∧
  Computable₂ SparsePoly.pow ∧ Computable SparsePoly.const ∧ Computable SparsePoly.coord3 ∧
  Computable₂ SparsePoly.pderiv2 ∧ Computable₂ SparsePoly.trunc ∧ Computable SparsePoly.sumProducts ∧
  Computable (fun x : ℕ × List ℤ × SparsePoly => SparsePoly.substituteLinearForm x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × SparsePoly × SparsePoly => SparsePoly.polyEqCheck x.1 x.2.1 x.2.2) ∧
  Computable (fun x : ℕ × List ℕ × SparsePoly =>
    SparsePoly.usesOnlyAllowed x.1 (fun i => !(x.2.1.contains i)) x.2.2) ∧
  Computable₂ SparsePoly.size

def computableFromOps : Prop := sparsePolyOpsComputable → checkCover_computable

def separatingCoverBound (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    isBoundedPolynomialFamily ρ s →
    ∃ (V : Fin (m s) → JacobianPresentation (Option ι)) (c : Fin (m s) → ι → ℤ),
      (∀ t, (V t).HasRealization ∧ (V t).HasComplexityAtMost (s' s) ∧ ∀ l, |c t l| ≤ s' s) ∧
      (∀ t j, (V t).Δ * rename some (ρ j) ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x)
            ((V t).eqn i) = 0) ∧
          aeval (fun o : Option ι => o.elim (∑ l, (c t l : K) * x l) x) (V t).Δ ≠ 0

def computableCoverExists : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ separatingCoverBound m s'

def coverFromCertificates : Prop :=
  checkCover_sound → checkCover_complete → checkCover_computable → computableCoverExists

def heightGapBound (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N k n : ℕ), isBoundedPolynomialFamily ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, ArithmeticCore.integerLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 8) →
      (∀ j, eval z (ρ j) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z D ∣ M →
      ArithmeticCore.integerLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : AuxiliaryTheory.CoordinateModels.WittPolynomials.CoordPolynomial (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
          P ∈ AuxiliaryTheory.CoordinateModels.WittPolynomials.weightAtMost p _ _ 1 k ∧
          R ∈ AuxiliaryTheory.CoordinateModels.WittPolynomials.weightAtMost p _ _ 1 k ∧
          P ∈ AuxiliaryTheory.CoordinateModels.WittPolynomials.weightAtMost p _ _ τ γ ∧
          AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) _
            (AuxiliaryTheory.CoordinateModels.WittPolynomials.integerWittPoint p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S]
            (x : AuxiliaryTheory.CoordinateModels.WittPolynomials.CoordinateFamily p ι S),
            (∀ j, aeval x (ρ j) = 0) → IsUnit ((aeval x D).coeff 0) →
            AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) _ x P =
              AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) _ x
                (AuxiliaryTheory.CoordinateModels.WittPolynomials.wittFrobeniusSubstitution p _ _ (X u) * R)) →
      ArithmeticCore.integerLogHeight (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def computableHeightGapExists : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ heightGapBound J₀

def heightGapFromCover : Prop :=
  computableHeightGap → computableCoverExists → computableHeightGapExists

end ArithmeticCore.AbelianHeights2
