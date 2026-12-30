module
public import AbcConjecture.NumberFields.Vojta.Effective.Bound

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities
open MvPolynomial

structure Based : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Type
  [fintype : Fintype τ]
  y : τ → K
  indep : AlgebraicIndependent ℚ y

attribute [instance] Based.field Based.charZero Based.fintype

def Based.Fam (E : Based) (g : ℕ) {ι : Type} [Fintype ι] (w : ι → E.K) : Prop :=
  Fintype.card E.τ ≤ g ∧ Fintype.card ι ≤ g ∧ ∀ l, AlgOfSize g E.y (w l)

abbrev gen {ι K : Type} [Field K] [CharZero K] (w : ι → K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ (Set.range w)

namespace Size
variable (G : ℕ → ℕ)

def AddMul : Prop := ∀ (E : Based) (g : ℕ) (a b : E.K), AlgOfSize g E.y a → AlgOfSize g E.y b →
  AlgOfSize (G g) E.y (a + b) ∧ AlgOfSize (G g) E.y (a * b) ∧ AlgOfSize (G g) E.y (-a) ∧ AlgOfSize (G g) E.y a⁻¹ ∧
    (∀ i, AlgOfSize (G g) E.y (E.y i)) ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) E.y (m : E.K)

def Rational : Prop := ∀ (E : Based) (g : ℕ) (ι : Type),
  (∀ (w : ι → E.K) (x : E.K), (∀ l, AlgOfSize g E.y (w l)) → QuotOfSize g w x → AlgOfSize (G g) E.y x) ∧
  ∀ [Fintype ι] [DecidableEq ι] (M : Matrix ι ι E.K), Fintype.card ι ≤ g → (∀ i j, AlgOfSize g E.y (M i j)) →
    AlgOfSize (G g) E.y M.det

def Count : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.Fam g z →
  Fintype.card E.τ < Fintype.card ι → Exceptional (G g) z

def Dependent : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), E.Fam g z →
  ¬ AlgebraicIndependent ℚ z → Exceptional (G g) z

def DependentOver : Prop := ∀ (E : Based) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.Fam g c → E.Fam g z → ¬ AlgebraicIndependent (gen c) z → ∃ P : MvPolynomial (γ ⊕ ι) ℤ, Bounded (G g) P ∧
    aeval (Sum.elim c z) P = 0 ∧ ∃ i, aeval (Sum.elim c z) (pderiv (.inr i) P) ≠ 0

def PolyRoot : Prop := ∀ (g : ℕ) (τ : Type) [Fintype τ] (W : Polynomial (MvPolynomial τ ℤ)) (q : MvPolynomial τ ℤ),
  Fintype.card τ ≤ g → W.Monic → BoundedPoly g W → W.eval q = 0 → Bounded (G g) q

def QuotBase : Prop := ∀ (E : Based) (g : ℕ) (x : E.K), Fintype.card E.τ ≤ g → x ∈ gen E.y → AlgOfSize g E.y x →
  QuotOfSize (G g) E.y x

def Cramer : Prop := ∀ (E : Based) (g : ℕ) (L : IntermediateField ℚ E.K) (μ ι : Type) [Fintype ι] (A : μ → ι → E.K)
  (b : μ → E.K), Fintype.card ι ≤ g → (∀ m, (b m ∈ L ∧ AlgOfSize g E.y (b m)) ∧ ∀ j, A m j ∈ L ∧ AlgOfSize g E.y (A m j)) →
  (∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m

def SpanAbove : Prop := ∀ (E : Based) (g : ℕ) (L : IntermediateField ℚ E.K) (ι : Type) [Fintype ι] (z : ι → E.K)
  (x : E.K), (∀ i, E.y i ∈ L) → E.Fam g z → AlgOfSize g E.y x → x ∈ Submodule.span L (Set.range z) →
    ∃ c : ι → E.K, (∀ j, c j ∈ L ∧ AlgOfSize (G g) E.y (c j)) ∧ x = ∑ j, c j * z j

def Quot : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (x : E.K), E.Fam g w →
  AlgOfSize g E.y x → x ∈ gen w → QuotOfSize (G g) w x

def Span : Prop := ∀ (E : Based) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K),
  E.Fam g c → E.Fam g z → AlgOfSize g E.y x → x ∈ Submodule.span (gen c) (Set.range z) →
    ∃ a : ι → E.K, (∀ j, a j ∈ gen c ∧ AlgOfSize (G g) E.y (a j)) ∧ x = ∑ j, a j * z j

def Simple : Prop := ∀ (E : Based) (g : ℕ) (x : E.K), AlgOfSize g E.y x → ∃ P : MvPolynomial (Option E.τ) ℤ,
  Bounded (G g) P ∧ aeval (fun o : Option E.τ => o.elim x E.y) P = 0 ∧
    aeval (fun o : Option E.τ => o.elim x E.y) (pderiv none P) ≠ 0

def Deriv : Prop := ∀ (E : Based) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K), E.Fam g (fun i => D (E.y i)) →
  AlgOfSize g E.y x → AlgOfSize (G g) E.y (D x)

def Norm : Prop := ∀ (E : Based) (g : ℕ) (ι : Type) (w : ι → E.K) (T : E.τ → ι) (h : MvPolynomial ι ℤ), w ∘ T = E.y →
  (∀ l, AlgOfSize g E.y (w l)) → Bounded g h → aeval w h ≠ 0 → ∃ H : MvPolynomial E.τ ℤ, H ≠ 0 ∧ Bounded (G g) H ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h = 0 → aeval (w' ∘ T) H = 0

def PolyRelation : Prop := ∀ (g : ℕ) (ι : Type) [Fintype ι] (f : Option ι → MvPolynomial ι ℤ), Fintype.card ι ≤ g →
  (∀ o, Bounded g (f o)) → Exceptional (G g) f

def LowestForm : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (h : MvPolynomial ι ℤ) (g : ℕ), EtaleAt T ρ x →
  Exceptional g (fun o : Option ι => o.elim h fun i => if i ∈ T then X i else ρ i) →
    AlgOfSize g (fun t : T => x t) (aeval x h)

def Etale : Prop := ∀ (g : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F), Fintype.card ι ≤ g → (∀ i ∉ T, Bounded g (ρ i)) → EtaleAt T ρ x →
    ∀ l, AlgOfSize (G g) (fun t : T => x t) (x l)

def Normalisation : Prop := ∀ (E : Based) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K),
  E.Fam g c → E.Fam g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.Fam (G g) (fun k => ∑ i, ℓ k i * z i) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def MinpolyDegree : Prop := ∀ (κ K ι : Type) [Field κ] [Field K] [Algebra κ K] [Finite ι] (z : ι → K) (x : K) (g : ℕ)
  (P : MvPolynomial (Option ι) κ), AlgebraicIndependent κ z → IsIntegral (Algebra.adjoin κ (Set.range z)) x → P ≠ 0 →
  P.totalDegree ≤ g → aeval (fun o : Option ι => o.elim x z) P = 0 →
    ∃ W : Polynomial (MvPolynomial ι κ), W.Monic ∧ W.natDegree ≤ g ∧ (∀ k, (W.coeff k).totalDegree ≤ g) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Integral : Prop := ∀ (E : Based) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (z : ι → E.K)
  (x : E.K), E.Fam g c → E.Fam g z → AlgOfSize g E.y x → IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x →
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G g ∧
      (∀ k, (W.coeff k).totalDegree ≤ G g ∧ ∀ a, AlgOfSize (G g) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0

def Primitive : Prop := ∀ (E : Based) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K),
  E.Fam g c → E.Fam g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ ϑ ∈ gen w, AlgOfSize (G g) E.y ϑ ∧
    IsAlgebraic (gen c) ϑ ∧ (minpoly (gen c) ϑ).natDegree ≤ G g ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {ϑ}

def Laws : Prop := AddMul G ∧ Rational G ∧ Dependent G ∧ DependentOver G ∧ Quot G ∧ Span G ∧ Simple G ∧ Deriv G ∧
  Norm G ∧ Etale G ∧ Integral G ∧ Primitive G

def AddMulOf : Prop := ∀ G G', Lift G G' → AddMul G'
def RationalOf : Prop := ∀ G G', Jump 1 G G' → AddMul G → Rational G'
def CountOf : Prop := ∀ G G', Lift G G' → Count G'
def DependentOf : Prop := ∀ G G', Lift G G' → AddMul G → Count G → Dependent G'
def DependentOverOf : Prop := ∀ G G', Lift G G' → Dependent G → DependentOver G'
def PolyRootOf : Prop := ∀ G G', Lift G G' → PolyRoot G'
def QuotBaseOf : Prop := ∀ G G', Lift G G' → PolyRoot G → QuotBase G'
def CramerOf : Prop := ∀ G G', Lift G G' → AddMul G → Rational G → Cramer G'
def SpanAboveOf : Prop := ∀ G G', Lift G G' → AddMul G → Cramer G → SpanAbove G'
def QuotOf : Prop := ∀ G G', Lift G G' → Rational G → Dependent G → QuotBase G → SpanAbove G → Quot G'
def SpanOf : Prop := ∀ G G', Lift G G' → AddMul G → Rational G → Dependent G → Cramer G → SpanAbove G → Quot G → Span G'
def SimpleOf : Prop := ∀ G G', Lift G G' → Simple G'
def DerivOf : Prop := ∀ G G', Lift G G' → AddMul G → Rational G → Simple G → Deriv G'
def NormOf : Prop := ∀ G G', Lift G G' → Rational G → Norm G'
def PolyRelationOf : Prop := ∀ G G', Lift G G' → Count G → PolyRelation G'
def EtaleOf : Prop := ∀ G G', Lift G G' → LowestForm → PolyRelation G → Etale G'
def NormalisationOf : Prop := ∀ G G', Jump 1 G G' → AddMul G → DependentOver G → Normalisation G'
def IntegralOf : Prop := ∀ G G', Lift G G' → MinpolyDegree → Rational G → DependentOver G → Span G →
  Normalisation G → Integral G'
def PrimitiveOf : Prop := ∀ G G', Lift G G' → Rational G → DependentOver G → Primitive G'

def LawsOf : Prop := AddMulOf → RationalOf → CountOf → DependentOf → DependentOverOf → PolyRootOf → QuotBaseOf →
  CramerOf → SpanAboveOf → QuotOf → SpanOf → SimpleOf → DerivOf → NormOf → PolyRelationOf → LowestForm → EtaleOf →
  NormalisationOf → MinpolyDegree → IntegralOf → PrimitiveOf → ∀ G G', Jump 3 G G' → Laws G'

end Size
end AbcNumberFields.V.EffectiveHeightInequalities
