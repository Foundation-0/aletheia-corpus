import SieveGame

namespace Sieve
universe u
variable {S : Type u} [Membership S S]

def large (I U : S) (P : Region S) := ∃ A, A ∈ U ∧ collect A (fun x => x ∈ I ∧ P x)
def ultra (M : Region S) (I U : S) :=
  M I ∧ M U ∧ I ∈ U ∧ (∀ A, A ∈ U → sub A I ∧ inhabited A) ∧
  (∀ A B, A ∈ U → B ∈ U → large I U (fun x => x ∈ A ∧ x ∈ B)) ∧
  (∀ A B, A ∈ U → M B → sub A B → sub B I → B ∈ U) ∧
  (∀ A, M A → sub A I → A ∈ U ∨ large I U (fun x => x ∉ A))
def completeAt (M : Region S) (I U X : S) :=
  ∀ f, maps M f X U → large I U (fun i => ∀ x A, atGraph f x A → i ∈ A)
def measure (M : Region S) (I U : S) :=
  ultra M I U ∧ ∃ n, omega M n ∧ completeAt M I U n
def nonprincipal (U : S) := ∀ A, A ∈ U → ¬∃ x, collect A (· = x)
def completeBelow (M : Region S) (I U k : S) := ∀ i, i ∈ k → completeAt M I U i
def measurable (M : Region S) (k : S) :=
  uncountable M k ∧ ∃ U, ultra M k U ∧ nonprincipal U ∧ completeBelow M k U k
def diagonal (M : Region S) (X I U : S) :=
  ∀ f, maps M f X U → large I U (fun i => ∀ x A, x ∈ i → atGraph f x A → i ∈ A)
def normal (M : Region S) (k U : S) :=
  measure M k U ∧ (∀ x, x ∈ k → large k U (fun i => x ∈ i)) ∧ diagonal M k k U
def fineNormal (M : Region S) (X I U : S) :=
  measure M I U ∧ (∀ x, x ∈ X → large I U (fun i => x ∈ i)) ∧ diagonal M X I U
def quasi (M : Region S) (X I U : S) :=
  ct M X I ∧ M U ∧ collect U (fun B => M B ∧ sub B I ∧ unionLarge M I B)
def uniqueness (M : Region S) :=
  ∀ X, M X → ∃ I U, quasi M X I U ∧ fineNormal M X I U ∧
    ∀ V, fineNormal M X I V → V = U
def supercompact (M : Region S) (k : S) :=
  uncountable M k ∧ ∀ l, ordinal M l → leOrd k l →
    ∃ I U, M I ∧ collect I (fun x => M x ∧ sub x l ∧ ∃ b, b ∈ k ∧ embeds M x b) ∧
      fineNormal M l I U ∧ completeBelow M I U k

def tests (M : Region S) (I J E : S) :=
  M E ∧ ∀ p, p ∈ E → ∃ i j, i ∈ I ∧ j ∈ J ∧ pair i j p
def families (M : Region S) (I J Q : S) := fn M Q I (measure M J)
def productRule (M : Region S) (I J U V : S) (q r : S → S → Prop) :=
  ∀ E, tests M I J E →
    (large I U (fun i => ∃ w, q i w ∧ large J w (fun j => atGraph E i j)) ↔
     large J V (fun j => ∃ w, r j w ∧ large I w (fun i => atGraph E i j)))
def productTest (M : Region S) (I J U V : S) :=
  ∃ Q P, families M I J Q ∧ families M J I P ∧
    productRule M I J U V (atGraph Q) (atGraph P)
def commutes (M : Region S) (I J U V : S) :=
  productRule M I J U V (fun _ w => w = V) (fun _ w => w = U)

/- Second ultrapower via the flattened sum measure. The base projection
   determines the second map. The diagonal composites are constants. -/
def sumPresentation (M : Region S) (I U T H : S) :=
  ∃ Y Q, graph M Y (inside I) ∧ graph M Q (inside I) ∧
    (∀ i y q, atGraph Y i y → atGraph Q i q → measure M y q) ∧
    M T ∧ collect T (fun p => ∃ i y z, atGraph Y i y ∧ z ∈ y ∧ pair i z p) ∧
    measure M T H ∧ ∀ B, M B → sub B T →
      (B ∈ H ↔ large I U (fun i => ∃ y q, atGraph Y i y ∧ atGraph Q i q ∧
        large y q (fun z => atGraph B i z)))
def rep (M : Region S) (I f : S) := graph M f (inside I)
def modulo (I U f g : S) (R : S → S → Prop) :=
  large I U (fun i => ∃ x y, atGraph f i x ∧ atGraph g i y ∧ R x y)
def equivRep (I U f g : S) := modulo I U f g Eq
def memberRep (I U f g : S) := modulo I U f g (· ∈ ·)
def constant (M : Region S) (I f x : S) := rep M I f ∧ ∀ i, i ∈ I → atGraph f i x
/-- A correspondence on representatives, bijective on classes. No selection of representatives. -/
def overConstants (M : Region S) (T H T' H' : S) :=
  ∃ R : S → S → Prop,
    (∀ f g, R f g → rep M T f ∧ rep M T' g) ∧
    (∀ f, rep M T f → ∃ g, R f g) ∧ (∀ g, rep M T' g → ∃ f, R f g) ∧
    (∀ f g h k, R f g → R h k →
      (equivRep T H f h ↔ equivRep T' H' g k) ∧
      (memberRep T H f h ↔ memberRep T' H' g k)) ∧
    ∀ x, M x → ∃ f g, constant M T f x ∧ constant M T' g x ∧ R f g
def compare (M : Region S) (I J U V : S) :=
  ∃ T H T' H', sumPresentation M I U T H ∧ sumPresentation M J V T' H' ∧
    overConstants M T H T' H'
def criterion (M : Region S) :=
  ∀ I J U V, measure M I U → measure M J V → (compare M I J U V ↔ productTest M I J U V)
def UA (M : Region S) :=
  ∀ l, ordinal M l → ∀ U V, measure M l U → measure M l V → compare M l l U V

def ketonen (M : Region S) (l U V : S) :=
  ∃ F, families M l l F ∧ ∀ A, M A → sub A l →
    (A ∈ U ↔ large l V (fun i => ∃ w B, atGraph F i w ∧ B ∈ w ∧ intersect A i B))
def cutClass (k V f A : S) := large k V (fun i => ∃ B, atGraph f i B ∧ intersect A i B)
def mitchell (M : Region S) (k U V : S) :=
  ∃ g, rep M k g ∧ ∀ f, rep M k f →
    (memberRep k V f g ↔ ∃ A, A ∈ U ∧ cutClass k V f A)
def wellorder (M P : Region S) (R : S → S → Prop) :=
  (∀ a, P a → ¬R a a) ∧
  (∀ a b c, P a → P b → P c → R a b → R b c → R a c) ∧
  (∀ a b, P a → P b → a ≠ b → R a b ∨ R b a) ∧
  ∀ B, M B → inhabited B → (∀ a, a ∈ B → P a) →
    ∃ a, a ∈ B ∧ ∀ b, b ∈ B → ¬R b a
def orders (M : Region S) :=
  (∀ l, ordinal M l → wellorder M (measure M l) (ketonen M l)) ∧
  ∀ k, cardinal M k → wellorder M (normal M k) (mitchell M k)
def leastPoint (l U s a : S) :=
  let good := fun i => i ∈ l ∧ ∀ A, A ∈ U → A ∈ s → i ∈ A
  good a ∧ ∀ i, i ∈ a → ¬good i
def leastComparison (M : Region S) :=
  ∀ l U V, ordinal M l → measure M l U → measure M l V →
    ∃ P I Q, power M l P ∧ quasi M P I Q ∧
      (ketonen M l U V ↔ large I Q (fun s =>
        ∃ a b, leastPoint l U s a ∧ leastPoint l V s b ∧ a ∈ b))
def agreement (M : Region S) :=
  ∀ k U V, cardinal M k → normal M k U → normal M k V →
    (mitchell M k U V ↔ ketonen M k U V)

def C (M : Region S) := ZF M → DC M → TA M →
  UA M ∧ uniqueness M ∧ orders M ∧ agreement M ∧ leastComparison M

end Sieve
