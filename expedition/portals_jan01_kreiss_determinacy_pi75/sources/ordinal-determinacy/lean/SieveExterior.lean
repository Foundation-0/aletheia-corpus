import SieveMartin

namespace Sieve
universe u
variable {S : Type u} [Membership S S]

def finiteLength (M : Region S) (i : S) := ∃ n, omega M n ∧ i ∈ n
def node (T s t : S) := atGraph T s t
def tree (M : Region S) (X Z T : S) :=
  M T ∧ (∀ p, p ∈ T → ∃ i s t, finiteLength M i ∧ maps M s i X ∧
    maps M t i Z ∧ pair s t p) ∧
  ∀ i j s t a b, maps M s i X → node T s t → j ∈ i →
    restricts M s j a → restricts M t j b → node T a b
def projectsTree (M : Region S) (Z T x : S) :=
  ∃ u, isPlay M Z u ∧ ∀ i, finiteLength M i →
    ∃ s t, restricts M x i s ∧ restricts M u i t ∧ node T s t

/- Nice names for sequences with ground-model letters. P is the set of
   forcing conditions and L the extension relation, stronger on the left. -/
def forcing (M : Region S) (P L : S) :=
  M P ∧ inhabited P ∧ tests M P P L ∧ (∀ p, p ∈ P → atGraph L p p) ∧
    (∀ p q r, atGraph L p q → atGraph L q r → atGraph L p r) ∧
    ∀ p q, atGraph L p q → atGraph L q p → p = q
def reads (L a p i x : S) := ∃ q z, atGraph L p q ∧ atGraph a q z ∧ pair i x z
def name (M : Region S) (L p X a : S) :=
  M a ∧ ∀ i, finiteLength M i →
    (∀ q, atGraph L q p → ∃ r x, atGraph L r q ∧ x ∈ X ∧ reads L a r i x) ∧
    ∀ q x y, atGraph L q p → reads L a q i x → reads L a q i y → x = y
def decides (L a p s : S) := ∀ i x, atGraph s i x → reads L a p i x
def forcesBranch (M : Region S) (L p X Z T a b : S) :=
  name M L p X a ∧ name M L p Z b ∧
    ∀ i q, finiteLength M i → atGraph L q p →
      ∃ r s t, atGraph L r q ∧ maps M s i X ∧ maps M t i Z ∧
        decides L a r s ∧ decides L b r t ∧ node T s t
def partition (M : Region S) (P L X Y Z T U : S) :=
  ∀ p a, p ∈ P → name M L p X a →
    (¬∃ b c, forcesBranch M L p X Y T a b ∧ forcesBranch M L p X Z U a c) ∧
    ∀ q, atGraph L q p → ∃ r, atGraph L r q ∧
      ((∃ b, forcesBranch M L r X Y T a b) ∨ ∃ c, forcesBranch M L r X Z U a c)
def complementing (M : Region S) (X A m : S) :=
  ∃ Y Z T U, ordinal M Y ∧ ordinal M Z ∧ tree M X Y T ∧ tree M X Z U ∧
    (∀ x, isPlay M X x → (projectsTree M Y T x ↔ x ∈ A) ∧
      (projectsTree M Z U x ↔ x ∉ A)) ∧
    ∀ P L, forcing M P L → embeds M P m → partition M P L X Y Z T U
def lengthSet (M : Region S) (Z i I : S) := M I ∧ collect I (fun t => maps M t i Z)
def labels (M : Region S) (X Z h k : S) :=
  graph M h (fun s => ∃ i, finiteLength M i ∧ maps M s i X) ∧
  (∀ s U i, atGraph h s U → maps M s i X →
    ∃ I, lengthSet M Z i I ∧ measure M I U ∧ completeBelow M I U k) ∧
  ∀ s t i j U V, atGraph h s U → atGraph h t V → maps M s i X → j ∈ i →
    restricts M s j t →
      ∃ I J, lengthSet M Z i I ∧ lengthSet M Z j J ∧
        ∀ B, M B → sub B J → (B ∈ V ↔ large I U (fun u => ∃ v, v ∈ B ∧ restricts M u j v))
def towerWF (M : Region S) (Z h x : S) :=
  ∀ f, seqOf M f M →
    (∀ i B, atGraph f i B → ∃ s U, restricts M x i s ∧ atGraph h s U ∧ B ∈ U) →
      ∃ u, isPlay M Z u ∧ ∀ i B, atGraph f i B → ∃ t, t ∈ B ∧ restricts M u i t
def homogeneous (M : Region S) (X A k : S) :=
  ∃ Z T h, M Z ∧ tree M X Z T ∧ labels M X Z h k ∧
    (∀ s U, atGraph h s U → ∃ B, B ∈ U ∧ ∀ t, t ∈ B → node T s t) ∧
    ∀ x, isPlay M X x → (projectsTree M Z T x ↔ x ∈ A) ∧ (towerWF M Z h x ↔ x ∈ A)
def F (V : Region S) := ZFC V → properClass V (supercompact V) →
  ∀ X A, N V X → N V A → game V X A →
    (∀ m, ordinal V m → complementing V X A m) ∧ determined V X A ∧
    properClass V (fun k => cardinal V k ∧ homogeneous V X A k)

end Sieve
