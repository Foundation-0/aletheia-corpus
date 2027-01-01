import SieveMeasure

namespace Sieve
universe u
variable {S : Type u} [Membership S S]

def projects (M : Region S) (X I J U V : S) :=
  ∃ p, maps M p J I ∧ (∀ t s, atGraph p t s → intersect t X s) ∧
    ∀ B, M B → sub B I → (B ∈ U ↔ large J V (fun t => ∃ s, atGraph p t s ∧ s ∈ B))
def disintegrates (M : Region S) (X I J U V : S) :=
  ∃ Q, families M I J Q ∧
    large I U (fun s => ∃ w, atGraph Q s w ∧ large J w (fun t => intersect t X s)) ∧
    ∀ B, M B → sub B J → (B ∈ V ↔ large I U (fun s => ∃ w, atGraph Q s w ∧ B ∈ w))
def failure (M : Region S) (X Y : S) :=
  ∃ I J U V, quasi M X I U ∧ quasi M Y J V ∧ projects M X I J U V ∧
    ¬compare M I J U V ∧ ¬disintegrates M X I J U V
def tower (M : Region S) :=
  ∃ p : Form,
    let F := fun i a => ordinal M a ∧ pureSat M p [i,a]
    (∀ i, ordinal M i → one (F i)) ∧
    (∀ b, ordinal M b → ∃ i a, ordinal M i ∧ F i a ∧ b ∈ a) ∧
    (∀ i j a b, ordinal M j → i ∈ j → F i a → F j b → a ∈ b ∧ failure M a b) ∧
    ∀ b, ordinal M b → ∃ g, graph M g (inside b) ∧
      ∀ i t, atGraph g i t → ∃ a I U, F i a ∧ quasi M a I U ∧ pair a U t
def E (M : Region S) := ZF M → DC M → TA M → tower M

def comparesBases (M : Region S) (X Y : S) :=
  ∃ I J U V, quasi M X I U ∧ quasi M Y J V ∧ compare M I J U V
def theta (M : Region S) (b : S) :=
  ∃ t C, two M t ∧ words M t C ∧ ordinal M b ∧ inhabited b ∧ ¬surjects M C b ∧
    ∀ a, a ∈ b → inhabited a → surjects M C a
def successorCard (M : Region S) (a b : S) :=
  cardinal M b ∧ a ∈ b ∧ ∀ c, cardinal M c → a ∈ c → leOrd b c
def thetaPlus (M : Region S) : Nat → S → Prop
  | 0 => theta M
  | n+1 => fun b => ∃ a, thetaPlus M n a ∧ successorCard M a b
def Words (M : Region S) := ZF M → DC M → TA M →
  ∀ t g l, two M t → ordinal M g → ordinal M l → leOrd t g → leOrd g l →
    ∃ X Y, words M g X ∧ words M l Y ∧ (comparesBases M X Y ↔ surjects M X l) ∧
      (g = t → ∃ b, theta M b ∧ (comparesBases M X Y ↔ l ∈ b))
def Bare (M : Region S) := ZF M → DC M → TA M →
  ∀ b, (measurable M b ∨ ∃ n, thetaPlus M n b) →
    uncountable M b ∧ ∀ t, cardinal M t → b ∈ t → failure M b t

def uniform (W : Region S) (k U : S) := ultra W k U ∧ ∀ A, A ∈ U → equalSize W A k
def pattern (A U B : S) := collect B (fun i => ∃ T, atGraph A i T ∧ T ∈ U)
def patterns (W D : Region S) :=
  ∀ k, uncountable W k → regular W k →
    ∃ P A, power W k P ∧ maps W A k P ∧
    ∀ F, definable W D F → inhabited F → (∀ U, U ∈ F → uniform W k U) →
      ∃ s, maps W s P F ∧ ∀ B U, atGraph s B U → pattern A U B

def rankTable (W : Region S) (k R : S) :=
  graph W R (normal W k) ∧
    ∀ U a, atGraph R U a → ordinal W a ∧
      collect a (fun b => ∃ V c, atGraph R V c ∧ mitchell W k V U ∧ leOrd b c)
def trace (D : Region S) (k U T : S) :=
  D T ∧ collect T (fun x => x ∈ U ∧ D x ∧ sub x k)
def antichain (W : Region S) (k F : S) :=
  ∀ U V, U ∈ F → V ∈ F → U ≠ V → ¬mitchell W k U V ∧ ¬compare W k k U V
def many (W D : Region S) :=
  ∀ k, measurable W k →
    wellorder D (normal D k) (mitchell D k) ∧
    ∃ R P, rankTable W k R ∧ power W k P ∧
    ∀ U, normal W k U → ∃ T a F, trace D k U T ∧ normal D k T ∧
      nonprincipal T ∧ completeBelow D k T k ∧ atGraph R U a ∧ W F ∧
      collect F (fun V => normal W k V ∧ trace D k V T ∧ atGraph R V a) ∧
      embeds W P F ∧ antichain W k F

end Sieve
