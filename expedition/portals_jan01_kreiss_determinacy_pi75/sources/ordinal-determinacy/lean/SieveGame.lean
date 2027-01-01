import SieveBase

namespace Sieve
universe u
variable {S : Type u} [Membership S S]

inductive Side where | first | second

def movesAt (s : Side) (i : S) :=
  ∃ n : Nat, numeral n i ∧ (if n % 2 = 0 then Side.first else .second) = s
def awarded (s : Side) (A x : S) := x ∈ A ↔ s = .first
def game (M : Region S) (X A : S) :=
  M X ∧ inhabited X ∧ M A ∧ ∀ x, x ∈ A → isPlay M X x
def history (M : Region S) (X : S) (s : Side) (h : S) :=
  ∃ i, M i ∧ movesAt s i ∧ maps M h i X

def ordinary (M : Region S) (X A : S) (s : Side) :=
  ∃ σ, graph M σ (history M X s) ∧ (∀ h a, atGraph σ h a → a ∈ X) ∧
    ∀ x, isPlay M X x →
      (∀ i a h, atGraph x i a → movesAt s i → restricts M x i h → atGraph σ h a) →
      awarded s A x

/- The table allows a nonempty set of (move,next state) pairs.
   The referee chooses one. At opponent turns the state is carried forward. -/
def transition (R h b x c : S) :=
  ∃ p q, pair h b p ∧ pair x c q ∧ atGraph R p q
def referee (M : Region S) (X A : S) (s : Side) :=
  ∃ B b R, M B ∧ b ∈ B ∧ M R ∧
   (∀ h t, history M X s h → t ∈ B →
     ∃ a u, a ∈ X ∧ u ∈ B ∧ transition R h t a u) ∧
   ∀ x r, isPlay M X x → isPlay M B r → (∃ i, empty i ∧ atGraph r i b) →
     (∀ i j t u a, suc i j → atGraph r i t → atGraph r j u → atGraph x i a →
       ((movesAt s i → ∀ h, restricts M x i h → transition R h t a u) ∧
        (¬movesAt s i → t = u))) → awarded s A x

def determined (M : Region S) (X A : S) := ∃ s, ordinary M X A s
def TA (M : Region S) := ∀ X A, game M X A → ∃ s, referee M X A s
def AD (M : Region S) := ∀ n A, omega M n → game M n A → determined M n A
def ordinalGames (M P : Region S) :=
  ∀ l A, ordinal M l → game M l A → P A → determined M l A
def jointWin (W D : Region S) :=
  ∀ X A, game D X A → ∃ s, referee D X A s ∧ ordinary W X A s
def allWinners (W D : Region S) :=
  ∀ X A, game D X A → ∀ s, referee D X A s → ordinary W X A s
def payoffClosure (W D P : Region S) :=
  ∀ l A, ordinal W l → game W l A → P A → D A
def listClosure (W D : Region S) := ∀ s, seqOf W s D → D s
def sameOrd (W D : Region S) := ∀ a, ordinal W a ↔ ordinal D a
def inner (W D : Region S) := (∀ x, D x → W x) ∧ sameOrd W D ∧ closed D
def ctm (V : Region S) (w : S) := countable V w ∧ trans w ∧ ZFC (inside w)

def unionLarge (M : Region S) (I B : S) :=
  ∃ A, game M I A ∧
    (∀ x, isPlay M I x → (x ∈ A ↔
      ¬∃ t, t ∈ B ∧ collect t (fun z => ∃ i a, atGraph x i a ∧ z ∈ a))) ∧
    referee M I A .second

end Sieve
