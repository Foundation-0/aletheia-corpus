import SieveBounds

namespace Sieve
universe u
variable {S : Type u} [Membership S S]

def club (W : Region S) (X B : S) :=
  W B ∧ (∀ s, s ∈ B → sub s X ∧ countable W s) ∧
  (∀ s, sub s X → countable W s → ∃ t, t ∈ B ∧ sub s t) ∧
  ∀ f, seqOf W f (inside B) →
    (∀ i j s t, i ∈ j → atGraph f i s → atGraph f j t → sub s t) →
      ∃ u, u ∈ B ∧ collect u (fun x => ∃ i s, atGraph f i s ∧ x ∈ s)
def onClub (W : Region S) (X : S) (P : Region S) :=
  ∃ B, club W X B ∧ ∀ s, s ∈ B → P s
def clubFilter (W : Region S) (X A : S) :=
  W A ∧ (∀ s, s ∈ A → countable W s ∧ sub s X) ∧ onClub W X (inside A)

/- Bounded ordinal tests in the countable stationary tower. At a
   supercompact height, the GH comparisons are the forced comparisons.
   A constant test can be recognized by its constant predecessors. -/
def testAt (W : Region S) (d y f i : S) :=
  i ∈ d ∧ ∃ I, ct W i I ∧ maps W f I y
def probe (W : Region S) (d y f : S) := ∃ i, testAt W d y f i
def gh (W : Region S) (d y f g : S) (R : S → S → Prop) :=
  ∃ i j l, testAt W d y f i ∧ testAt W d y g j ∧ l ∈ d ∧ leOrd i l ∧ leOrd j l ∧
    onClub W l (fun s => ∃ a b u v, intersect s i a ∧ intersect s j b ∧
        atGraph f a u ∧ atGraph g b v ∧ R u v)
def constantStep (W : Region S) (d y H f : S) :=
  probe W d y f ∧
    ∀ g, probe W d y g → ¬gh W d y g f (· ∉ ·) →
      ∃ h, h ∈ H ∧ probe W d y h ∧ gh W d y h f (· ∈ ·) ∧ ¬gh W d y g h (· ≠ ·)
def stable (W : Region S) (d y f : S) :=
  probe W d y f ∧ ∀ H, W H → (∀ g, constantStep W d y H g → g ∈ H) → f ∈ H
def canonicalSet (W : Region S) (y A : S) :=
  W A ∧ sub A y ∧
    ∀ d, supercompact W d → y ∈ d → ∀ f i, testAt W d y f i → stable W d y f →
      (onClub W i (fun s => ∃ a, atGraph f s a ∧ a ∈ A) ∨
       onClub W i (fun s => ∃ a, atGraph f s a ∧ a ∉ A))

def hullSeed (W : Region S) (C T : S) :=
  W T ∧ trans T ∧ C ∈ T ∧ ∀ B, W B → trans B → C ∈ B → sub T B
def definableSub (W P : Region S) (X A : S) :=
  W A ∧ ∃ a p, params (inside X) a ∧
    collect A (fun x => x ∈ X ∧ Sat (inside X) P p (x::a))
def constructible (W : Region S) (C : S) (P : Region S) (x : S) :=
  W x ∧ ∃ a h b, ordinal W a ∧ graph W h (fun i => leOrd i a) ∧
    atGraph h a b ∧ x ∈ b ∧
    ∀ i Z, atGraph h i Z →
      (empty i → hullSeed W C Z) ∧
      (∀ j Y, suc j i → atGraph h j Y → collect Z (definableSub W P Y)) ∧
      (limit i → collect Z (fun t => ∃ j Y, j ∈ i ∧ atGraph h j Y ∧ t ∈ Y))
def N (W : Region S) : Region S :=
  fun x => ∃ y C, ordinal W y ∧ W C ∧ collect C (canonicalSet W y) ∧
    constructible W C (clubFilter W C) x

def A (V : Region S) := initial V → ∃ w, ctm V w ∧
  extenders (inside w) ∧ ordinalGames (inside w) (OD (inside w))
def companion (W D : Region S) :=
  extenders W ∧ ordinalGames W (OD W) ∧ inner W D ∧ ZF D ∧ DC D ∧
    payoffClosure W D (OD W) ∧ listClosure W D ∧ jointWin W D
def B (V : Region S) := initial V → ∃ w, ctm V w ∧ companion (inside w) (N (inside w))
def Gconclusion (W D : Region S) := many W D ∧ UA D ∧ ¬UA W
def G (V : Region S) := initial V → ∃ w, ctm V w ∧ Gconclusion (inside w) (N (inside w))
structure Together (W D : Region S) : Prop where
  big : extenders W
  paramGames : ordinalGames W (ODseq W)
  inclusion : inner W D
  ax : ZF D
  dc : DC D
  ta : TA D
  bigInside : extenders D
  contains : payoffClosure W D (ODseq W)
  sequences : listClosure W D
  winners : allWinners W D
  ordinalUA : UA D
  wellorders : orders D
  unique : uniqueness D
  projectionTower : tower D
  failsUA : ¬UA W
  fibers : many W D

def Joint (V : Region S) :=
  initial V → ∃ w, ctm V w ∧ Together (inside w) (N (inside w))
def SameWitness (V : Region S) := initial V → ∃ w, ctm V w ∧
  let W := inside w
  let D := N W
  Together W D ∧ companion W D ∧ patterns W D ∧ Words D ∧ Bare D

end Sieve
