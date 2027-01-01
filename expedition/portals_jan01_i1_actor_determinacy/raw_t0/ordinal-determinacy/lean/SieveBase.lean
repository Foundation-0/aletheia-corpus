import Init

/- An interpretation of pure set theory inside a membership structure.
   A region picks out a universe. Lists of parameters are metasyntax.
   Every first-order graph, sequence and relation below is a set code. -/
namespace Sieve
universe u
abbrev Region (S : Type u) := S → Prop
variable {S : Type u} [Membership S S]

def collect (a : S) (P : Region S) := ∀ z, z ∈ a ↔ P z
def sub (a b : S) := ∀ z, z ∈ a → z ∈ b
def inhabited (a : S) := ∃ z, z ∈ a
def empty (a : S) := ∀ z, z ∉ a
def trans (a : S) := ∀ b, b ∈ a → sub b a
def inside (a : S) : Region S := fun x => x ∈ a
def closed (M : Region S) := ∀ x, M x → ∀ y, y ∈ x → M y
def ordinal (M : Region S) (x : S) := M x ∧ trans x ∧ ∀ y, y ∈ x → trans y
def leOrd (a b : S) := a = b ∨ a ∈ b
def suc (a b : S) := collect b (fun x => x = a ∨ x ∈ a)
def limit (a : S) := inhabited a ∧ ∀ x, x ∈ a → ∃ y, y ∈ a ∧ x ∈ y
def omega (M : Region S) (n : S) := ordinal M n ∧ limit n ∧ ∀ x, x ∈ n → ¬ limit x
def numeral : Nat → S → Prop
  | 0 => empty
  | n+1 => fun a => ∃ b, numeral n b ∧ suc b a
def two (M : Region S) (a : S) := M a ∧ numeral 2 a
def pair (x y p : S) :=
  ∃ a b, collect a (· = x) ∧ collect b (fun t => t = x ∨ t = y) ∧
    collect p (fun t => t = a ∨ t = b)
def atGraph (f x y : S) := ∃ p, p ∈ f ∧ pair x y p
def one (P : Region S) := ∃ x, P x ∧ ∀ y, P y → y = x
def graph (M : Region S) (f : S) (D : Region S) :=
  M f ∧ (∀ p, p ∈ f → ∃ i y, D i ∧ pair i y p) ∧
  ∀ i, D i → one (atGraph f i)
def fn (M : Region S) (f X : S) (P : Region S) :=
  graph M f (inside X) ∧ ∀ i y, atGraph f i y → P y
def maps (M : Region S) (f X Y : S) := fn M f X (inside Y)
def inj (f : S) := ∀ i j y, atGraph f i y → atGraph f j y → i = j
def onto (f Y : S) := ∀ y, y ∈ Y → ∃ i, atGraph f i y
def embeds (M : Region S) (X Y : S) := ∃ f, maps M f X Y ∧ inj f
def surjects (M : Region S) (X Y : S) := ∃ f, maps M f X Y ∧ onto f Y
def equalSize (M : Region S) (X Y : S) := ∃ f, maps M f X Y ∧ inj f ∧ onto f Y
def countable (M : Region S) (X : S) := M X ∧ ∃ n, omega M n ∧ embeds M X n
def cardinal (M : Region S) (k : S) := ordinal M k ∧ ∀ i, i ∈ k → ¬ equalSize M i k
def uncountable (M : Region S) (k : S) := cardinal M k ∧ ¬ countable M k
def regular (M : Region S) (k : S) :=
  ∀ i, i ∈ k → ∀ f, maps M f i k → ∃ b, b ∈ k ∧ ∀ j y, atGraph f j y → y ∈ b
def power (M : Region S) (X P : S) := M P ∧ collect P (fun x => M x ∧ sub x X)
def ct (M : Region S) (X I : S) := M I ∧ collect I (fun x => countable M x ∧ sub x X)
def intersect (X Y Z : S) := collect Z (fun t => t ∈ X ∧ t ∈ Y)
def productSet (M : Region S) (X Y Z : S) :=
  M Z ∧ collect Z (fun p => ∃ x y, x ∈ X ∧ y ∈ Y ∧ pair x y p)
def seqOf (M : Region S) (s : S) (P : Region S) := ∃ n, omega M n ∧ fn M s n P
def isPlay (M : Region S) (X x : S) := seqOf M x (inside X)
def words (M : Region S) (X Y : S) := M Y ∧ collect Y (isPlay M X)
def restricts (M : Region S) (f i g : S) :=
  graph M g (inside i) ∧ ∀ j, j ∈ i → ∀ x, atGraph g j x ↔ atGraph f j x
def cumulative (M : Region S) (a X : S) :=
  ordinal M a ∧ M X ∧ ∃ h, graph M h (fun i => leOrd i a) ∧ atGraph h a X ∧
    ∀ i t, atGraph h i t →
      collect t (fun x => M x ∧ ∃ j s, j ∈ i ∧ atGraph h j s ∧ sub x s)

/-- Bound variables are pushed onto the front of the assignment.
    The optional unary predicate is interpreted as empty for pure ∈-formulas. -/
inductive Form where
  | eq (i j : Nat)
  | mem (i j : Nat)
  | mark (i : Nat)
  | neg (p : Form)
  | and (p q : Form)
  | ex (p : Form)

def Sat (M P : Region S) : Form → List S → Prop
  | .eq i j, a => ∃ x, a[i]? = some x ∧ a[j]? = some x
  | .mem i j, a => ∃ x y, a[i]? = some x ∧ a[j]? = some y ∧ x ∈ y
  | .mark i, a => ∃ x, a[i]? = some x ∧ P x
  | .neg p, a => ¬ Sat M P p a
  | .and p q, a => Sat M P p a ∧ Sat M P q a
  | .ex p, a => ∃ x, M x ∧ Sat M P p (x :: a)

def pureSat (M : Region S) := Sat M (fun _ => False)
def params (M : Region S) (a : List S) := ∀ x, x ∈ a → M x
def definedBy (M : Region S) (a : List S) (x : S) :=
  M x ∧ params M a ∧ ∃ p, ∀ y, M y → (pureSat M p (y :: a) ↔ y = x)
def definable (M P : Region S) (x : S) := ∃ a, params P a ∧ definedBy M a x
def OD (M : Region S) := definable M (ordinal M)
def ODseq (M : Region S) (x : S) :=
  ∃ s a, seqOf M s (ordinal M) ∧ params (ordinal M) a ∧ definedBy M (s :: a) x

def separation (M : Region S) :=
  ∀ (p : Form) a, params M a → ∀ X, M X →
    ∃ Y, M Y ∧ collect Y (fun x => x ∈ X ∧ pureSat M p (x :: a))
def replacement (M : Region S) :=
  ∀ (p : Form) a, params M a → ∀ X, M X →
    (∀ x, x ∈ X → one (fun y => M y ∧ pureSat M p (y :: x :: a))) →
    ∃ Y, M Y ∧ collect Y (fun y => M y ∧ ∃ x, x ∈ X ∧ pureSat M p (y :: x :: a))

structure ZF (M : Region S) : Prop where
  transitive : closed M
  ext : ∀ a b, M a → M b → (∀ x, x ∈ a ↔ x ∈ b) → a = b
  zero : ∃ a, M a ∧ empty a
  pairSet : ∀ x y, M x → M y → ∃ a, M a ∧ collect a (fun t => t = x ∨ t = y)
  unionSet : ∀ a, M a → ∃ b, M b ∧ collect b (fun t => ∃ x, x ∈ a ∧ t ∈ x)
  powerset : ∀ a, M a → ∃ b, power M a b
  infinity : ∃ a, M a ∧ (∃ e, e ∈ a ∧ empty e) ∧ ∀ x, x ∈ a → ∃ y, y ∈ a ∧ suc x y
  foundation : ∀ x, M x → inhabited x → ∃ y, y ∈ x ∧ ∀ z, z ∈ x → z ∉ y
  sep : separation M
  repl : replacement M

def AC (M : Region S) :=
  ∀ a, M a → (∀ x, x ∈ a → inhabited x) →
    ∃ f, graph M f (inside a) ∧ ∀ x y, atGraph f x y → y ∈ x
def ZFC (M : Region S) := ZF M ∧ AC M
def DC (M : Region S) :=
  ∀ X R, M X → M R → (∀ x, x ∈ X → ∃ y, y ∈ X ∧ atGraph R x y) →
  ∀ x, x ∈ X → ∃ s, isPlay M X s ∧ (∃ e, empty e ∧ atGraph s e x) ∧
    ∀ i j a b, suc i j → atGraph s i a → atGraph s j b → atGraph R a b

def align (R : S → S → Prop) : List S → List S → Prop
  | [], [] => True
  | x::xs, y::ys => R x y ∧ align R xs ys
  | _, _ => False

def elementary (M : Region S) (X Y e : S) (P : Region S) :=
  maps M e X Y ∧ inj e ∧
  ∀ p a b, params (inside X) a → align (atGraph e) a b →
    (Sat (inside X) P p a ↔ Sat (inside Y) P p b)
def jump (M : Region S) (P : Region S) (k a b : S) :=
  ∃ X Y j t, cumulative M a X ∧ cumulative M b Y ∧ elementary M X Y j P ∧
    (∀ i, i ∈ k → atGraph j i i) ∧ atGraph j k t ∧ a ∈ t
def extendible (M : Region S) (k : S) :=
  uncountable M k ∧ ∀ a, ordinal M a → k ∈ a → ∃ b, jump M (fun _ => False) k a b
def properClass (M : Region S) (P : Region S) :=
  ∀ a, ordinal M a → ∃ k, ordinal M k ∧ a ∈ k ∧ P k
def extenders (M : Region S) := properClass M (extendible M)
def inaccessible (M : Region S) (k : S) :=
  uncountable M k ∧ regular M k ∧ ∀ i, i ∈ k → ∃ p b, power M i p ∧ b ∈ k ∧ embeds M p b
def Vopenka (M : Region S) (o : S) :=
  inaccessible M o ∧ ∃ K, cumulative M o K ∧
    ∀ A, M A → sub A K → ∃ k, k ∈ o ∧ ordinal M k ∧
      ∀ a, a ∈ o → k ∈ a → ∃ b, b ∈ o ∧ jump M (inside A) k a b
def initial (M : Region S) := ZFC M ∧ ∃ o, Vopenka M o

end Sieve
