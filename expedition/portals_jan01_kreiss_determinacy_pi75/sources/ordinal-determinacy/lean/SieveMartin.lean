import SieveCanon

namespace Sieve
universe u
variable {S : Type u} [Membership S S]

/- Finite oracle register machines, input and output in register zero.
   A query branches on the bit indexed by register r. -/
inductive Instr where
  | halt
  | inc (r pc : Nat)
  | dec (r pos onZero : Nat)
  | ask (r yes no : Nat)

def bit (x : S) (n b : Nat) := ∃ i a, numeral n i ∧ numeral b a ∧ atGraph x i a

inductive Run (x : S) (e : List Instr) : Nat → (Nat → Nat) → Nat → Prop where
  | halt {i v} : e[i]? = some .halt → Run x e i v (v 0)
  | inc {i v r p a} : e[i]? = some (.inc r p) →
      Run x e p (fun j => if j = r then v j + 1 else v j) a → Run x e i v a
  | pos {i v r p q a} : e[i]? = some (.dec r p q) → 0 < v r →
      Run x e p (fun j => if j = r then v j - 1 else v j) a → Run x e i v a
  | zero {i v r p q a} : e[i]? = some (.dec r p q) → v r = 0 →
      Run x e q v a → Run x e i v a
  | ask {i v r p q a b} : e[i]? = some (.ask r p q) → bit x (v r) b →
      Run x e (if b = 1 then p else q) v a → Run x e i v a

def reducible (x y : S) :=
  ∃ e : List Instr, ∀ n : Nat, ∃ b, bit x n b ∧
    Run y e 0 (fun j => if j = 0 then n else 0) b
def degrees (M : Region S) (C J : S) :=
  M J ∧ collect J (fun d => M d ∧ ∃ x, x ∈ C ∧
    collect d (fun y => y ∈ C ∧ reducible x y ∧ reducible y x))
def martin (M : Region S) (C J m : S) :=
  M m ∧ collect m (fun A => M A ∧ sub A J ∧ ∃ x, x ∈ C ∧
    ∀ d, d ∈ J → (∃ y, y ∈ d ∧ reducible x y) → d ∈ A)
def equivalences (M : Region S) (I U C J m : S) :=
  (compare M I J U m ↔ productTest M I J U m) ∧
  (productTest M I J U m ↔ completeAt M I U C) ∧
  (completeAt M I U C ↔ ∀ Y V, surjects M C Y → measure M Y V → commutes M I Y U V) ∧
  (completeAt M I U C ↔ ∀ Y V, surjects M C Y → measure M Y V → compare M I Y U V)
def D (M : Region S) := ZF M → AD M →
  ∃ t C J m, two M t ∧ words M t C ∧ degrees M C J ∧ martin M C J m ∧ measure M J m ∧
    ∀ I U, measure M I U → (∃ a, ordinal M a ∧ equalSize M I a) →
      equivalences M I U C J m ∧
      ∀ K w, ct M C K → fineNormal M C K w → equivalences M I U C K w

end Sieve
