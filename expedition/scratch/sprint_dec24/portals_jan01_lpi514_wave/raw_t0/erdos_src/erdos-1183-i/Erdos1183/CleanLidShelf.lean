import Erdos1183.CleanLidRecords
import Erdos1183.CleanLidUse
import Erdos1183.CleanLidSetup

/-!
The actual first-conditioned laws are deterministic functions of
the pre-remote inventories in their own slabs. Impossible old
records can be assigned the empty cap inventory.
-/
namespace Erdos1183.World.Lid.Setup
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n : ℕ} {G Ω : Type*}
    (v : Setup P S L J n G)

structure Shelf (v : Setup P S L J n G) (Ω : Type*) where
  time : G → ℕ
  before : ∀ g, time g ≤ J
  old : Ω → ∀ g, v.slab g → Recall P S (v.groups.band g) (time g)

variable [Fintype G]

def zone (g : G) (b : v.slab g) : Set (P.KeysAt S J 0) :=
  {w | v.plane.slab g w = b}

namespace Shelf
variable {v} (s : v.Shelf Ω) (hf : Funded P)

def choose (g : G) (b : v.slab g) (a : Recall P S (v.groups.band g) (s.time g)) :
    Law (P.KeysAt S J 0 → Bool) :=
  (a.records hf (s.before g) (v.groups.ready g) (v.zone g b)).solve.choose

def kernel : v.First Ω where
  first x z := s.choose hf z.1 z.2 (s.old x z.1 z.2)
  cost x z := ((s.old x z.1 z.2).records hf (s.before z.1)
    (v.groups.ready z.1) (v.zone z.1 z.2)).solve.choose_spec.2

theorem stable {x y : Ω} {z : Sigma v.slab} (he : s.old x z.1 z.2 = s.old y z.1 z.2) :
    (s.kernel hf).first x z = (s.kernel hf).first y z :=
  congrArg (s.choose hf z.1 z.2) he

theorem safe {x : Ω} {z : Sigma v.slab} {f : P.KeysAt S J 0 → Bool}
    (hy : 0 < ((s.kernel hf).first x z).mass f) :
    (s.old x z.1 z.2).Safe J n (v.zone z.1 z.2) f :=
  ((s.old x z.1 z.2).records hf (s.before z.1)
    (v.groups.ready z.1) (v.zone z.1 z.2)).solve.choose_spec.1 _ hy

end Shelf
end
end Erdos1183.World.Lid.Setup
