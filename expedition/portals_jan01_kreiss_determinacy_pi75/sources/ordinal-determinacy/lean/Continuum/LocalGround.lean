import Continuum.FullRanks
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {Φ : Query}

def Relation (X I : Z) := ∀ t ∈ X, ∃ i ∈ I, ∃ j ∈ I, t = pair i j

theorem relation_iff : Relation X I ↔ X ⊆ prod I I :=
  ⟨fun r _ j => mem_prod.mpr (r _ j),fun r _ j => mem_prod.mp (r j)⟩

def Exam (V L D U X : Z) :=
  ∃ I ∈ V, Listing.OrdinalTest I ∧ Relation X I ∧ Tests V I L D U X

def Visible (V p X : Z) :=
  ∃ L ∈ V, ∃ D ∈ V, ∃ U ∈ V, ∃ t ∈ V, p = pair L t ∧ t = pair D U ∧ Exam V L D U X

theorem visible_code : Readable Visible := by
  intro ι i j
  unfold Visible Exam Relation Listing.OrdinalTest
  firstOrder

theorem visible_pair (v : ModelsZF V) (u : L ∈ V) (w : D ∈ V) (z : U ∈ V) :
    Visible V (pair L (pair D U)) X ↔ Exam V L D U X := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,a,b,c⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    exact c
  exact fun c => ⟨_,u,_,w,_,z,_,v.ordered w z,rfl,rfl,c⟩

local notation "Z₁" => space M (prod δ.toZFSet δ.toZFSet)

theorem local_ground (f : Full W V) (v : ModelsZFC V)
    (l : Omega.Big V κ) (r : Next V κ δ)
    (m : Context M V κ) (a : Geology.Ground M V)
    (p : pair Λ (pair δ.toZFSet Z₁) ∈ W) (i : α.toZFSet ∈ W)
    (x' : X ∈ W) (s' : X ⊆ prod α.toZFSet α.toZFSet) :
    Visible W (pair Λ (pair δ.toZFSet Z₁)) X ↔ X ∈ M := by
  have tr := f.base.trans
  have h := snd_in tr p
  have k := fst_in tr p
  have d := fst_in tr h
  have z := snd_in tr h
  rw [visible_pair f.base k d z]
  have at' (β : UniversalDet.Ord) (b' : β.toZFSet ∈ W)
      (u : X ⊆ prod β.toZFSet β.toZFSet) :
      Tests W β.toZFSet Λ δ.toZFSet Z₁ X ↔ X ∈ M := by
    rw [tests_iff tr,f.test_eq b' k d]
    exact (characterize v l r m (a.ordinal r.mem) (a.ordinal (f.sub b')) (f.sub x') u).symm
  constructor
  · rintro ⟨I,j,o,q,t⟩
    have eq := (Listing.ordinal_iff.mp o).toZFSet_rank_eq
    rw [← eq] at j q t
    exact (at' _ j (relation_iff.mp q)).mp t
  exact fun e => ⟨_,i,Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),relation_iff.mpr s',
    (at' _ i s').mpr e⟩
end
end CanonicalContinuum.Width
