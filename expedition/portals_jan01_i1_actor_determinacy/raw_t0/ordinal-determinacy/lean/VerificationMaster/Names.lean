import TransportCardinal
import ExteriorHigh.Exterior

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}

def Read (P R a p i x : Z) := ∃ q ∈ P, relates R p q ∧ pair q (pair i x) ∈ a
def Works (M P R a p i X : Z) :=
  (∃ x ∈ X, Read P R a p i x) ∧
    ∀ x ∈ M, ∀ y ∈ M, Read P R a p i x → Read P R a p i y → x = y
def Name (M O P R p X a : Z) :=
  ∀ i ∈ O, ∀ q ∈ P, relates R q p → ∃ r ∈ P, relates R r q ∧ Works M P R a r i X
def Knows (P R a p s : Z) :=
  ∀ z ∈ s, ∃ q ∈ P, relates R p q ∧ pair q z ∈ a
def Level (M P R p X Y T a b i : Z) :=
  ∃ s ∈ M, ∃ t ∈ M, Node X Y i s t ∧ Knows P R a p s ∧ Knows P R b p t ∧ pair s t ∈ T
def Branch (M O P R p X Y T a b : Z) :=
  Name M O P R p X a ∧ Name M O P R p Y b ∧
  ∀ i ∈ O, ∀ q ∈ P, relates R q p → ∃ r ∈ P, relates R r q ∧ Level M P R r X Y T a b i
def Split (M O P R X Y Z' T H : Z) :=
  ∀ p ∈ P, ∀ a ∈ M, Name M O P R p X a →
    (¬∃ b ∈ M, ∃ c ∈ M, Branch M O P R p X Y T a b ∧ Branch M O P R p X Z' H a c) ∧
    ∀ q ∈ P, relates R q p → ∃ r ∈ P, relates R r q ∧
      ((∃ b ∈ M, Branch M O P R r X Y T a b) ∨ ∃ c ∈ M, Branch M O P R r X Z' H a c)

theorem read (d : Base M P R) :
    Sieve.reads R a p i x ↔ Read P R a p i x := by
  constructor
  · rintro ⟨q,z,u,v,w⟩
    obtain rfl := pair_iff.mp w
    exact ⟨q,d.right (at_iff.mp u),at_iff.mp u,at_iff.mp v⟩
  rintro ⟨q,_,u,v⟩
  exact ⟨_,_,at_iff.mpr u,at_iff.mpr v,pair_iff.mpr rfl⟩

theorem Read.down (d : Base M P R) (h : Read P R a p i x) (l : relates R q p) :
    Read P R a q i x :=
  let ⟨_,v,w,e⟩ := h
  ⟨_,v,d.chain l w,e⟩

theorem Read.mem (d : Base M P R) (w : a ∈ M) (h : Read P R a p i x) : x ∈ M :=
  let ⟨_,_,_,k⟩ := h
  snd_in d.model.trans (snd_in d.model.trans (d.model.trans _ w k))

theorem finite (m : ModelsZF M) :
    Sieve.finiteLength (Sieve.inside M) i ↔ i ∈ omegaZ := by
  constructor
  · rintro ⟨n,h,k⟩
    rwa [←(omega_iff.mp h).2]
  exact fun h => ⟨_,omega_iff.mpr ⟨m.omega_mem,rfl⟩,h⟩

theorem name_iff (d : Base M P R) (w : a ∈ M) :
    Sieve.name (Sieve.inside M) R p X a ↔ Name M omegaZ P R p X a := by
  constructor
  · intro h i t q _ l
    have k := h.2 _ ((finite d.model).mpr t)
    obtain ⟨r,x,u,v,z⟩ := k.1 _ (at_iff.mpr l)
    have r' := at_iff.mp u
    exact ⟨_,d.left r',r',⟨_,v,(read d).mp z⟩,
      fun _ _ _ _ e f => k.2 _ _ _ (at_iff.mpr (d.chain r' l)) ((read d).mpr e) ((read d).mpr f)⟩
  intro h
  refine ⟨w,?_⟩
  intro i t
  have z := h _ ((finite d.model).mp t)
  constructor
  · intro q l
    obtain ⟨r,_,u,⟨x,v,f⟩,_⟩ := z q (d.left (at_iff.mp l)) (at_iff.mp l)
    exact ⟨r,x,at_iff.mpr u,v,(read d).mpr f⟩
  intro q x y l e f
  obtain ⟨r,_,u,_,k⟩ := z q (d.left (at_iff.mp l)) (at_iff.mp l)
  have a := (read d).mp e
  have b := (read d).mp f
  exact k x (a.mem d w) y (b.mem d w) (a.down d u) (b.down d u)

end
end VerificationMaster.Nice
