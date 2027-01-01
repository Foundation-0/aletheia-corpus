import Erdos1183.WorldPartition
import Erdos1183.WorldJoin

/-! Rename every pin by its child index. A repeated physical key is
necessarily assigned to the same child. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {K : Type} {q : Ray} {r : Record}
namespace Partition
variable (a : P.Partition S b K) {k' : K}
variable {ι Y : K → Type} (p : ∀ k, Pins (ι k) (Y k))

def label (ι : K → Type) (k : K) : ι k ↪ Sigma ι where
  toFun x := ⟨k,x⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj h).2

def patch : Pins (Sigma ι) (∀ k, Y k) where
  field z := (p z.1).field z.2
  home z := (p z.1).home z.2
  sign i x := ⟨a.atSite x,(p (a.atSite x)).sign i x⟩
  trial u l x := ⟨a.atSite x,(p (a.atSite x)).trial u l x⟩
  bits u x := ((p (a.atSite x)).bits u x).map (label ι (a.atSite x))
  hit x u := (fun y => y (a.atSite x)) ⁻¹' ((p (a.atSite x)).hit x u)
  cost x u := (p (a.atSite x)).cost x u

theorem patch_hit (hx : x ∈ a.part k') (y : ∀ k, Y k) :
    y ∈ (a.patch p).hit x u ↔ y k' ∈ (p k').hit x u := by
  exact iff_of_eq (congrArg (fun k : K => y k ∈ (p k).hit x u) (a.target hx))

theorem patch_cost (hx : x ∈ a.part k') : (a.patch p).cost x u = (p k').cost x u := by
  exact congrArg (fun k : K => (p k).cost x u) (a.target hx)

theorem valid (hi : P.B < A) (hc : P.CoversSigns b D)
    (h : ∀ k, (p k).Valid P (a.part k) A B D U V) :
    (a.patch p).Valid P S A B D U V := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun i hj ht x hx => (h _).signs.tag _ hj ht _ (a.intro_site hx)
  · intro i hj ht x hx y hy he
    have hh := hi.trans_le hj
    have hm := a.sign hx hy hh (hc _ hh ht) he
    have hy' : y ∈ a.part (a.atSite x) := mem_filter.mpr ⟨hy,hm.symm⟩
    simp only [patch,(h _).signs.eq _ hj ht _ (a.intro_site hx) _ hy' he]
    exact congrArg (fun k : K => (⟨k,(p k).sign i y⟩ : Sigma ι)) hm
  · exact fun u hu ht l hl x hx => (h _).trials.tag _ hu ht _ hl _ (a.intro_site hx)
  · intro u hu ht l hl x hx y hy he
    have hm := a.mark hx hy he
    have hy' : y ∈ a.part (a.atSite x) := mem_filter.mpr ⟨hy,hm.symm⟩
    simp only [patch,(h _).trials.eq _ hu ht _ hl _ (a.intro_site hx) _ hy' he]
    exact congrArg (fun k : K => (⟨k,(p k).trial u l y⟩ : Sigma ι)) hm
  · intro u hu ht x hx z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    exact (h _).masks.tag _ hu ht _ (a.intro_site hx) _ hv
  intro u hu ht x hx y hy he
  have hm := a.mark hx hy he
  have hy' : y ∈ a.part (a.atSite x) := mem_filter.mpr ⟨hy,hm.symm⟩
  obtain ⟨hb,hh⟩ := (h _).masks.eq _ hu ht _ (a.intro_site hx) _ hy' he
  simp only [patch,hb,hh]
  exact ⟨congrArg (fun k : K => ((p k).bits u y).map (label ι k)) hm,
    congrArg (fun k : K => (fun z : ∀ i, Y i => z k) ⁻¹' ((p k).hit y u)) hm⟩

end Partition
end World
end
end Erdos1183
