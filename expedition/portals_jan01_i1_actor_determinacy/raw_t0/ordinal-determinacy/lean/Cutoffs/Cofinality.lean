import Cutoffs.Cutoff
import Cutoffs.Cover

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

/-- Every internal countable sequence is bounded by a strictly higher member. -/
def UncountableCofinality (D B : Z) :=
  ∀ F ∈ D, IsFunc omegaZ B F → ∃ a ∈ B, ∀ i ∈ omegaZ, ev F i ∈ a

theorem cofinal_product (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hb : B ∈ D) (o : B.IsOrdinal) (h : ∀ a ∈ B, a.Nonempty → ImageOf D X a)
    (hf : F ∈ D) (f : IsFunc omegaZ B F) (cof : ∀ y ∈ B, ∃ i ∈ omegaZ, y ∈ ev F i) :
    Lists D (prod omegaZ X) B := by
  have w := m.omega_mem
  have q (i : Z) (a : i ∈ omegaZ) :
      ∃ G ∈ powers D (prod X B), ∀ y ∈ ev F i, ∃ x ∈ X, ev G x = y := by
    by_cases e : (ev F i).Nonempty
    · obtain ⟨G,t,r,g⟩ := h _ (value f a) e
      refine ⟨G,mem_powers.mpr ⟨t,?_⟩,g⟩
      intro z b
      obtain ⟨x,d,y,k,rfl⟩ := mem_prod.mp (r.1 b)
      exact pair_mem_prod.mpr ⟨d,o.mem_trans k (value f a)⟩
    exact ⟨∅,mem_powers.mpr ⟨m.empty,fun _ b => (notMem_empty _ b).elim⟩,
      fun _ t => (e ⟨_,t⟩).elim⟩
  obtain ⟨G,t,r⟩ := choose_word m dc (m.power _ (m.product hx hb))
    (p := fun i g => ∀ y ∈ ev F i, ∃ x ∈ X, ev g x = y) (by model) q
  have hg := (word.mp t).1
  apply by_pairs m w hx hb (f := fun i x => ev (ev G i) x) (by model)
  intro y a
  obtain ⟨i,b,d⟩ := cof _ a
  exact ⟨_,b,r i b y d⟩

theorem cof_of_small (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hb : B ∈ D) (o : B.IsOrdinal) (lim : ∀ y ∈ B, ∃ x ∈ B, y ∈ x)
    (h : ∀ a ∈ B, a.Nonempty → ImageOf D X a)
    (tags : Lists D X (prod omegaZ X)) (no : ¬ Lists D X B) : UncountableCofinality D B := by
  intro F hf f
  by_contra! bad
  apply no
  refine tags.chain (cofinal_product m dc hx hb o h hf f ?_) m hx (m.product m.omega_mem hx) hb
  intro y a
  obtain ⟨z,b,c⟩ := lim _ a
  obtain ⟨i,d,e⟩ := bad _ b
  exact ⟨i,d,((o.mem (value f d)).notMem_iff_subset (o.mem b)).mp e c⟩

theorem cutoff_cof (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (h : Two X)
    (c : ImageOf D X (sequences D X)) (k : Cutoff D X δ.toZFSet) :
    UncountableCofinality D δ.toZFSet :=
  cof_of_small m dc hx k.1 k.2.1
    (fun _ => member_larger m (k.initial m hx) (k.big m hx h c).le) k.2.2.2.2
    (ImageOf.comp m hx c (tagged_letters m hx h)).lists
    (fun b => k.2.2.2.1 (total m hx k.1 k.2.2.1 b))

theorem next_cof (m : ModelsZF D) (dc : DC D) (hb : β.toZFSet ∈ D)
    (big : Ordinal.omega0 ≤ β) (n : Next D β ν) : UncountableCofinality D ν.toZFSet := by
  have t := (Limit.Packing.square m hb big)
  refine cof_of_small m dc hb n.mem (isOrdinal_toZFSet _)
    (fun _ => member_larger m (n.initial m hb) (big.trans (n.above m hb).le)) ?_ ?_ n.large
  · intro a b e
    obtain ⟨η,d,rfl⟩ := Ordinal.mem_toZFSet_iff.mp b
    exact total m hb (m.trans _ n.mem b) e (n.small η d)
  · apply Lists.adjust t (fun _ a => a)
    intro z a
    obtain ⟨_,k,_,l,rfl⟩ := mem_prod.mp a
    exact pair_mem_prod.mpr ⟨sub big k,l⟩

end
end UniversalDet.Cutoffs
