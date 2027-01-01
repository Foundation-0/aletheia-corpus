import SieveInventory
import TransportCompare

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

theorem onto_iff (g : IsFunc X Y F) :
    Sieve.onto F Y ↔ ∀ y ∈ Y, ∃ x ∈ X, pair x y ∈ F := by
  constructor
  · intro h y hy
    obtain ⟨x,hx⟩ := h y hy
    exact ⟨x,(pair_mem_prod.mp (g.1 (at_iff.mp hx))).1,at_iff.mp hx⟩
  · intro h y hy
    obtain ⟨x,_,hx⟩ := h y hy
    exact ⟨x,at_iff.mpr hx⟩

theorem surjects_iff :
    Sieve.surjects (Sieve.inside W) X Y ↔ ∃ f ∈ W, Onto X Y f := by
  constructor
  · rintro ⟨f,u,v⟩
    obtain ⟨a,b⟩ := maps_iff.mp u
    exact ⟨f,a,b,(onto_iff b).mp v⟩
  · rintro ⟨f,a,b,c⟩
    exact ⟨f,maps_iff.mpr ⟨a,b⟩,(onto_iff b).mpr c⟩
theorem image_iff : Sieve.surjects (Sieve.inside W) X Y ↔ ImageOf W X Y :=
  surjects_iff.trans Cutoffs.image_onto.symm

theorem injection_iff (g : IsFunc X Y F) : Sieve.inj F ↔ Bounds.Injects X Y F := by
  refine ⟨fun h => ⟨(isFunc_iff.mp g).2.2,
    fun _ _ _ _ _ _ a b => h _ _ _ (at_iff.mpr a) (at_iff.mpr b)⟩,?_⟩
  intro h i j z a b
  have r := pair_mem_prod.mp (g.1 (at_iff.mp a))
  exact h.2 _ r.1 _ (pair_mem_prod.mp (g.1 (at_iff.mp b))).1 _ r.2 (at_iff.mp a) (at_iff.mp b)

theorem size_iff : Sieve.equalSize (Sieve.inside W) I X ↔ Expanded.Blocks.SameSize W I X := by
  constructor
  · rintro ⟨f,u,v,h⟩
    obtain ⟨a,b⟩ := maps_iff.mp u
    exact ⟨f,a,⟨b,(onto_iff b).mp h⟩,(injection_iff b).mp v⟩
  · rintro ⟨f,a,⟨b,c⟩,e⟩
    exact ⟨f,maps_iff.mpr ⟨a,b⟩,(injection_iff b).mpr e,(onto_iff b).mpr c⟩

theorem reverse_bij (m : ModelsZF W) (hi : I ∈ W) (hx : X ∈ W)
    (h : Expanded.Blocks.SameSize W I X) : Sieve.equalSize (Sieve.inside W) X I := by
  obtain ⟨f,hf,⟨g,c⟩,e⟩ := h
  let G := (prod X I).sep fun p => ∃ x ∈ X, ∃ i ∈ I, p = pair x i ∧ pair i x ∈ f
  have hg : G ∈ W := Rel.sep m (m.product hx hi) (by model)
  have test (x i : Z) : pair x i ∈ G ↔ pair i x ∈ f := by
    constructor
    · intro k
      obtain ⟨y,_,j,_,u,r⟩ := (mem_sep.mp k).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp u
      exact r
    · intro k
      obtain ⟨a,b⟩ := pair_mem_prod.mp (g.1 k)
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨b,a⟩,_,b,_,a,rfl,k⟩
  refine ⟨G,maps_iff.mpr ⟨hg,sep_subset,?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,t⟩ := c x hx
    refine ⟨_,(test _ _).mpr t,?_⟩
    intro j q
    have l := (test _ _).mp q
    exact e.2 _ (pair_mem_prod.mp (g.1 l)).1 _ hi _ hx l t
  · exact fun _ _ _ u v => (isFunc_iff.mp g).2.1 ((test _ _).mp (at_iff.mp u))
      ((test _ _).mp (at_iff.mp v))
  · intro i h
    obtain ⟨x,t,_⟩ := g.2 i h
    exact ⟨x,at_iff.mpr ((test _ _).mpr t)⟩

theorem first_inverse (m : ModelsZF W) (hi : I ∈ W) (hx : X ∈ W) (o : I.IsOrdinal)
    (h : Sieve.surjects (Sieve.inside W) I X) : Sieve.embeds (Sieve.inside W) X I := by
  obtain ⟨f,hf,g,c⟩ := surjects_iff.mp h
  let P := fun x i => pair i x ∈ f ∧ ∀ j ∈ i, pair j x ∉ f
  let G := (prod X I).sep fun z => ∃ x ∈ X, ∃ i ∈ I, z = pair x i ∧ P x i
  have hg : G ∈ W := Rel.sep m (m.product hx hi) (by unfold P; model)
  have test (x i : Z) : pair x i ∈ G ↔ P x i := by
    constructor
    · intro k
      obtain ⟨y,_,j,_,e,r⟩ := (mem_sep.mp k).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact r
    · intro k
      obtain ⟨a,b⟩ := pair_mem_prod.mp (g.1 k.1)
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨b,a⟩,_,b,_,a,rfl,k⟩
  refine ⟨G,maps_iff.mpr ⟨hg,sep_subset,?_⟩,?_⟩
  · intro x u
    let A : Set Z := {i | i ∈ I ∧ pair i x ∈ f}
    have ha : A.Nonempty := c _ u
    let k := ZFSet.mem_wf.min A ha
    have hk : k ∈ A := ZFSet.mem_wf.min_mem A ha
    have hmin (j : Z) (hj : j ∈ k) (p : pair j x ∈ f) : False :=
      ZFSet.mem_wf.not_lt_min A (show j ∈ A from ⟨o.mem_trans hj hk.1,p⟩) hj
    refine ⟨k,(test x k).mpr ⟨hk.2,hmin⟩,?_⟩
    intro j v
    obtain ⟨r,s⟩ := (test _ _).mp v
    rcases (o.mem (pair_mem_prod.mp (g.1 r)).1).mem_trichotomous (o.mem hk.1) with a|a|a
    · exact (hmin j a r).elim
    · exact a
    · exact (s _ a hk.2).elim
  · exact fun _ _ _ a b => (isFunc_iff.mp g).2.1 ((test _ _).mp (at_iff.mp a)).1
      ((test _ _).mp (at_iff.mp b)).1

theorem card_iff (m : ModelsZF W) {κ : Ord} :
    Sieve.cardinal (Sieve.inside W) κ.toZFSet ↔ CardinalIn W κ := by
  refine ⟨fun h => ⟨h.1.1,?_⟩,card⟩
  intro β l u
  have hb := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  have hw := m.trans _ h.1.1 hb
  obtain ⟨f,hf,e⟩ := first_inverse m hw h.1.1 (isOrdinal_toZFSet _) (surjects_iff.mpr u)
  obtain ⟨a,g⟩ := maps_iff.mp hf
  exact h.2 _ hb (reverse_bij m h.1.1 hw (Expanded.Blocks.absorb m h.1.1 hw
    ((isOrdinal_toZFSet _).isTransitive _ hb) a g ((injection_iff g).mp e)))

theorem count_iff (m : ModelsZF W) :
    Sieve.countable (Sieve.inside W) X ↔ X ∈ W ∧ Successor.CountTest W omegaZ X := by
  constructor
  · rintro ⟨hx,n,u,h⟩
    obtain ⟨_,rfl⟩ := omega_iff.mp u
    refine ⟨hx,?_⟩
    by_cases ne : X.Nonempty
    · exact Or.inr (inj_onto m hx m.omega_mem ne h)
    · exact Or.inl (fun ⟨z,hz,_⟩ => ne ⟨z,hz⟩)
  · rintro ⟨hx,k⟩
    refine ⟨hx,_,omega_iff.mpr ⟨m.omega_mem,rfl⟩,?_⟩
    rcases k with k|k
    · refine ⟨∅,maps_iff.mpr ⟨m.empty,fun _ h => (notMem_empty _ h).elim,
        fun x h => (k ⟨x,h,rfl⟩).elim⟩,fun _ _ _ a _ => (notMem_empty _ (at_iff.mp a)).elim⟩
    · exact first_inverse m m.omega_mem hx (isOrdinal_toZFSet _) (surjects_iff.mpr k)

theorem ct_iff (m : ModelsZF W) (hx : X ∈ W) :
    Sieve.ct (Sieve.inside W) X I ↔ I = CountableIn W X := by
  have e (a : Z) : (Sieve.countable (Sieve.inside W) a ∧ Sieve.sub a X) ↔ a ∈ CountableIn W X := by
    rw [count_iff m,CountableIn,mem_sep,mem_inter,mem_powerset]
    exact ⟨fun ⟨⟨h,u⟩,r⟩ => ⟨⟨fun _ => r _,h⟩,u⟩,fun ⟨⟨s,h⟩,u⟩ =>
      ⟨⟨h,u⟩,fun _ a => s a⟩⟩
  exact ⟨fun h => ZFSet.ext fun a => (h.2 a).trans (e a), by
    rintro rfl; exact ⟨countable_in m hx,fun a => (e a).symm⟩⟩

end
end SieveTransport
