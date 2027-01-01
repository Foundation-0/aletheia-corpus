import Foundations.SimultaneousPositive

/-! Collect all usable traces on a common small set. No enumeration
of the ambient family of models is needed. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def traces (M : Z) (κ : Ord) (S : Z) :=
  ((space M κ ∩ S).powerset ∩ M).sep (Useful M S)

theorem traces_iff :
    D ∈ traces M κ S ↔ D ∈ M ∧ D ⊆ space M κ ∧ D ⊆ S ∧ Useful M S D := by
  constructor
  · intro h
    obtain ⟨u,y⟩ := mem_sep.mp h
    obtain ⟨s,d⟩ := mem_inter.mp u
    exact ⟨d,fun _ k => (mem_inter.mp (mem_powerset.mp s k)).1,
      fun _ k => (mem_inter.mp (mem_powerset.mp s k)).2,y⟩
  rintro ⟨d,t,s,k⟩
  exact mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr
    (fun _ h => mem_inter.mpr ⟨t h,s h⟩),d⟩,k⟩

theorem traces_small (m : ModelsZF M) (sk : SupercompactIn M κ) (hs : S ∈ rankIn M κ) :
    traces M κ S ∈ rankIn M κ := by
  have k := Magidor.cut m sk
  have x := m.intersection (space_mem m sk.2.1.1) (low hs)
  have y := Cross.subset_in hs x (fun _ h => (mem_inter.mp h).2)
  have i := k.power _ y
  rw [Simulation.power_eq y] at i
  have c : Expressible (fun W (v : Option (Fin 3) → Z) =>
    ∀ X ∈ v (some 0), ∃ L ∈ v (some 0), ∃ B ∈ v (some 0), ∃ C ∈ v (some 0),
      ∃ U ∈ W, setup W (v (some 1)) (v (some 2)) (v none) X L U B C) := by
    apply Expressible.boundedAll
    iterate 3 apply Expressible.bounded
    apply Expressible.bound
    apply setup_code
  let T := ((space M κ ∩ S).powerset ∩ M).sep fun D => ∀ X ∈ S, ∃ L ∈ S, ∃ B ∈ S,
    ∃ C ∈ S, ∃ U ∈ M, setup M omegaZ ∅ D X L U B C
  have t : T ∈ M := c.sep m (low i) ![S,omegaZ,∅] (by
    intro j; fin_cases j; exact low hs; exact m.omega_mem; exact m.empty)
  have e : traces M κ S = T := by
    ext D
    simp only [traces,T,mem_sep,Useful]
    apply and_congr_right
    intro _
    constructor
    · intro h X hx
      obtain ⟨L,l,B,b,C,a,q⟩ := h _ hx
      have u := m.power _ (m.trans _ (low hs) l)
      exact ⟨_,l,_,b,_,a,_,u,(setup_iff m u (m.trans _ (low hs) b)
        (m.trans _ (low hs) a)).mpr ⟨rfl,q⟩⟩
    intro h X hx
    obtain ⟨L,l,B,b,C,a,U,u,q⟩ := h _ hx
    exact ⟨_,l,_,b,_,a,((setup_iff m u (m.trans _ (low hs) b)
      (m.trans _ (low hs) a)).mp q).2⟩
  rw [e]
  exact Cross.subset_in i t sep_subset

theorem belongs (m : ModelsZF M) (hs : S ∈ M) (t : S.IsTransitive)
    (d : D ∈ Subtower.opens M κ)
    (available : ∀ X ∈ S, ∃ L ∈ S, ∃ B ∈ S, ∃ C ∈ S, Local M D X L B C) :
    D ∩ S ∈ traces M κ S := by
  obtain ⟨hd,v⟩ := openSets_iff.mp d
  refine traces_iff.mpr ⟨m.intersection hd hs,fun _ h => v.1 _ (mem_inter.mp h).1,
    fun _ h => (mem_inter.mp h).2,?_⟩
  intro X hx
  obtain ⟨L,l,B,b,C,c,h⟩ := available _ hx
  refine ⟨_,l,_,b,_,c,{h with next := ?_}⟩
  intro a ha
  have eq : (D ∩ S) ∩ L = D ∩ L := trace_trace (fun _ k => t _ l k)
  rw [eq]
  exact h.next _ ha

end
end UniversalDet.Foundations.Simultaneous
