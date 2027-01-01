import Foundations.SimultaneousLocal

/-! One club in the large stage respects all sampled clubs from
the height cut. Use a diagonal intersection on the height cut. -/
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

def lifted : Rule3 (Fin 2) := fun M v U B C =>
  ClubCode.Club M (v 0) (v 1) C ∧
    (ClubCode.Club M (v 0) U B → ∀ a ∈ C, ∃ b ∈ B, Restricts U a b)

theorem lifted_code : Described3 lifted := by
  intro β v x y z
  unfold lifted
  apply Expressible.conj (ClubCode.club_code _ _ _)
  apply Expressible.impl (ClubCode.club_code _ _ _)
  unfold Restricts
  firstOrder

def Honors (M K a : Z) := ∀ U ∈ K, ∀ B ∈ K, pair U B ∈ a →
  ClosedUnbounded M U B → a ∩ U ∈ B

theorem diagonal (s : Stage M K W) : Sustains M K W (Honors M K) := by
  have m := s.model
  have k := s.old s.cut
  let V := (CountableIn M K).powerset ∩ M
  have t : InModel M ![omegaZ,K] := by intro i; fin_cases i; exact m.1.omega_mem; exact k
  have supply (U) (hu : U ∈ K) (B) (hb : B ∈ K) :
      ∃ C ∈ V, lifted M ![omegaZ,K] U B C := by
    have y := m.1.trans _ k hu
    have j := m.1.trans _ k hb
    have sub : U ⊆ K := fun _ a => s.small.trans _ hu a
    have h : ∃ C, ClosedUnbounded M K C ∧
        (ClosedUnbounded M U B → ∀ a ∈ C, ∃ b ∈ B, Restricts U a b) := by
      by_cases c : ClosedUnbounded M U B
      · obtain ⟨C,l,q⟩ := club_lift m y k sub c
        exact ⟨_,l,fun _ _ a => ⟨_,q _ a,trace⟩⟩
      exact ⟨_,full_club m k,fun h => (c h).elim⟩
    obtain ⟨C,l,q⟩ := h
    exact ⟨_,mem_inter.mpr ⟨mem_powerset.mpr l.domain,l.member⟩,
      (ClubCode.club m.1 k l.member).mpr l,fun b => q ((ClubCode.club m.1 y j).mp b)⟩
  obtain ⟨F,hf,q⟩ := binary m k (m.1.power _ (countable_in m.1 k)) lifted_code t supply
  obtain ⟨h,f⟩ := book_iff.mp hf
  have l : ClubList M K F := by
    refine ⟨h,isFunc_unique f,?_⟩
    intro i C e
    obtain ⟨a,b⟩ := pair_mem_prod.mp (f.1 e)
    obtain ⟨U,u,B,d,rfl⟩ := mem_prod.mp a
    exact (ClubCode.club m.1 k (mem_inter.mp b).2).mp (q _ u _ d _ e).1
  obtain ⟨C,hc,z⟩ := l.diagonal m k
  apply (s.maintain s.cut hc).mono
  intro a _ r U u B b p g
  obtain ⟨A,j,_⟩ := f.2 _ (pair_mem_prod.mpr ⟨u,b⟩)
  have e := z _ r _ (mem_inter.mpr ⟨p,s.small.ordered u b⟩) _ j
  have d := (ClubCode.club m.1 (m.1.trans _ k u) g.member).mpr g
  obtain ⟨x,hx,v⟩ := (q _ u _ b _ j).2 d _ e
  have i := v.unique trace
  rw [trace_trace (show U ⊆ K from fun _ h => s.small.trans _ u h)] at i
  rwa [← i]

end
end UniversalDet.Foundations.Simultaneous
