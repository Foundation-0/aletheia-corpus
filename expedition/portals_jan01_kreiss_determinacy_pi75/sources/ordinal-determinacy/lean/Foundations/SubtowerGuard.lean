import Foundations.PovedaFilterClub

/-! Find samples that capture a fixed condition together with witnesses
for all sampled dense sets. A guard is a countable sample sufficient
to keep a witness in every larger sample from the club. -/
namespace UniversalDet.Foundations.Subtower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def Guard (M H D b : Z) :=
  ∃ q ∈ D, ∀ a ∈ H, (∀ y ∈ b, y ∈ a) → Captures M a q

def Meets (M L a : Z) := ∀ D ∈ a, D ∈ L → ∃ q ∈ D, Captures M a q

def guards (M U H L : Z) :=
  filterPairs (prod (prod U U) (CountableIn M U)) fun z b =>
    ∃ x ∈ U, ∃ y ∈ U, z = pair x y ∧ (x ∈ L → Guard M H x b)

theorem guards_mem (m : ModelsZF M) (hu : U ∈ M) (hh : H ∈ M) (hl : L ∈ M) :
    guards M U H L ∈ M := by
  have e : InModel M ![U,L,H] := by intro i; fin_cases i; exact hu; exact hl; exact hh
  let j := fun i : Fin 3 => some (some (some i))
  apply table_mem m (m.product (m.product hu hu) (countable_in m hu)) _ e _
    (fun W v => ∃ x ∈ v (j 0), ∃ y ∈ v (j 0), v (some none) = pair x y ∧
      (x ∈ v (j 1) → Guard W (v (j 2)) x (v none)))
  · unfold Guard Captures Restricts
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem guarded (m : ModelsZFC M) (hu : U ∈ M) (c : ClosedUnbounded M U H)
    (hl : L ∈ M) (hd : B ∈ CountableIn M U)
    (t : ∀ D ∈ U, D ∈ L → ∃ b ∈ CountableIn M U, Guard M H D b) :
    ∃ a ∈ H, B ⊆ a ∧ Meets M L a := by
  obtain ⟨S,s,r⟩ := witnesses m hu hd (guards_mem m.1 hu c.member hl) (by
    intro x hx y hy
    have k : ∃ b ∈ CountableIn M U, x ∈ L → Guard M H x b := by
      by_cases a : x ∈ L
      · obtain ⟨b,h,g⟩ := t x hx a
        exact ⟨_,h,fun _ => g⟩
      exact ⟨_,Fixed.empty_count m.1,fun e => (a e).elim⟩
    obtain ⟨b,h,e⟩ := k
    exact ⟨_,h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,h⟩,
      _,hx,_,hy,rfl,e⟩⟩)
  obtain ⟨C,l,y,z⟩ := club_both m hu c s.toClosedUnbounded
  obtain ⟨a,ha,_⟩ := l.cofinal _ hd
  obtain ⟨u,v⟩ := r _ (z ha)
  refine ⟨_,y ha,u,?_⟩
  intro D hD k
  obtain ⟨b,_,p,i⟩ := v _ hD _ hD
  obtain ⟨x,_,w,_,e,f⟩ := (pair_filterPairs.mp p).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨q,hq,g⟩ := f k
  exact ⟨_,hq,g _ (y ha) (fun _ h => i h)⟩

end
end UniversalDet.Foundations.Subtower
