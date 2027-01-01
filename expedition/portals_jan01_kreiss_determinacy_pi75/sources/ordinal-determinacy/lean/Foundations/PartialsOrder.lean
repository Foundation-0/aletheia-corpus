import Foundations.PartialsTest

/-! The forcing of partial ground generics, ordered by inclusion. -/
namespace UniversalDet.Foundations.Partials
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion

def conditions (M : Z) (κ : Ord) (V : Z) :=
  ((levy κ).powerset ∩ V).sep fun H => ∃ α < κ, LevyGeneric M α H

theorem inside : H ∈ conditions M κ V ↔ H ∈ V ∧ ∃ α < κ, LevyGeneric M α H := by
  constructor
  · exact fun k => ⟨(mem_inter.mp (mem_sep.mp k).1).2,(mem_sep.mp k).2⟩
  rintro ⟨h,α,l,t⟩
  exact mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr
    (fun _ a => levy_mono l.le (t.cond _ a)),h⟩,_,l,t⟩

theorem internal (m : ModelsZF M) (sk : SupercompactIn M κ) (v : ModelsZF V) (i : M ⊆ V) :
    conditions M κ V ∈ V := by
  let K := rankIn M κ
  have hk := i sk.2.1.1
  have hl := levy_in v hk
  have c : Expressible (fun W (u : Option (Fin 4) → Z) =>
    ∃ a ∈ u (some 0), ∃ A ∈ u (some 1), sectionTest W (u (some 2)) (u (some 3)) a A ∧
      passes (u (some 1)) A (u none)) := by
    unfold sectionTest Collapse.rows passes Dense
    firstOrder
  have e : conditions M κ V = ((levy κ).powerset ∩ V).sep fun H =>
      ∃ a ∈ κ.toZFSet, ∃ A ∈ K, sectionTest V (levy κ) omegaZ a A ∧ passes K A H := by
    ext H
    simp only [conditions,mem_sep]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨α,l,h⟩
      have t := small_levy m sk l
      exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,_,t,
        (section_iff v hk l).mpr rfl,(passes_iff t).mpr h⟩
    rintro ⟨a,ha,A,hA,t,p⟩
    have x := ((isOrdinal_toZFSet _).mem ha).toZFSet_rank_eq
    have l := Ordinal.toZFSet_mem_toZFSet_iff.mp (x.symm ▸ ha : a.rank.toZFSet ∈ κ.toZFSet)
    rw [← x] at t
    obtain rfl := (section_iff v hk l).mp t
    exact ⟨_,l,(passes_iff hA).mp p⟩
  rw [e]
  exact c.sep v (v.power _ hl) ![κ.toZFSet,K,levy κ,omegaZ]
    (by intro j; fin_cases j; exact hk; exact i (m.rank_mem sk.2.1.1); exact hl; exact v.omega_mem)

theorem minimum (m : ModelsZF M) : LevyGeneric M 0 (levy 0) := by
  have e {p : Z} (hp : p ∈ levy 0) : p = ∅ := by
    ext x
    constructor
    · intro h
      obtain ⟨_,_,y,hy,_⟩ := (levy_mem.mp hp).2.2 _ h
      simp at hy
    simp
  have b := levy_order m (by simpa using m.empty : (0 : Ord).toZFSet ∈ M)
  have t := (Collapse.top 0).1
  refine ⟨⟨_,t⟩,fun _ h => h,fun _ _ _ h _ => h,?_,?_⟩
  · intro p hp q hq
    rw [e hp,e hq]
    exact ⟨_,t,b.reflexive t,b.reflexive t⟩
  intro D _ d
  obtain ⟨q,hq,_⟩ := d.2.1 _ t
  exact ⟨_,d.1 _ hq,hq⟩

abbrev order (M : Z) (κ : Ord) (V : Z) := reverse (conditions M κ V)

theorem base (w : Founded M κ g) :
    Base (extension M g) (conditions M κ (extension M g)) (order M κ (extension M g)) :=
  revBase (w.forcing.zf w.gen)
    (internal w.model.1 w.card (w.forcing.zf w.gen) (w.forcing.ground w.gen))

theorem top (w : Founded M κ g) :
    IsTop (conditions M κ (extension M g)) (order M κ (extension M g)) (levy 0) := by
  have z : (0 : Ord) < κ := (Ordinal.omega0_pos).trans w.card.1
  have t := inside.mpr ⟨w.forcing.ground w.gen (Preserve.low (small_levy w.model.1 w.card z)),
    _,z,minimum w.model.1⟩
  refine ⟨t,?_⟩
  intro H h
  obtain ⟨_,α,_,u⟩ := inside.mp h
  obtain ⟨p,hp⟩ := u.nonempty
  refine reverse_mem.mpr ⟨h,t,fun q hq => up u hp (levy_mono zero_le hq) ?_⟩
  intro x hx
  obtain ⟨_,_,y,hy,_⟩ := (levy_mem.mp hq).2.2 _ hx
  simp at hy

end
end UniversalDet.Foundations.Partials
