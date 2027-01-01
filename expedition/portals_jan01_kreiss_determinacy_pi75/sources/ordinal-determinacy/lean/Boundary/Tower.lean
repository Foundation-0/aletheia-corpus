import Boundary.Recursion

namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Forcing
variable {K L H : Z}
local notation "C" => CountableIn

theorem Internal.symm (h : Internal D I J U V) : Internal D J I V U := by
  obtain ⟨S,T,⟨k⟩⟩ := h
  exact ⟨T,S,⟨k.symm⟩⟩

theorem tower_incompatible (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (k : OmegaOne D K) (hi : i ∈ D) (o : i.IsOrdinal) (a : j ∈ i) :
    ¬ Internal D (C D (level D K j)) (C D (level D K i))
      (quasi D (level D K j)) (quasi D (level D K i)) := by
  have b := m.trans _ hi a
  have f := level_definable m k.old
  exact high_incompatible m dc k (level_ge m k.old b (o.mem a))
    (quasi_ultra m dc ta (f.val b)) (f.val hi) (level_ord m k.old k.ord hi o)
    (bound_le m k.old hi o a) (quasi_ultra m dc ta (f.val hi))

def towerPair (D X Y : Z) :=
  Projects D (C D X) (C D Y) (quasi D X) (quasi D Y) (fun t => t ∩ X) ∧
  ¬ Internal D (C D X) (C D Y) (quasi D X) (quasi D Y) ∧
  ¬ Internal D (C D Y) (C D X) (quasi D Y) (quasi D X) ∧
  ¬ Disintegrates D (C D X) (C D Y) (quasi D X) (quasi D Y) (fun t => t ∩ X)

theorem pair_failure (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (k : OmegaOne D K) (hi : i ∈ D) (o : i.IsOrdinal) (a : j ∈ i) :
    towerPair D (level D K j) (level D K i) := by
  have f := level_definable m k.old
  have b := f.val (m.trans _ hi a)
  have l := f.val hi
  have s := (level_ord m k.old k.ord hi o).subset_of_mem (strict m k.old hi o a)
  have h := tower_incompatible m dc ta k hi o a
  exact ⟨projects m dc ta b l s,h,fun t => h t.symm,
    fun t => h ((canonical_iff m dc ta b l s).mpr t)⟩

/-- The height and the measure are given by fixed definitions.
Every internal ordinal segment is a graph in D. -/
theorem proper_class (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) :
    ∃ K, OmegaOne D K ∧ Fn D (level D K) ∧
      Fn D (fun i => quasi D (level D K i)) ∧
      (∀ i ∈ D, i.IsOrdinal →
        graphOn i (fun j => pair (level D K j) (quasi D (level D K j))) ∈ D ∧
        level D K i ∈ D ∧ (level D K i).IsOrdinal ∧ i ⊆ level D K i ∧ K ⊆ level D K i ∧
        FineMeasure D (level D K i) (quasi D (level D K i)) ∧
        ∀ j ∈ i, level D K j ∈ level D K i ∧ towerPair D (level D K j) (level D K i) ∧
          ∀ l ∈ j, ∀ t ∈ C D (level D K i), (t ∩ level D K j) ∩ level D K l = t ∩ level D K l) ∧
      (∀ X ∈ D, X.IsOrdinal → ∃ i ∈ D, i.IsOrdinal ∧ X ∈ level D K i) := by
  obtain ⟨K,k⟩ := first_uncountable m
  have f := level_definable m k.old
  have g : Fn D (fun i => quasi D (level D K i)) := Tm.canonical m f
  refine ⟨K,k,f,g,?_,?_⟩
  · intro i hi o
    refine ⟨graph_mem m hi (Tm.ordered m f g),f.val hi,level_ord m k.old k.ord hi o,
      level_cofinal m k.old k.ord hi o,level_ge m k.old hi o,quasi_ultra m dc ta (f.val hi),?_⟩
    intro j a
    have b := m.trans _ hi a
    exact ⟨strict m k.old hi o a,pair_failure m dc ta k hi o a,fun _ h t _ =>
      trace_restrict ((level_ord m k.old k.ord b (o.mem a)).subset_of_mem
        (strict m k.old b (o.mem a) h)) t⟩
  · intro X hx ox
    exact ⟨_,m.adjoin hx hx,isOrdinal_succ ox,
      level_cofinal m k.old k.ord (m.adjoin hx hx) (isOrdinal_succ ox) (mem_insert _ _)⟩

theorem uniform_failure (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) :
    bound D I I ∈ D ∧ (bound D I I).IsOrdinal ∧
    ∀ L ∈ D, L.IsOrdinal → bound D I I ⊆ L →
      ∀ U, IsMeasure D I U → ¬ Principal D I U →
        ¬ Internal D I (C D L) U (quasi D L) := by
  have t := hart_spec m (m.product (m.power _ hi) hi)
  exact ⟨t.1,t.2.1,fun _ hl ol b _ u h =>
    ordinal_obstruction m u o h hl ol b (quasi_ultra m dc ta hl)⟩

theorem principal_iff_tower (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (k : OmegaOne D K) (u : IsMeasure D I U) (o : I.IsOrdinal) :
    Principal D I U ↔ ∀ i ∈ D, i.IsOrdinal →
      Internal D I (C D (level D K i)) U (quasi D (level D K i)) := by
  constructor
  · intro h i a _
    have v := (quasi_ultra m dc ta ((level_definable m k.old).val a)).measure
    exact diagram_of_test m u v (commute_test m u v (principal_commutes m u v h))
  · intro h
    by_contra no
    obtain ⟨b,t,p⟩ := uniform_failure m dc ta (dom u) o
    exact p _ ((level_definable m k.old).val b) (level_ord m k.old k.ord b t)
      (level_cofinal m k.old k.ord b t) U u no (h _ b t)

/-- The obstruction also applies whenever just one ordinal pushforward
is nonprincipal. -/
theorem pushed_failure (m : ModelsZF D) (u : IsMeasure D I U)
    (hk : K ∈ D) (ok : K.IsOrdinal) {π : Z → Z} (hπ : graphOn I π ∈ D)
    (maps : ∀ i ∈ I, π i ∈ K) (nc : ¬ Principal D K (push D K U π))
    (hl : L ∈ D) (ol : L.IsOrdinal) (high : bound D I K ⊆ L)
    (v : FineMeasure D L V) : ¬ Internal D I (C D L) U V := by
  intro d
  refine obstruction m u hk ok hπ maps ?_ hl ol high v (diagram_test m d)
  rintro ⟨y,a⟩
  obtain ⟨i,h,rfl⟩ := a.get u
  have e := maps _ h
  refine nc ⟨_,e,?_⟩
  ext A
  rw [push,point,mem_sep,mem_sep]
  apply and_congr_right
  intro _
  exact (AE.by_agreement (p := fun i => π i ∈ A) (q := fun _ => π i ∈ A) u
    (a.mono u fun _ _ w => by rw [w])).trans (AE.const u)


end
end UniversalDet.Boundary

