import V3Invariant.Degrees
namespace V3Invariant.Degrees
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Definition CanonicalContinuum.Rebuild
open UniversalDet.Boundary
noncomputable section
variable {M V W I R F J L B X Y Q A K C D U p q z x y i j k b r t G H T : Z}
variable {κ β α : UniversalDet.Ord}
local notation "Λ" => κ.toZFSet
local notation "P₀" => poset M I R κ.toZFSet I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G

open CanonicalContinuum.Collapse UniversalDet.Search.Code.Collapse
variable {δ ι : UniversalDet.Ord}
local notation "ι₁" => ι.toZFSet
local notation "δ₁" => δ.toZFSet
local notation "P₁" => CanonicalContinuum.Collapse.conditions M ι.toZFSet δ.toZFSet
local notation "R₁" => reverse (CanonicalContinuum.Collapse.conditions M ι.toZFSet δ.toZFSet)
open Limit.Packing

def domainOf (L D p : Z) := L.sep fun i=>∃ y ∈ D, pair i y ∈ p

theorem countable_domain (m : ModelsZFC M) (a : Next M Ordinal.omega0 ι)
    (b : D ∈ M) (q : p ∈ M) :
    domainOf ι₁ D p ∈ Small.CountableIn M ι₁ ↔ ∃ x ∈ ι₁, BoundedAt ι₁ D p x := by
  have r := first_big m a
  have l := m.1
  have z : domainOf ι₁ D p ∈ M := Boundary.Rel.sep m.1 a.mem (by model)
  constructor
  · intro h
    rcases (TA.small_iff.mp h).2.2 with t|⟨f,v,j,k⟩
    · exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr r.uncountable,
        fun _ i _ y w=>(t ⟨_,mem_sep.mpr ⟨i,_,y,w⟩,rfl⟩).elim⟩
    have e : IsFunc omegaZ ι₁ f := by
      obtain ⟨u,g,t⟩ := isFunc_iff.mp j
      apply isFunc_iff.mpr
      refine ⟨fun _ h=>prod_sub (fun _ i=>i) sep_subset (u h),g,?_⟩
      intro i w
      obtain ⟨_,y,p⟩ := t i w
      exact ⟨_,(mem_sep.mp y).1,p⟩
    obtain ⟨β,y,o⟩ := r.reg _ r.uncountable _ v e
    refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ((r.limit l).succ_lt y),?_⟩
    intro i u x g t
    obtain ⟨n,w,p⟩ := k i (mem_sep.mpr ⟨u,x,g,t⟩)
    obtain ⟨d,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp u
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (Order.lt_succ_of_le (Ordinal.toZFSet_subset_toZFSet_iff.mp (o n w _ p)))
  rintro ⟨x,i,u⟩
  obtain ⟨β,s,rfl⟩ := Ordinal.mem_toZFSet_iff.mp i
  apply Foundations.Tower.count_of_lists l z sep_subset
  refine (a.small _ s).adjust (fun _ i=>i) ?_
  intro y h
  obtain ⟨t,c,w,k⟩ := mem_sep.mp h
  exact u y t c w k

theorem partial_iff (m : ModelsZFC M) (a : Next M Ordinal.omega0 ι) (b : δ₁ ∈ M) :
    p ∈ P₁ ↔ p ∈ M ∧ p ⊆ prod ι₁ δ₁ ∧ UniqueValues p ∧
      domainOf ι₁ δ₁ p ∈ Small.CountableIn M ι₁ := by
  rw [CanonicalContinuum.Collapse.mem]
  exact ⟨fun ⟨⟨u,q⟩,v,t⟩=>⟨q,u,v,(countable_domain m a b q).mpr t⟩,
    fun ⟨q,u,v,t⟩=>⟨⟨u,q⟩,v,(countable_domain m a b q).mp t⟩⟩

theorem first_properties (m : ModelsZFC M) (a : Next M Ordinal.omega0 ι)
    (v : Size M (reals M) δ) :
    Base M P₁ R₁ ∧ Forcing.IsTop P₁ R₁ ∅ ∧
      (∀ α < ι, OrdinalClosed M P₁ R₁ α) ∧ LiteralClosed M P₁ R₁ ∧
      (∀ p ∈ P₁, ∀ q ∈ P₁, ∃ F ∈ M, Permutes P₁ R₁ {∅} F ∧
        ∃ y ∈ P₁, pair p y ∈ F ∧ ∃ t ∈ P₁, pair t q ∈ R₁ ∧ pair t y ∈ R₁) ∧
      ∀ G, Generic M P₁ R₁ G → ⋃₀ G ∈ extension M G ∧ Approx.Surjects ι₁ δ₁ (⋃₀ G) := by
  have c := CanonicalContinuum.Collapse.context m a v
  refine ⟨c.base,c.greatest,fun _ i=>c.ordinal_closed i,c.closed,?_,fun _ g=>c.union_generic g⟩
  intro p i q j
  apply c.homogeneous p i q j
  refine ⟨∅,mem_singleton.mpr rfl,?_⟩
  intro t h _
  obtain rfl := mem_singleton.mp h
  exact c.greatest.2 _ c.greatest.1

theorem first_actual (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (a : Next M Ordinal.omega0 ι) (v : Size M (reals M) δ) (g : Generic M P₁ R₁ G) :
    CH V₀ ∧ Next V₀ Ordinal.omega0 ι ∧
      reals V₀ = reals M ∧
      ∀ f : ℕ → UniversalDet.Ord, seqZ (fun i=>(f i).toZFSet) ∈ V₀ ↔
        seqZ (fun i=>(f i).toZFSet) ∈ M := by
  have t : StageOne M ι δ G := ⟨m,cnt,a,v,g⟩
  have b := t.first.shared
  exact ⟨t.ch,old_first m.1 b a,reals_eq m.1 b.model.1 b.ground b.plays,b.ordinal_lists m.1⟩

theorem tags_any_copy (m : ModelsZF M) (c : Tag.length β ∈ M) (s : Y ∈ M)
    (u : ∀ y ∈ Y, y ⊆ β.toZFSet)
    (x : X ∈ M) {e : Z → Z} (f : graphOn (Tag.nodes (Tag.length β) Y) e ∈ M)
    (r : Tag.Copy (Tag.length β) Y X R e) :
    (∀ p ∈ Tag.nodes (Tag.length β) Y,
      (Tag.Marker X R (e p) ↔ ∃ i ∈ Tag.length β, p = Tag.mark i) ∧
      (Tag.Row X R (e p) ↔ ∃ A ∈ Y, p = Tag.atom A)) ∧
    (∀ A ∈ Y, ∀ i ∈ β.toZFSet, Tag.Bit M X R (e (Tag.atom A)) i ↔ i ∈ A) ∧
    ∀ S, Tag.Decoded M β.toZFSet X R S ↔ S ∈ Y := by
  have h := r.enum_mem m c s x f
  exact ⟨fun _ i=>⟨r.marker_iff i,r.row_iff i⟩,fun _ a _ i=>r.bit h a (Tag.embeds _ i),
    fun _=>r.recover h (Tag.embeds β) u⟩

end
end V3Invariant.Degrees
