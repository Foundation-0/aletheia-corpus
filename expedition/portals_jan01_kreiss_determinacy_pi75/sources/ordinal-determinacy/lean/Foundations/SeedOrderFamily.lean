import Foundations.SeedOrderSupport

/-! Construct the graph of ordinal readings on all countable subsets
of a support in the ground model. -/
namespace UniversalDet.Foundations.SeedOrder
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation
open OrderTest

theorem minimum (b : Basis M U Γ) (h : A ∈ CountableIn M U) :
    ∃ p, Tower.Least (conditions M U Γ) A p := by
  let H := conditions M U Γ
  have c := b.club
  have m := b.model.1
  obtain ⟨q,i,l⟩ := c.cofinal _ h
  let B := q.sep fun x => ∀ p ∈ H, (∀ y ∈ A, y ∈ p) → x ∈ p
  have hb : B ∈ M := by
    have t : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ p ∈ v (some 0), (∀ y ∈ v (some 1), y ∈ p) → v none ∈ p) := by firstOrder
    exact t.sep m (m.trans _ c.member i) ![H,A]
      (by intro j; fin_cases j; exact c.member; exact (countable_parts h).1)
  have r : B ⊆ q := sep_subset
  have v := count_subset m (c.domain i) hb r (show B ⊆ U from fun _ k => Blend.inside i (r k))
  refine ⟨B,condition_iff.mpr ⟨v,?_,?_⟩,fun _ x => mem_sep.mpr ⟨l x,fun _ _ t => t _ x⟩,
    fun _ j a _ x => (mem_sep.mp x).2 _ j a⟩
  · exact mem_sep.mpr ⟨(parts i).2.1,fun _ k _ => (parts k).2.1⟩
  intro f t x hx y hy z hz e
  have w (p) (j : p ∈ H) (a : ∀ u ∈ A, u ∈ p) :=
    (parts j).2.2 f t x ((mem_sep.mp hx).2 _ j a) y ((mem_sep.mp hy).2 _ j a) z hz e
  exact mem_sep.mpr ⟨w _ i (fun _ k => l k),w⟩

def Family (M P R N X V F : Z) :=
  ∀ A ∈ V, ∀ a ∈ M, pair A a ∈ F → Reads M P R N X A a

theorem family_code (p r n x v f : ι) :
    Expressible (fun W j => Family W (j p) (j r) (j n) (j x) (j v) (j f)) := by
  unfold Family
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  apply reads_code

structure Graph (M : Z) (κ : Ord) (U Γ X S F : Z) : Prop where
  member : F ∈ M
  func : IsFunc (CountableIn M S) (insert X X) F
  reads : Family M (conditions M U Γ) (endSteps (rankIn M κ) (conditions M U Γ))
    (filterName (conditions M U Γ)) X (CountableIn M S) F

theorem graph (b : Basis M U Γ) (cnt : (M : Set Z).Countable)
    (k : rankIn M κ ∈ M) (x : X ∈ M) (o : X.IsOrdinal) (s : Support M κ U Γ S) :
    ∃ F, Graph M κ U Γ X S F := by
  have m := b.model.1
  let P := conditions M U Γ
  let R := endSteps (rankIn M κ) P
  have i := b.club.member
  have d := step_base m k i
  have h := countable_in m s.member
  have y := m.adjoin x x
  let L : Forcing.Binary (Fin 4) := fun W v A a => Reads W (v 0) (v 1) (v 2) (v 3) A a
  have e : Definable L := by
    intro β v A a
    exact reads_code (v 0) (v 1) (v 2) (v 3) A a
  have w : InModel M ![P,R,filterName P,X] := by
    intro j; fin_cases j; exact i; exact d.order.order; exact filterName_mem m i; exact x
  obtain ⟨F,hf,f,q⟩ := Omega.select b.model h y (relation_mem m e w h y) (by
    intro A t
    obtain ⟨p,l⟩ := minimum b (count_mono t s.sub)
    have a : score M P R X p ∈ insert X X :=
      mem_insert_iff.mpr ((score_ord (p := p) d x o).eq_or_mem_of_subset o (by
        unfold score; exact sep_subset))
    exact ⟨_,a,relation_iff.mpr ⟨t,a,(reads_iff d cnt x).mpr ⟨_,l,rfl⟩⟩⟩)
  exact ⟨_,hf,f,fun _ _ _ _ z => (relation_iff.mp (q z)).2.2⟩

end
end UniversalDet.Foundations.SeedOrder
