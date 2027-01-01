import Foundations.ResidualTotal

/-! Transport countability from the tower side, and record the
ground rank slices by a set in the ground. -/
namespace UniversalDet.Foundations.Residual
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
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

def SmallSets (M : Z) (κ : Ord) (V : Z) :=
  (∀ x ∈ rankIn M κ, x ∈ CountableIn V x) ∧
    κ.toZFSet ∉ CountableIn V κ.toZFSet

theorem small_sets (d : Ground M κ) (gen : Gen M κ g) (f : Second M κ g F) :
    SmallSets M κ (extension M (⋃₀ F)) := by
  have w := d.run gen
  have b := Partials.base w
  have e (x) (h : x ∈ M) :
      CountableIn (extension M (⋃₀ F)) x = CountableIn (extension M g) x := by
    rw [← same_countable (d.collapse.zf (d.full gen f)) (Partials.collapse_sub w f)
      (Partials.old_collapse w d.count d.unb f) (d.collapse.ground (d.full gen f) h)]
    exact same_countable b.model (b.ground f)
      ((Partials.total w d.count d.unb).old b f) (d.tower.ground gen h)
  constructor
  · intro x hx
    rw [e _ (Preserve.low hx)]
    exact count_of_lists b.model (d.tower.ground gen (Preserve.low hx)) (fun _ a => a)
      (Subtower.count_below w hx)
  rw [e _ d.card.2.1.1,Subtower.first_uncountable d.model d.count d.unb d.card gen]
  exact lt_irrefl _

def slices (M : Z) (κ : Ord) :=
  (prod κ.toZFSet (rankIn M κ)).sep fun z =>
    ∃ a ∈ κ.toZFSet, ∃ X ∈ rankIn M κ, z = pair a X ∧ Limit.Hierarchy.Value M a X

theorem slices_mem (d : Ground M κ) : slices M κ ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 2) → Z) =>
      ∃ a ∈ v (some 0), ∃ X ∈ v (some 1), v none = pair a X ∧ Limit.Hierarchy.Value W a X) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply Limit.Hierarchy.code_value
  exact c.sep d.model.1 (d.model.1.product d.card.2.1.1 d.cap) ![κ.toZFSet,rankIn M κ] (by
    intro i; fin_cases i; exact d.card.2.1.1; exact d.cap)

theorem slice (d : Ground M κ) (l : α < κ) :
    pair α.toZFSet X ∈ slices M κ ↔ X = rankIn M α := by
  have u := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  have y := d.model.1.trans _ d.card.2.1.1 u
  constructor
  · intro h
    obtain ⟨_,_,_,x,e,t⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact (Limit.Hierarchy.value_iff d.model.1 y (Preserve.low x)).mp t
  rintro rfl
  have x := d.model.1.rank_mem y
  have z := rankIn_iff.mpr ⟨x,(rankIn_le _ _).trans_lt l⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨u,z⟩,_,u,_,z,rfl,
    (Limit.Hierarchy.value_iff d.model.1 y x).mpr rfl⟩

theorem slices_club (d : Ground M κ) (v : ModelsZFC V) (i : M ⊆ V)
    (hu : U ∈ V) (s : rankIn M κ ⊆ U) :
    HoldsClub V U (fun a => ∀ α < κ, α.toZFSet ∈ a → rankIn M α ∈ a) := by
  let T : Rule3 (Fin 2) := fun _ r x _ z => x ∈ r 0 → pair x z ∈ r 1
  have c : Described3 T := by intro β r x y z; unfold T; firstOrder
  have h : InModel V ![κ.toZFSet,slices M κ] := by
    intro j; fin_cases j; exact i d.card.2.1.1; exact i (slices_mem d)
  have k := answer_club v hu c h (by
    intro x hx _ _
    by_cases e : x ∈ κ.toZFSet
    · obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp e
      have a := d.model.1.rank_mem (d.model.1.trans _ d.card.2.1.1 e)
      exact ⟨_,s (rankIn_iff.mpr ⟨a,(rankIn_le _ _).trans_lt l⟩),fun _ => (slice d l).mpr rfl⟩
    exact ⟨_,hx,fun a => (e a).elim⟩)
  apply k.mono
  intro a _ w α l x
  obtain ⟨_,j,b⟩ := w _ x _ x
  exact (slice d l).mp (b (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) ▸ j

end
end UniversalDet.Foundations.Residual
