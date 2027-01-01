import Continuum.ReadLevels
namespace CanonicalContinuum.Algebras
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Search.Code.Listing UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Successor UniversalDet.Companion UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Foundations.Construct
open CanonicalContinuum.Definition CanonicalContinuum.Referee
variable {V M B D K X C F S A x z J W I Y : Z} {η α β ρ : UniversalDet.Ord}
variable {ι : Type} {φ : Form (Fin 2)} {w : Form (Fin 1)}
local notation "L" => Expanded.carrier (N V)
local notation "E" => η.toZFSet
local notation "H" => sets V η.toZFSet
local notation "R" => ρ.toZFSet
variable {ℓ : Language} {Ω : Cardinal.{0}}

theorem class_of_description (h : Search.Code.Describes ℓ B (Long.bare J)) :
    Definition.Class B IsOrdinal J := by
  apply ((Pred.pure ℓ.inside).relabel (fun _ => ())).change
  intro v k
  exact h.inside _ (k ())

theorem same_lists (p : ListsFrom D V ρ) (q : ListsFrom D B ρ) (s : J ⊆ D) :
    Long.lists V R J = Long.lists B R J := by
  ext f
  rw [Long.lists_iff,Long.lists_iff]
  have fn (t : IsFunc R J f) : IsFunc R D f :=
    ⟨fun _ h => Coding.prod_sub (fun _ k => k) s (t.1 h),t.2⟩
  exact ⟨fun a => ⟨q.sub (p.closed f a.1 (fn a.2)),a.2⟩,
    fun a => ⟨p.sub (q.closed f a.1 (fn a.2)),a.2⟩⟩

theorem same_world (p : ListsFrom D V ρ) (q : ListsFrom D B ρ) (s : J ⊆ D)
    (v : Long.Setup V J R) (b : Long.Setup B J R)
    (o : ∀ η : UniversalDet.Ord, η.toZFSet ∈ V ↔ η.toZFSet ∈ B) :
    Long.world V J R = Long.world B J R := by
  have e (α : UniversalDet.Ord) : Long.seed V J R α = Long.seed B J R α := by
    unfold Long.seed
    rw [same_lists p q (J := rankIn J α) (fun _ i => s (rankIn_iff.mp i).1)]
  ext x
  rw [Long.in_world,Long.in_world]
  apply exists_congr
  intro α
  rw [← o]
  apply and_congr_right
  intro h
  unfold Long.part
  rw [mem_section v.model (v.seed_mem h) v.model.empty,
    mem_section b.model (b.seed_mem ((o _).mp h)) b.model.empty,e]
  exact exists_congr fun β => and_congr (o β) Iff.rfl

theorem from_letters (a : Same V B) (p : ListsFrom D V ρ) (q : ListsFrom D B ρ)
    (id : D = Long.listModel V ρ) (r : Recognizes V B φ) :
    L ⊆ D ∧ Definition.Class B IsOrdinal L ∧ Definition.Class B IsOrdinal D := by
  obtain ⟨l,u⟩ := uniform φ
  have d := u V B a r
  have v := Long.auxiliary a.ambient (p.sub p.width)
  have s : L ⊆ D := by rw [id]; exact v.inside
  have b := Long.setup a.model d a.inner.trans (q.sub q.width) (isOrdinal_toZFSet _)
  have e := id.trans (same_world p q s v b a.ords)
  refine ⟨s,class_of_description d,?_⟩
  have code := (Pred.of_code (T := IsOrdinal) a.model
    (Long.inner_code l (none : Option Unit) (some ()))).fix
    (parameter (q.sub q.width) (isOrdinal_toZFSet _))
  apply code.change
  intro f k
  rw [e]
  exact Long.inner_iff (E₀ := Long.bare L) b d (k ())

end
end CanonicalContinuum.Algebras
