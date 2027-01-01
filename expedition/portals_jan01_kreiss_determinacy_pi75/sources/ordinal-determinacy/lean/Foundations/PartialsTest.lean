import Foundations.FusionCapture

/-! Partial collapse generics in the tower world can be tested
using the ground rank cut as a set parameter. -/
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

def passes (K A H : Z) :=
  (∃ x ∈ H, x = x) ∧ (∀ p ∈ H, p ∈ A) ∧
  (∀ p ∈ H, ∀ q ∈ A, (∀ z ∈ q, z ∈ p) → q ∈ H) ∧
  (∀ p ∈ H, ∀ q ∈ H, ∃ r ∈ H, (∀ z ∈ p, z ∈ r) ∧ ∀ z ∈ q, z ∈ r) ∧
  ∀ D ∈ K, Dense (fun p => p ∈ A) (fun p q => ∀ z ∈ q, z ∈ p) D → ∃ p ∈ H, p ∈ D

theorem passes_iff (ha : A ∈ rankIn M κ) :
    passes (rankIn M κ) A H ↔ RevGen M A H := by
  constructor
  · rintro ⟨⟨x,hx,_⟩,c,u,d,j⟩
    apply reverse_generic (fun _ => Iff.rfl)
    exact ⟨⟨x,hx⟩,c,u,d,fun _ hd l => j _ (Cross.subset_in ha hd (fun _ k => l.1 _ k)) l⟩
  intro h
  obtain ⟨x,hx⟩ := h.nonempty
  refine ⟨⟨_,hx,rfl⟩,h.cond,fun _ k _ l => up h k l,
    fun _ k _ l => together h k l,?_⟩
  intro D hd e
  refine h.meet _ (Preserve.low hd) ⟨e.1,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,l⟩ := e.2.1 _ hp
    exact ⟨_,hq,reverse_mem.mpr ⟨e.1 _ hq,hp,l⟩⟩
  exact fun _ k _ l s => e.2.2 _ k _ l (reverse_mem.mp s).2.2

def sectionTest (V X o a A : Z) :=
  (∀ p ∈ A, p ∈ X) ∧ ∀ p ∈ X, p ∈ A ↔ Collapse.rows V o a p

theorem section_iff (v : ModelsZF V) (h : κ.toZFSet ∈ V) (l : α < κ) :
    sectionTest V (levy κ) omegaZ α.toZFSet A ↔ A = levy α := by
  have t (p) (hp : p ∈ levy κ) : p ∈ levy α ↔ Collapse.rows V omegaZ α.toZFSet p := by
    have a := levy_mem.mp hp
    rw [levy_mem,← levy_iff v (Limit.Packing.low v h l) (v.trans _ (levy_in v h) hp)]
    have b := (levy_iff v h (v.trans _ (levy_in v h) hp)).mpr a
    exact ⟨fun r => r.2.2,fun r => ⟨b.1,b.2.1,r⟩⟩
  constructor
  · intro b
    ext p
    exact ⟨fun k => (t _ (b.1 _ k)).mpr ((b.2 _ (b.1 _ k)).mp k),
      fun k => (b.2 _ (levy_mono l.le k)).mpr ((t _ (levy_mono l.le k)).mp k)⟩
  rintro rfl
  exact ⟨fun _ k => levy_mono l.le k,t⟩

end
end UniversalDet.Foundations.Partials
