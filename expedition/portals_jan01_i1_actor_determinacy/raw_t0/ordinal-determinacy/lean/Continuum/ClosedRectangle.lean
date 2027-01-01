import Continuum.ClosedWorlds
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Search.Code.Collapse
open CanonicalContinuum.Intermediate
local notation "C₀" => prod P Q
local notation "S₀" => pairOrder P R Q C₀
local notation "π₁" => Validation.first
local notation "π₂" => Coding.second
local notation "G₁" => project P R H π₁
local notation "G₂" => project Q (reverse Q) H π₂

theorem rectangle (b : Base M P R) (d : Q ∈ M) : Box M P R P Q C₀ :=
  ⟨b,b.order.conditions,d,b.model.product b.order.conditions d,fun _ h => h⟩

theorem rectangle_iff (b : Base M P R) (d : Q ∈ M) :
    relates S₀ (pair p a) (pair q c) ↔ relates R p q ∧ relates (reverse Q) a c := by
  let h := rectangle b d
  have parts {p a q c} (u : pair p a ∈ C₀) (v : pair q c ∈ C₀) :
      relates S₀ (pair p a) (pair q c) ↔ relates R p q ∧ c ⊆ a := by
    obtain ⟨w,z⟩ := pair_inj.mp (h.parts ⟨_,u⟩)
    obtain ⟨k,l⟩ := pair_inj.mp (h.parts ⟨_,v⟩)
    have t := h.relation ⟨_,u⟩ ⟨_,v⟩
    rwa [← w,← z,← k,← l] at t
  constructor
  · intro z
    have u := h.order.left z
    have v := h.order.right z
    obtain ⟨s,r⟩ := (parts u v).mp z
    exact ⟨s,reverse_mem.mpr ⟨(pair_mem_prod.mp u).2,(pair_mem_prod.mp v).2,r⟩⟩
  rintro ⟨s,t⟩
  obtain ⟨u,v,r⟩ := reverse_mem.mp t
  exact (parts (pair_mem_prod.mpr ⟨b.left s,u⟩) (pair_mem_prod.mpr ⟨b.right s,v⟩)).mpr ⟨s,r⟩

theorem graphs (b : Base M P R) (d : Q ∈ M) : graphOn C₀ π₁ ∈ M ∧ graphOn C₀ π₂ ∈ M := by
  let h := rectangle b d
  have eq (u : Letter C₀) : π₁ u.val = (h.first u).val ∧ π₂ u.val = (h.second u).val := by
    exact ⟨(congrArg π₁ (h.parts u)).trans (Validation.first_pair _ _),
      (congrArg π₂ (h.parts u)).trans (Coding.second_pair _ _)⟩
  have a : graphOn C₀ π₁ = letterZ h.first := by
    exact congrArg ZFSet.range (funext fun u : Letter C₀ => congrArg (pair u.val) (eq u).1)
  have c : graphOn C₀ π₂ = letterZ h.second := by
    exact congrArg ZFSet.range (funext fun u : Letter C₀ => congrArg (pair u.val) (eq u).2)
  rw [a,c]
  exact ⟨h.first_in,h.second_in⟩

theorem product_step (w : Step M P R t α) (u : Step M Q (reverse Q) a α) :
    Step M C₀ S₀ (pair t a) α := by
  have b := w.base
  have d := u.base.order.conditions
  let h := rectangle b d
  refine ⟨w.toWorld,h.order,⟨pair_mem_prod.mpr ⟨w.top.1,u.top.1⟩,?_⟩,?_⟩
  · intro r k
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp k
    exact (rectangle_iff b d).mpr ⟨w.top.2 _ hp,u.top.2 _ hq⟩
  intro f m e
  have o := b.model
  have i := compose_play o o.omega_mem h.points b.order.conditions h.first h.first_in f m
  have j := compose_play o o.omega_mem h.points d h.second h.second_in f m
  have s (n : ℕ) := (h.relation _ _).mp (e n)
  obtain ⟨p,hp,k⟩ := w.closed _ i (fun n => (s n).1)
  obtain ⟨q,hq,l⟩ := u.closed _ j (fun n => reverse_mem.mpr
    ⟨(h.second (f (n+1))).property,(h.second (f n)).property,(s n).2⟩)
  refine ⟨_,pair_mem_prod.mpr ⟨hp,hq⟩,fun n => ?_⟩
  rw [h.parts (f n)]
  exact (rectangle_iff b d).mpr ⟨k n,l n⟩

end
end CanonicalContinuum.Reflection
