import Continuum.CanonicalRow
namespace CanonicalContinuum.Stationary
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

theorem carried (d : Images M N γ η θ ζ f₁) (n : ModelsZFC N)
    (o : ∀ α : UniversalDet.Ord, α.toZFSet ∈ M → α.toZFSet ∈ N)
    (k : Λ ∈ M₀) (h : H ∈ M₀) (w : f₁ H ∈ N) (p : i ∈ Λ)
    (r : Row M Λ H i R) : f₁ R ∈ N := by
  have s := d.source.1
  have v := d.target
  have m := d.model
  have u := full_rank m.1 s
  have j := (full_row u k h).mpr r
  have a := s.trans _ k p
  have t := j.internal s k h p
  have z : InModel M₀ ![Λ,H,i,R] := by intro x; fin_cases x; exact k; exact h; exact a; exact t
  have y : Row D₀ (f₁ Λ) (f₁ H) (f₁ i) (f₁ R) :=
    ((row_code 0 1 2 3).transfer d.elem s.trans v.trans _ z).mp j
  have b := d.elem.maps k
  have l := (full_row (full_rank m.1 v) b (d.elem.maps h)).mp y
  have e := (maps_ordinal d.elem s.trans v.trans k (isOrdinal_toZFSet _)).toZFSet_rank_eq
  have g := (d.elem.mem a k).mp p
  have v' := Preserve.low b
  rw [← e] at l g v'
  have r' := o _ v'
  exact (l.other m n v' r' (Preserve.low (d.elem.maps h)) w).internal n.1 r' w g

theorem colors_up (s : X ⊆ H) : colors M K X ⊆ colors M K H := by
  intro y w
  obtain ⟨u,c⟩ := mem_sep.mp w
  refine mem_sep.mpr ⟨u,?_⟩
  intro C h t
  obtain ⟨a,i,j,k,p⟩ := c _ h t
  exact ⟨a,i,j,k,s p⟩

theorem paint (d : Images M N γ η θ ζ f₁) (n : ModelsZFC N)
    (o : ∀ α : UniversalDet.Ord, α.toZFSet ∈ M → α.toZFSet ∈ N)
    (l : Omega.Big M κ) (ht : κ < θ)
    (j : μ < κ) (s : Next M μ κ) (t : Next M η α) (p : α < κ) :
    ∃ R ∈ M, R ⊆ prod Λ Λ ∧ UniqueValues R ∧ Omega.Unbounded Λ (colors M Λ R) ∧ f₁ R ∈ N := by
  have m := d.model
  have k := l.card.1
  have e := d.width.card.1
  have g := (t.above m.1 e).trans p
  obtain ⟨X,h,u,z,c⟩ := ulam m l j s
  have y := partial_thin m.1 e ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr d.above⟩
    k k ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr p⟩ h u z
  obtain ⟨H,r,q,w⟩ := d.covers _ (d.above.trans g) ht X y
  have spread : Omega.Unbounded Λ (colors M Λ H) := by
    intro x a
    obtain ⟨b,v,x',bb⟩ := c _ a
    exact ⟨b,v,x',colors_up q bb⟩
  obtain ⟨i,a,b⟩ := thin_colors m l e t p r spread
  have full := full_rank m.1 d.source.1
  have k' := ranked k ht
  obtain ⟨s',r'⟩ := in_space.mp (mem_sep.mp r).1
  have inH := full.closed (d.source.1.product k' k') r' s'
  have tr : Row M Λ H i (Width.slice Λ Λ (rankedRows M Λ A₀ H) i) := spec a
  have l' := sub p.le a
  exact ⟨_,tr.internal m.1 k r' l',relation_iff.mp tr.1,tr.single m k r',b,
    carried d n o k' inH w l' tr⟩
end
end CanonicalContinuum.Stationary
