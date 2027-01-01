import Continuum.RecoverGraph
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


theorem pull (d : Images M N γ η θ ζ f₁) (n : ModelsZFC N) (k : Λ ∈ M₀)
    (k' : Λ ∈ N) (d' : f₁ Λ ∈ N) (g : graphOn Λ f₁ ∈ N)
    (s' : H ⊆ prod Λ Λ) (h : H ∈ M) (r : f₁ H ∈ N) : H ∈ N := by
  have a := d.source.1
  have b := d.target
  have u := (full_rank d.model.1 a).closed (a.product k k) h s'
  have v (x) (w : x ∈ Λ) := (d.elem.mem (a.trans _ k w) k).mp w
  let F := graphOn Λ f₁
  have eq : H = backward (f₁ Λ) Λ Λ F F (f₁ H) := by
    ext z
    constructor
    · intro p
      obtain ⟨x,x',y,y',rfl⟩ := mem_prod.mp (s' p)
      exact pair_filterPairs.mpr ⟨s' p,_,v _ x',_,v _ y',d.elem.entry a.trans b.trans u p,
        pair_graphOn.mpr ⟨x',rfl⟩,pair_graphOn.mpr ⟨y',rfl⟩⟩
    intro p
    have sub' : backward (f₁ Λ) Λ Λ F F (f₁ H) ⊆ prod Λ Λ := by
      unfold backward filterPairs; exact sep_subset
    obtain ⟨x,x',y,y',rfl⟩ := mem_prod.mp (sub' p)
    obtain ⟨_,t,_,i,_,w,j,q⟩ := pair_filterPairs.mp p
    have l := a.trans _ k x'
    have m := a.trans _ k y'
    have z' := a.ordered l m
    apply (d.elem.mem z' u).mpr
    rw [d.elem.ordered a.trans b.trans l m z',← (pair_graphOn.mp j).2,← (pair_graphOn.mp q).2]
    exact w
  rw [eq]
  exact backward_mem n.1 d' k' k' g g r

theorem large_graph (d : Images M N γ η θ ζ f₁)
    (r : Minor M V ν) (e : Keeps M V) (w : Minor N V ν) (z : Keeps N V)
    (p : Ordinal.omega0 < ν) (q : ν < κ) (l : Omega.Big M κ) (ht : κ < θ)
    (j : μ < κ) (s : Next M μ κ) (t : Next M η α) (u : α < κ) :
    graphOn Λ f₁ ∈ N := by
  have k := ranked l.card.1 ht
  have o (β : UniversalDet.Ord) (i : β.toZFSet ∈ M) := w.ground.ordinal (r.ground.sub i)
  have a := d.above.trans ((t.above d.model.1 d.width.card.1).trans u)
  have h := low d.model.1 l.card.1 q
  obtain ⟨R,b,v,y,x,g⟩ := paint d w.1 o l ht j s t u
  obtain ⟨K,c⟩ := scale d l ht
  have long := image_tall d l ht a p q.le
  have n : f₁ Λ ∈ N := by
    rw [← long.ord.toZFSet_rank_eq]
    exact o _ (by rw [long.ord.toZFSet_rank_eq]; exact long.mem)
  have j' : f₁ (colors M Λ R) ∈ N := by
    rw [palette_image d k b v]
    exact colors_same long r e w z h g
  have b' := colors_same (c.tall d.model l p q.le) r e w z h g
  exact read_image d w.1 l ht a (o _ l.card.1) n (colors_mem d.model.1 l.card.1 b)
    sep_subset x j' b' (image_colors d l ht c b v y)

end
end CanonicalContinuum.Stationary
