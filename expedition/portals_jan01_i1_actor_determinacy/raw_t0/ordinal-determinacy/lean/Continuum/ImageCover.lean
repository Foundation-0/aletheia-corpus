import Continuum.JumpQueries
namespace CanonicalContinuum.Width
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
variable {Φ : Query}
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

structure Images (M N : Z) (γ η θ ζ : UniversalDet.Ord) (j : Z → Z) : Prop where
  model : ModelsZFC M
  source : ModelsZFC (rankIn M θ)
  target : ModelsZF (rankIn M ζ)
  graph : graphOn (rankIn M θ) j ∈ M
  elem : Elementary (fun _ => False) (rankIn M θ) (rankIn M ζ) j
  moves : MovesPast j γ θ
  original : ExtendibleIn M γ
  width : Omega.Big M η
  above : γ < η
  below : η < θ
  th : θ.toZFSet ∈ M
  ze : ζ.toZFSet ∈ M
  covers : ∀ α : UniversalDet.Ord, γ < α → α < θ →
    ∀ X ∈ Thin M η.toZFSet α.toZFSet α.toZFSet,
    ∃ H ∈ Thin M η.toZFSet α.toZFSet α.toZFSet, X ⊆ H ∧ j H ∈ N

def Wide (M : Z) (γ η : UniversalDet.Ord) := ExtendibleIn M γ ∧ Omega.Big M η ∧
  γ < η ∧ Lists M η.toZFSet (rankIn M γ)

theorem max_mem (a : α.toZFSet ∈ M) (b : β.toZFSet ∈ M) : (max α β).toZFSet ∈ M := by
  rcases le_total α β with l|l
  · rwa [max_eq_right l]
  rwa [max_eq_left l]

theorem choose_wide (m : ModelsZFC M) (large : UnboundedExtendibles M) :
    ∃ γ η, Wide M γ η := by
  obtain ⟨γ,_,c⟩ := large _ m.1.omega_mem
  have u := m.1.rank_mem c.2.1.1
  have n : (rankIn M γ).Nonempty := ⟨_,ranked m.1.omega_mem c.1⟩
  obtain ⟨α,i⟩ := Collapse.size_exists m u n
  obtain ⟨f,h,p,_⟩ := i.bijection m u n
  obtain ⟨η,t,d⟩ := large _ (max_mem c.2.1.1 i.mem)
  obtain ⟨l,r⟩ := max_lt_iff.mp t
  exact ⟨γ,η,c,High.big m.1 d,l,smaller_list (show Short M η (rankIn M γ) from ⟨α,r,f,h,p⟩)⟩

theorem image_cover (m : ModelsZFC M) (b : Base M P R) (g : Generic M P R G)
    (r : Geology.Ground N V₁) (large : UnboundedExtendibles M)
    (u : Wide M γ η) (a : α.toZFSet ∈ M) :
    ∃ θ ζ j, α < θ ∧ Images M N γ η θ ζ j := by
  obtain ⟨κ,δ,t,T,c⟩ := prepare m b g r
  obtain ⟨ξ,z,e,p,d,y,r'⟩ := c.bound
  obtain ⟨sc,l,lt,w⟩ := u
  obtain ⟨θ,h,o⟩ := large _ (max_mem (max_mem a z) l.card.1)
  obtain ⟨h',k⟩ := max_lt_iff.mp h
  obtain ⟨a',xi⟩ := max_lt_iff.mp h'
  have hi := lt.trans k
  obtain ⟨ζ,j,v,j',f,mov⟩ := sc.2.2 θ hi o.2.1.1
  have s := Magidor.zfc m (supercompact_of_extendible m.1 o)
  have tr := rankIn_trans m.1.trans ζ
  have eq : j omegaZ = omegaZ := mov.1 _ sc.1
  have dest := f.zf_up s.1 tr (eq ▸ f.maps s.1.omega_mem)
  refine ⟨θ,ζ,j,a',m,s,dest,j',f,mov,sc,l,lt,k,o.2.1.1,v,?_⟩
  intro β i₁ i₂ X x'
  have k' := ranked l.card.1 k
  have i := ranked sc.2.1.1 hi
  have o' := s.1.rank_mem i
  have p' := ranked (Limit.Packing.low m.1 o.2.1.1 i₂) i₂
  have full := full_rank m.1 s.1
  have tall := big_down full.sub k' l
  have j₁ := nested (M := M) hi.le
  have z' := full.lists k' o' (by rw [j₁]; exact ⟨_,ranked m.1.omega_mem sc.1⟩) (j₁.symm ▸ w)
  have thin := full.thin k' p' p'
  obtain ⟨H,q,x,g'⟩ := common s tall p' p'
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr i₁⟩ (possible_code visibleForm) o' z' (thin.symm ▸ x')
  exact ⟨H,thin ▸ q,x,c.jump s.1 dest f p' k' i i₁ lt mov.2 (e.trans xi)
    (p.trans xi) (d.trans xi) (y.trans xi) (fun q z => (r' q z).trans xi) q g'⟩
end
end CanonicalContinuum.Width
