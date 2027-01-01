import Continuum.SolovayTest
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


theorem full_often (u : Full M V) (k : K ∈ M) :
    Often M omegaZ K R y ↔ Often V omegaZ K R y := by
  constructor
  · intro t C h c
    obtain ⟨a,j,p,q,v⟩ := t C (u.closed k h c.1) c
    exact ⟨a,j,p,count_up u.sub q,v⟩
  intro t C h c
  obtain ⟨a,j,p,⟨l,F,z,r,s⟩,v⟩ := t C (u.sub h) c
  exact ⟨a,j,p,⟨l,F,u.graph u.base.omega_mem (u.base.trans _ k j) z r,r,s⟩,v⟩

def Palette (M ω K R S : Z) := (∀ y ∈ S, y ∈ K) ∧
  ∀ y ∈ K, y ∈ S ↔ Often M ω K R y

theorem palette_iff (u : Full M V) (k : K ∈ M) :
    Palette M omegaZ K R S ↔ S = colors V K R := by
  constructor
  · rintro ⟨w,t⟩
    ext y
    rw [colors,mem_sep,← full_often u k]
    exact ⟨fun h => ⟨w _ h,(t _ (w _ h)).mp h⟩,fun h => (t _ h.1).mpr h.2⟩
  rintro rfl
  exact ⟨fun _ h => (mem_sep.mp h).1,fun _ h =>
    mem_sep.trans ((and_iff_right h).trans (full_often u k).symm)⟩

theorem palette_image (d : Images M N γ η θ ζ f₁) (k : Λ ∈ M₀)
    (h : R ∈ M) (s' : R ⊆ prod Λ Λ) :
    f₁ (colors M Λ R) = colors M (f₁ Λ) (f₁ R) := by
  have v := full_rank d.model.1 d.source.1
  have w := full_rank d.model.1 d.target
  have r := v.closed (d.source.1.product k k) h s'
  have u := v.closed k (colors_mem d.model.1 (v.sub k) h) (show colors M Λ R ⊆ Λ from sep_subset)
  have e : Expressible (fun V (p : Fin 4 → Z) => Palette V (p 0) (p 1) (p 2) (p 3)) := by
    unfold Palette
    apply Expressible.conj
    · firstOrder
    apply Expressible.boundedAll
    apply Expressible.iff (Expressible.member _ _) (often_code _ _ _ _)
  have a : InModel M₀ ![omegaZ,Λ,R,colors M Λ R] := by
    intro i; fin_cases i; exact v.base.omega_mem; exact k; exact r; exact u
  have o : f₁ omegaZ = omegaZ := d.moves.1 _ d.original.1
  have z : Palette D₀ (f₁ omegaZ) (f₁ Λ) (f₁ R) (f₁ (colors M Λ R)) :=
    (e.transfer d.elem v.base.trans w.base.trans _ a).mp ((palette_iff v k).mpr rfl)
  rw [o] at z
  exact (palette_iff w (d.elem.maps k)).mp z

theorem image_above (d : Images M N γ η θ ζ f₁) (k : Λ ∈ M₀)
    (h : γ < κ) : Λ ∈ f₁ Λ := by
  have o := maps_ordinal d.elem d.source.1.trans d.target.trans k (isOrdinal_toZFSet _)
  have r := Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  have p := (d.elem.mem (d.source.1.trans _ k r) k).mp r
  have t := Ordinal.toZFSet_mem_toZFSet_iff.mpr (rankIn_iff.mp k).2
  rw [Ordinal.rank_toZFSet] at t
  exact o.mem_trans t (o.mem_trans d.moves.2 p)

end
end CanonicalContinuum.Stationary
