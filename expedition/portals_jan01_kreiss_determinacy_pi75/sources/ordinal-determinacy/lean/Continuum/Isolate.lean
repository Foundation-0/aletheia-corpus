import Continuum.FirstError
namespace CanonicalContinuum.Recovery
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

open CanonicalContinuum.Stationary
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet

theorem isolate (m : ModelsZFC M) (l : I ∈ M) (v : Π₀ ∈ M) (size : ¬ Lists M I Π₀)
    (j : J ∈ M) (k : K ∈ M) (t : T ∈ M)
    (r : R ∈ M) (p : P ∈ M) (h : H ∈ M) (b : X ∈ M)
    (s : Survey M Π₀ J K R) (c : Choices M I J K T R P X H) :
    ∃ A ∈ M, A ⊆ K ∧ Lists M Π₀ A ∧ Settles J K T R P H X A := by
  by_contra bad
  have o := isOrdinal_toZFSet ρ
  have g := contests_mem m.1 v j k t r p h b
  have step : ∀ i ∈ Π₀, ∀ f ∈ M, IsFunc i K f →
      ∃ x ∈ K, pair f x ∈ contests M Π₀ J K T R P H X := by
    intro i i' f f' u
    obtain ⟨z,w⟩ := observed m.1 v k f' (isFunc_unique u)
    have fail : ¬ Settles J K T R P H X (seen Π₀ K f) :=
      fun a => bad ⟨_,z,sep_subset,w,a⟩
    unfold Settles at fail
    push Not at fail
    obtain ⟨x,x',a,a',y,y',c,d,e,q⟩ := fail
    have i₀ := in_histories (o.isTransitive _ i') f' u
    exact ⟨x,x',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i₀,x'⟩,a,a',y,y',c,d,
      fun _ r _ h p => e _ (mem_sep.mpr ⟨h,_,r,p⟩),q⟩⟩
  obtain ⟨F,f,u,d⟩ := history m v _ k _ g step
  obtain ⟨z,w⟩ := observed m.1 v k f (isFunc_unique u)
  obtain ⟨a,a',q⟩ := s.spans _ z sep_subset w
  have y := m.1.trans _ j a'
  have q' := all_errors (J := J) (P := P) (T := T) (H := H) (X := X) o a' q u
    (fun _ i _ x => (pair_filterPairs.mp (d _ i _ x)).2)
  have small : Lists M (slot T H a) Π₀ :=
    ⟨_,errors_mem m.1 v k t f p b y,errors_unique o,q'⟩
  exact size ((c.small _ a').chain small m.1 l (slot_mem m.1 t h y) v)

end
end CanonicalContinuum.Recovery
