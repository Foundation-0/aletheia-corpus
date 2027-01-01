import Continuum.FlatFrame
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {A₁ : ℕ → UniversalDet.Ord → Z} {F₁ R₁ : UniversalDet.Ord → UniversalDet.Ord}
local notation "D₀" => Δ 0
local notation "Good₀" => Limit.Good Ω Δ 0 A₁ F₁

def Flat (Ω : Cardinal.{0}) (K : Z) (κ : UniversalDet.Ord) :=
  Limit.Frame Ω.ord (fun _ => K) (fun _ => 0) κ

theorem link_basis (v : Vopenka Ω) (r : GraphStage Ω (Δ 1) D₀ ρ δ) :
    Basis D₀ ∧ (∃ κ, Flat Ω D₀ κ) ∧ UnboundedExtendibles D₀ := by
  have pre : Prefix Ω (Seed.aux D₀) (Reflected D₀) := by
    have z := r.ready.small r.ready.model.empty
    refine ⟨fun _ _ => z,fun _ _ => z,?_,?_,?_⟩
    · exact fun _ _ _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ _ _ _ _ _ h => (notMem_empty _ h).elim
  have h := list_links v r pre (fun _ => False) (fun _ _ => rfl) (F₁ := id) (fun _ z => z)
  refine ⟨⟨r.ready.model,r.ready.dependent,?_⟩,flat_frame v r.ready h (fun _ b => b.reflected),
    Exterior.unbounded (D := fun _ => D₀) (flat_tower r.ready (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le)) h⟩
  intro a i
  obtain ⟨κ,k,b,_,t⟩ := h a ((r.ready.same _).mpr i)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,σ,l⟩ := t _ b
  exact ⟨κ,k,_,_,_,σ,l⟩

theorem GraphStage.worlds_eq (r : GraphStage Ω J K ρ δ) :
    GraphStage Ω (worlds K J 1) (worlds K J 0) ρ δ := by
  simpa only [worlds,ite_eq_left,ite_eq_right,one_ne_zero,ite_false] using r

theorem GraphStage.basis (r : GraphStage Ω J K ρ δ) (v : Vopenka Ω) :
    Basis K ∧ (∃ κ, Flat Ω K κ) ∧ UnboundedExtendibles K := by
  have w := link_basis v r.worlds_eq
  simpa only [worlds,ite_eq_left] using w

theorem original_links (v : Vopenka Ω) (a : Next V₀ Ω₀ α) (b : Next V₀ α β) :
    ∀ ρ, ρ = α ∨ ρ = β → Basis (listModel V₀ ρ) ∧
      (∃ κ, Flat Ω (listModel V₀ ρ) κ) ∧ UnboundedExtendibles (listModel V₀ ρ) := by
  obtain ⟨d,r,s⟩ := both_exterior v a b
  intro u z
  have g : GraphStage Ω (Berkeley.N V₀).carrier (listModel V₀ u) u d := by
    rcases z with rfl|rfl
    · exact r
    exact s
  exact g.basis v
end
end CanonicalContinuum.Long
