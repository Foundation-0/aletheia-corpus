import Continuum.LinkedHull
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

variable {A₂ : ℕ → UniversalDet.Ord → Z} {φ ψ : Form (Fin 1)}
variable {S₁ S₂ : Stages.Series}

variable {s₀ s₁ : Presentation} {B₀ : UniversalDet.Ord → Prop}
variable {r₀ r₁ : Recurrence.Rule} {P₁ P₂ R₂ G₁ G₂ U₁ U₂ : Z}
open UniversalDet.Limit.Family

open UniversalDet.Successor
variable {Q T₁ : Z} {a₀ : Set Z}

def widthAt (V : Z) (high : Bool) (ρ : UniversalDet.Ord) :=
  ∃ α β, Next V Ω₀ α ∧ Next V α β ∧ ρ = if high then β else α

theorem width_exists (m : ModelsZF M) (high : Bool) : ∃ r, widthAt M high r := by
  obtain ⟨α,a⟩ := next_exists m m.omega_mem
  obtain ⟨β,b⟩ := next_exists m a.mem
  exact ⟨_,α,β,a,b,rfl⟩

theorem width_definition (high : Bool) :
    ∃ φ : Form (Fin 1), ∀ M, ModelsZF M → ∀ r, widthAt M high r →
      ∀ x ∈ M, Holds M φ (fun _ => x) ↔ x ∈ listModel M r := by
  obtain ⟨f,g,t⟩ := widths
  obtain ⟨L,u⟩ := world_language Berkeley.language (if high then g else f)
  refine ⟨L.inside,?_⟩
  rintro M m r ⟨α,β,a,b,rfl⟩
  have p : Specifies (if high then g else f) M (if high then β else α).toZFSet := by
    cases high
    · exact (t M m _ _ a b).1
    exact (t M m _ _ a b).2
  exact (u M _ _ (auxiliary m p.1) (Berkeley.describes m) p).inside

theorem pull_lists {u : Hull Ω (listModel V₀ ρ) κ} {high : Bool} (v : Vopenka Ω)
    (w : widthAt V₀ high ρ) (c : Copy u V) (y : widthAt V high α) :
    u.ground = listModel V α := by
  obtain ⟨φ,h⟩ := width_definition high
  have a : listModel V₀ ρ ⊆ u.pi V := by rw [c.eq]; exact subset
  obtain ⟨m,s⟩ := pull_defined u.collapse.toMap c.mem (φ := φ) ⟨_,u.member,u.image⟩ a
    (by rw [c.eq]; exact h V₀ (base_zf v.1) _ w)
    (show listModel V α ⊆ V from subset) (h V c.model.1 _ y)
  exact u.collapse.toMap.inj u.member m (u.image.trans s.symm)

theorem copied_models (v : Vopenka Ω) (high : Bool) (φ ψ : Form (Fin 1))
    (cnt : a₀.Countable) :
    ∃ (V U : Z) (r : UniversalDet.Ord) (σ : Z → Z) (G P R H Q T : Z),
      ModelsZFC V ∧ (V : Set Z).Countable ∧ UnboundedExtendibles V ∧
      Limit.Map V V₀ σ ∧ V ∈ U ∧ (∀ x ∈ a₀, Limit.Named U σ x) ∧
      widthAt V high r ∧ ListsFrom (listModel V r) V r ∧
      Linked (pres φ) (pres ψ) U (listModel V r) G P R H Q T := by
  obtain ⟨r,w⟩ := width_exists (base_zf v.1) high
  obtain ⟨d,z⟩ : ∃ d, GraphStage Ω (Berkeley.N V₀).carrier (listModel V₀ r) r d := by
    obtain ⟨α,β,a,b,e⟩ := w
    obtain ⟨d,p,q⟩ := both_exterior v a b
    refine ⟨d,?_⟩
    rw [e]
    cases high
    · exact p
    exact q
  obtain ⟨κ,u,V,G,P,R,H,Q,T,c,n,k⟩ := linked_hull v z φ ψ cnt
  obtain ⟨s,y⟩ := width_exists c.model.1 high
  rw [pull_lists v w c y] at k
  refine ⟨V,u.M,s,u.pi,G,P,R,H,Q,T,c.model,c.count,c.large,c.map,c.mem,n,y,?_,k⟩
  obtain ⟨α,β,a,b,e⟩ := y
  obtain ⟨p,q⟩ := list_models c.model a b
  rw [e]
  cases high
  · exact p
  exact q
end
end CanonicalContinuum.Long
