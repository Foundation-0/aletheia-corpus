import Continuum.BoundedLists
namespace CanonicalContinuum.Obstruction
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

open CanonicalContinuum.Stationary hiding turn
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet
open CanonicalContinuum.Definition
variable {Ξ : Z → Prop}
open CanonicalContinuum.Validation UniversalDet.Companion
open UniversalDet.Search.Code.Small
variable {σ₁ σ₂ : Strategy (Letter K)} {U₁ : Z}

open UniversalDet.ClubGame
variable {x₁ x₂ : Play (Letter K)}

local notation "Τ₀" => τ.toZFSet
variable {s₁ : Strategy (Letter κ.toZFSet)} {r₁ : Play (Letter η.toZFSet)}
local notation "S₀" => Ordinal.toZFSet (Order.succ σ)
variable {n₁ n₂ : ℕ} {a₁ a₂ b₁ b₂ : Z}

def NoAdd (V : Z) (r : Env (Fin 3)) :=
  ∀ f ∈ V, IsFunc (r 0) (r 1) f → f ∈ r 2

def Args (M K : Z) : Env (Fin 3) := ![omegaZ,K,sequences M K]

theorem args_in (m : ModelsZF M) (k : K ∈ M) : InModel M (Args M K) := by
  intro i; fin_cases i
  · exact m.omega_mem
  · exact k
  exact sequences_in m k

theorem no_add_iff (m : ModelsZFC M) (b : Base M P R) (g : Generic M P R G)
    (k : Λ ∈ M) (l : Ordinal.omega0 < κ) (u : Short M κ P) :
    NoAdd V₁ (Args M Λ) ↔ OldPlays M V₁ := by
  rw [← bounded_iff m (b.zfc g m.2).1 (b.ground g) k l (Gap.cover b g k l u)]
  refine ⟨fun h x v f => (mem_inter.mp (mem_sep.mp (show x ∈ sequences M Λ from h _ v f)).1).2,?_⟩
  intro h F i t
  exact mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr t.1,h _ i t⟩,t⟩

theorem no_add_code : Expressible NoAdd := by
  unfold NoAdd; firstOrder

/-- The condition forces the bounded check. Its correctness in every
generic extension follows from the same ground bound on the order. -/
theorem list_cone (m : ModelsZFC M) (b : Base M P R) (g : Generic M P R G) (u : Often V₁) :
    ∃ (κ : UniversalDet.Ord) (t p : Z) (ψ : Form (Fin 3)),
      κ.toZFSet ∈ M ∧ Ordinal.omega0 < κ ∧ Short M κ P ∧ t ∈ G ∧ p ∈ G ∧ relates R p t ∧
      forces M P R p ψ (Iteration.check t ∘ Args M κ.toZFSet) ∧
      ∀ H, Generic M P R H → t ∈ H →
        (Holds (extension M H) ψ (val H ∘ (Iteration.check t ∘ Args M κ.toZFSet)) ↔
          OldPlays M (extension M H)) ∧
        (p ∈ H → OldPlays M (extension M H)) := by
  obtain ⟨t,h⟩ := g.nonempty
  have z := b.point (g.cond _ h)
  have n : P.Nonempty := ⟨_,g.cond _ h⟩
  obtain ⟨α,d⟩ := Collapse.size_exists m b.order.conditions n
  obtain ⟨F,a,s,_⟩ := d.bijection m b.order.conditions n
  let κ := Order.succ (max α Ordinal.omega0)
  have w : max α Ordinal.omega0 < κ := Order.lt_succ _
  obtain ⟨l,i⟩ := max_lt_iff.mp w
  have k := up m.1 (max_mem d.mem m.1.omega_mem)
  have y : Short M κ P := ⟨α,l,F,a,s⟩
  obtain ⟨ψ,c⟩ := no_add_code
  let r := Iteration.check t ∘ Args M κ.toZFSet
  have v : InModel M r := fun j => check_mem m.1 z (args_in m.1 k j)
  have spec (H) (f : Generic M P R H) (e : t ∈ H) :
      Holds (extension M H) ψ (val H ∘ r) ↔ OldPlays M (extension M H) := by
    have eq : val H ∘ r = Args M κ.toZFSet := funext fun _ => val_check e _
    rw [eq,← no_add_iff m b f k i y]
    exact c _ (b.zfc f m.2).1.trans (fun _ => False) _ (fun j => b.ground f (args_in m.1 k j))
  have old := all_plays (M := M) ⟨m,P,R,G,b,g,rfl⟩ u
  obtain ⟨q,j,e⟩ := (b.truth g ψ r v).mp ((spec G g h).mpr old)
  obtain ⟨p,p',a₁,a₂⟩ := g.directed _ h _ j
  have decision := b.monotone a₂ e
  exact ⟨κ,t,p,ψ,k,i,y,h,p',a₁,decision,fun H f z =>
    ⟨spec _ f z,fun y => (spec _ f z).mp (b.sound f y ψ r v decision)⟩⟩

theorem through_condition (m : ModelsZFC M) (b : Base M P R) (g : Generic M P R G)
    (u : UniversalOD V₁) : ∃ p ∈ G, ∀ H, Generic M P R H → p ∈ H → OldPlays M (extension M H) := by
  obtain ⟨_,t,p,_,_,_,_,e,i,r,_,h⟩ := list_cone m b g (often (b.zfc g m.2) u)
  exact ⟨p,i,fun H f z => (h _ f (f.upward _ z _ (g.cond _ e) r)).2 z⟩

end
end CanonicalContinuum.Obstruction
