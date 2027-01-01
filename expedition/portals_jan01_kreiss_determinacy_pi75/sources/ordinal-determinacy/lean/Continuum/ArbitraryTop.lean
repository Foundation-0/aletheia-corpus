import Continuum.FunctionSubstitution
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}

open CanonicalContinuum.Cone
variable {σ : Type} {π : Z → Prop} {φ : Form σ}

theorem every_top (b : Base M P R) (h : IsTop P R t) (w : RelativeHomogeneous M P R {t})
    (g : Generic M P R G) (j : IsTop P R z) : Decides M P R z G := by
  apply decides_of_move b j g
  intro p a
  obtain ⟨A,r,k,u,l,_⟩ := move_generic b.model b.model (fun _ h => h)
    b.order (b.model.sing (b.point h.1)) w a (fun _ _ => h.compatible _ _) g
  exact ⟨_,u,l,invariant b.model b.order.conditions r k (fun _ i => g.cond _ i)⟩

theorem top_code (p r t : ι) :
    Expressible (fun _ v => IsTop (v p) (v r) (v t)) := by
  unfold Forcing.IsTop relates; firstOrder

def Verdict (M P R : Z) (φ : Form σ) (v : Env σ) :=
  ∃ t ∈ M, IsTop P R t ∧ Forcing.top M P R t φ v

theorem verdict_iff [Fintype σ] (b : Base M P R) (h : IsTop P R t)
    (w : RelativeHomogeneous M P R {t}) (g : Generic M P R G)
    (φ : Form σ) (v : Env σ) (u : InModel M v) :
    Verdict M P R φ v ↔ Holds V₁ φ v := by
  constructor
  · rintro ⟨z,_,j,d⟩
    exact (every_top b h w g j φ v u).mp d
  exact fun a => ⟨_,b.point h.1,h,(top_iff b h w g (eval_extension _ _) φ v u).mpr a⟩

theorem verdict_pred [Fintype σ] (m : ModelsZF M) (d : Def M π P) (e : Def M π R)
    (φ : Form σ) : Pred M π (fun v => Verdict M P R φ v) := by
  have h₀ := Pred.of_code (T := π) m (forces_code φ (some none) (some (some none))
    none (fun i => some (some (some i))))
  let f : Three σ → Env (Option (Option σ)) → Z := fun i v =>
    bindVar (v none) (bindVar P (bindVar R
      (Iteration.check (v (some none)) ∘ v ∘ some ∘ some))) i
  have query := substitute_all h₀ (f := f) (by
    rintro (_|_|_|i)
    · exact FunctionDef.coord none
    · exact FunctionDef.constant d
    · exact FunctionDef.constant e
    exact FunctionDef.check m (FunctionDef.coord (some none))
      (FunctionDef.coord (some (some i))))
  have h₁ : Pred M π (fun v : Env (Option (Option σ)) => v none ∈ P) :=
    d.members.relabel (fun _ => none)
  have h₂ : Pred M π (fun v : Env (Option σ) => IsTop P R (v none)) :=
    ((Pred.of_code m (top_code none (some none) (some (some none)))).fix d).fix e
  apply (h₂.conj (h₁.conj query).bind).bind.change
  intro v _
  constructor
  · rintro ⟨z,hz,k,p,_,a,b⟩
    exact ⟨z,hz,k,p,a,b⟩
  rintro ⟨z,hz,k,p,a,b⟩
  exact ⟨z,hz,k,p,m.trans _ d.1 a,a,b⟩

end
end CanonicalContinuum.Referee
