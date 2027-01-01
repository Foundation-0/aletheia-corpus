import Continuum.TerminalExterior

/- Strengthen the read-only lifting calculation at a reflecting cut.
   Keep the full graph before restricting to an arbitrary lower rank. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

theorem vector (Q : Z → Z → Env (Fin n) → Prop)
    (c : ∀ {τ : Type} (x : τ) (f : Fin n → τ), Expressible (fun M v => Q M (v x) (v ∘ f)))
    (y : ι) : Expressible (fun M v => ∀ u, InModel (v y) u → Q M (v y) u) := by
  induction n with
  | zero =>
    obtain ⟨φ,h⟩ := c y Fin.elim0
    refine ⟨φ,fun M m S v i => (h M m S v i).trans ?_⟩
    exact ⟨fun e u _ => (show v ∘ Fin.elim0 = u from funext fun i => Fin.elim0 i) ▸ e,
      fun e => e _ (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    let P := fun M A (u : Env (Fin n)) => ∀ z ∈ A, Q M A (Fin.cons z u)
    have d : ∀ {τ : Type} (x : τ) (f : Fin n → τ),
        Expressible (fun M v => P M (v x) (v ∘ f)) := by
      intro τ x f
      unfold P
      apply Expressible.boundedAll
      have a := c (some x) (Fin.cons none (some ∘ f))
      have e (v : Option τ → Z) :
          v ∘ Fin.cons none (some ∘ f) = Fin.cons (v none) ((v ∘ some) ∘ f) := by
        funext i
        cases i using Fin.cases <;> simp
      simpa only [e,Function.comp_apply] using a
    obtain ⟨φ,h⟩ := ih P d
    refine ⟨φ,fun M m S v i => (h M m S v i).trans ?_⟩
    constructor
    · intro t u p
      have r := t (fun i => u i.succ) (fun i => p i.succ) _ (p 0)
      have eq : Fin.cons (u 0) (fun i => u i.succ) = u := by
        funext i; cases i using Fin.cases <;> simp
      exact eq ▸ r
    intro t u a z k
    apply t
    intro i
    cases i using Fin.cases with
    | zero => simpa using k
    | succ i => simpa using a i

def Faithful (φ : Form (Fin n)) (M A : Z) :=
  ∀ u, InModel A u → (Holds A φ u ↔ Holds M φ u)

theorem faithful_code (φ : Form (Fin n)) (x : ι) :
    Expressible (fun M v => Faithful φ M (v x)) := by
  unfold Faithful
  refine vector (fun M A u => Holds A φ u ↔ Holds M φ u) ?_ x
  intro τ i f
  apply Expressible.iff _ (Down.holds φ f)
  obtain ⟨p,e⟩ := Down.holds (relativize i f φ) id
  exact ⟨p,fun M m S v k => (e M m S v k).trans
    (sat_relativize (m _ (k i)) φ i f v rfl)⟩

theorem elementary_up (m : ModelsZF M) (t : N.IsTransitive)
    (e : Elementary (fun _ => False) M N j)
    (a : A ∈ M) (h : Elementary (fun _ => False) A M id) :
    Elementary (fun _ => False) (j A) N id := by
  refine ⟨fun _ z => t _ (e.maps a) z,?_⟩
  intro n φ u v
  have r := (faithful_code φ (0 : Fin 1)).transfer e m.trans t (fun _ => A) (fun _ => a)
  exact r.mp (fun w k => h.2 _ φ w k) u v

end
end CanonicalContinuum.Reuse
