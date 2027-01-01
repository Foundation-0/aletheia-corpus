import Literature.Positive
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {p : Z → Z → Prop}

theorem applyRel {β : Type} (hp : Pred₂ D p)
    {f g : (β → Z) → Z} (hf : Tm D f) (hg : Tm D g) :
    Rel D (fun v => p (f v) (g v)) :=
  hf.subst (P := fun v x => p x (g v))
    ((hg.lift some).subst (P := fun v y => p (v none) y) hp.use)

theorem bound (m : ModelsZF D) (a : A ∈ D) (hp : Pred₂ D p) :
    ∃ X ∈ D, ∀ x ∈ A, (∃ y ∈ D, p x y) → ∃ y ∈ X, p x y := by
  obtain ⟨γ,k,c,hc,φ,e⟩ := hp
  let T : Binary γ := fun V v x y => Holds V φ (Sum.elim (bindVar y (fun _ => x)) v)
  have defn : Definable T := by
    intro β f x y
    let l : Option Unit ⊕ γ → β := Sum.elim (Option.elim · y (fun _ => x)) f
    have r (v : β → Z) : v ∘ l = Sum.elim (bindVar (v y) (fun _ => v x)) (v ∘ f) := by
      funext i
      rcases i with (_|a)|b <;> rfl
    unfold T
    simpa only [r] using pure_expr φ l
  have w (x y : Z) (u : x ∈ D) (v : y ∈ D) : T D c x y ↔ p x y :=
    e (bindVar y (fun _ => x)) (by rintro (_|_); exact v; exact u)
  obtain ⟨X,r,s⟩ := Forcing.collection m a defn hc
  refine ⟨X,r,?_⟩
  rintro x t ⟨y,l,j⟩
  have o := m.trans _ a t
  obtain ⟨z,d,q⟩ := s _ t ⟨_,l,(w x y o l).mpr j⟩
  exact ⟨_,d,(w x z o (m.trans _ r d)).mp q⟩

end Pullback

end
end UniversalDet.Literature
