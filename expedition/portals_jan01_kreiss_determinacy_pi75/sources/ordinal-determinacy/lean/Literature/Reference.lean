import Literature.Strict
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {α β γ : Type}

theorem transfer [Fintype α] {p : Z → (α → Z) → Prop} (h : Expressible p)
    {j : Z → Z} (e : Elementary (fun _ => False) D N j)
    (m : D.IsTransitive) (n : N.IsTransitive) (v : α → Z) (hv : InModel D v) :
    p D v ↔ p N (j ∘ v) := by
  obtain ⟨φ,t⟩ := h
  let b := Fintype.equivFin α
  have w := e.2 _ (Comparison.Hull.rename b φ) (v ∘ b.symm) fun i => hv (b.symm i)
  have q : (j ∘ (v ∘ b.symm)) ∘ b = j ∘ v := by funext i; simp
  have r : (v ∘ b.symm) ∘ b = v := by funext i; simp
  rw [Comparison.Hull.sat_rename,Comparison.Hull.sat_rename,q,r,t _ m _ v hv,
    t _ n _ (j ∘ v) (fun i => e.1 _ (hv i))] at w
  exact w

/-- Default to the argument when the supplied relation does not have a
unique value. This keeps evaluation total in every transitive set. -/
def checkApp (F x : Z) := if ∃! y, pair x y ∈ F then ev F x else x

theorem checked (u : ∃! y, pair x y ∈ F) : checkApp F x = ev F x := ite_eq_left u

theorem unique_app (t : pair x y ∈ F) (u : ∀ z, pair x z ∈ F → z = y) :
    ev F x = y := by
  ext z
  rw [ev,mem_sUnion]
  refine ⟨fun ⟨_,p,k⟩ => u _ (mem_sep.mp p).2 ▸ k,fun k => ⟨y,mem_sep.mpr ⟨?_,t⟩,k⟩⟩
  exact mem_sUnion.mpr ⟨({x,y} : Z),mem_sUnion.mpr ⟨_,t,by simp [pair]⟩,by simp⟩

theorem app_old (m : D.IsTransitive) (f : F ∈ D) (s : x ∈ D) : checkApp F x ∈ D := by
  unfold checkApp
  split
  · obtain ⟨y,t,l⟩ := ‹∃! y, pair x y ∈ F›
    rw [unique_app t l]
    exact snd_in m (m _ f t)
  exact s

theorem app_code (f x y : α) : Expressible (fun _ v => v y = checkApp (v f) (v x)) := by
  let p := fun (W : Z) (v : α → Z) z =>
    pair (v x) z ∈ v f ∧ ∀ t ∈ W, pair (v x) t ∈ v f → t = z
  have defn : Expressible (fun W v => p W v (v y) ∨ ((¬ ∃ z ∈ W, p W v z) ∧ v y = v x)) := by
    unfold p
    firstOrder
  obtain ⟨φ,l⟩ := defn
  refine ⟨φ,?_⟩
  intro M m S v hv
  rw [l _ m _ _ hv]
  have a (z) (hz : pair (v x) z ∈ v f) := snd_in m (m _ (hv f) hz)
  have eq (z) : p M v z ↔ pair (v x) z ∈ v f ∧ ∀ t, pair (v x) t ∈ v f → t = z :=
    ⟨fun ⟨t,u⟩ => ⟨t,fun i j => u i (a _ j) j⟩,fun ⟨t,u⟩ => ⟨t,fun i _ => u i⟩⟩
  simp only [checkApp]
  split
  · obtain ⟨z,t,u⟩ := ‹∃! z, pair (v x) z ∈ v f›
    rw [unique_app t u]
    have d := (eq z).mpr ⟨t,u⟩
    exact ⟨fun b => u _ (b.resolve_right (fun q => q.1 ⟨z,a _ t,d⟩)).1,fun e => .inl (e.symm ▸ d)⟩
  have b : ¬ ∃ z ∈ M, p M v z := by
    rintro ⟨z,_,r⟩
    exact ‹¬ ∃! z, pair (v x) z ∈ v f› ⟨z,(eq z).mp r⟩
  exact ⟨fun e => (e.resolve_left fun l => b ⟨_,hv y,l⟩).2,fun e => .inr ⟨b,e⟩⟩

end Pullback

end
end UniversalDet.Literature
