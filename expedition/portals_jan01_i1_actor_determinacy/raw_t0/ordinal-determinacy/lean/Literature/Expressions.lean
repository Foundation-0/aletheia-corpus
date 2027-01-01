import Literature.Reference
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {α β γ : Type}

/-- One variable or one value of a graph at a variable. -/
abbrev Ref (β : Type) := β ⊕ (β × β)

def read (v : β → Z) : Ref β → Z
  | .inl i => v i
  | .inr (f,x) => checkApp (v f) (v x)

def shift (t : β → γ) : Ref β → Ref γ := Sum.map t (Prod.map t t)

theorem read_shift (t : β → γ) (v : γ → Z) (r : Ref β) :
    read v (shift t r) = read (v ∘ t) r := by cases r <;> rfl

theorem read_mem (m : D.IsTransitive) {v : β → Z} (hv : InModel D v) (r : Ref β) :
    read v r ∈ D := by
  rcases r with i|⟨a,b⟩
  · exact hv i
  exact app_old m (hv a) (hv b)

theorem read_code (x : β) (r : Ref β) : Expressible (fun _ v => v x = read v r) := by
  rcases r with i|⟨a,b⟩
  · exact Expressible.eq _ _
  exact app_code a b x

theorem atom (r s : Ref β) (p : Z → Z → Prop)
    (h : ∀ {γ : Type} (a b : γ), Expressible (fun _ v => p (v a) (v b))) :
    Expressible (fun _ v => p (read v r) (read v s)) := by
  have u : Expressible (fun W v => ∃ x ∈ W, x = read v r ∧ ∃ y ∈ W, y = read v s ∧ p x y) := by
    apply Expressible.bound
    apply Expressible.conj
    · simpa only [read_shift] using read_code none (shift some r)
    apply Expressible.bound
    apply Expressible.conj
    · simpa only [read_shift] using read_code none (shift some (shift some s))
    exact h _ _
  obtain ⟨q,a⟩ := u
  refine ⟨q,fun W m S v hv => (a W m S v hv).trans ?_⟩
  exact ⟨by rintro ⟨_,_,rfl,_,_,rfl,b⟩; exact b,fun b =>
    ⟨_,read_mem m hv r,rfl,_,read_mem m hv s,rfl,b⟩⟩

theorem read_formula (φ : Form α) (r : α → Ref β) :
    Expressible (fun W v => Holds W φ (read v ∘ r)) := by
  induction φ generalizing β with
  | eq i j => exact atom _ _ (· = ·) Expressible.eq
  | mem i j => exact atom _ _ (· ∈ ·) Expressible.member
  | pred i =>
    let k := Sum.elim id Prod.fst (r i)
    exact ⟨.neg (.eq k k),fun _ _ _ _ _ => iff_false_intro fun h => h rfl⟩
  | neg _ ih => exact (ih r).neg
  | conj _ _ ih jh => exact (ih r).conj (jh r)
  | ex φ ih =>
    change Expressible (fun W v => ∃ x ∈ W, Holds W φ (bindVar x (read v ∘ r)))
    apply Expressible.bound
    let u := fun i => Option.elim i (.inl none) (shift some ∘ r)
    have e (v : Option β → Z) : read v ∘ u = bindVar (v none) (read (v ∘ some) ∘ r) := by
      funext i
      rcases i with _|j
      · rfl
      exact read_shift some v (r j)
    simpa only [e] using ih u

end Pullback

end
end UniversalDet.Literature
