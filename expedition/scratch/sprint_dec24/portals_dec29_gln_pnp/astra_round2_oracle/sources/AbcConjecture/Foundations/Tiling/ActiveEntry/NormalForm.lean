module

public import AbcConjecture.Foundations.Tiling.ActiveEntry.Object

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.ActiveEntry
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : CapData B}

theorem exists_tables_rename (t : Tables D Z' W') {S : Fam B Z' W' V X'} {T : Fam B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : Tables D Z W, (∀ b, t'.idle b = t.idle b) ∧ (∀ i, t'.slack i = t.slack i) ∧
      Res (t.active S) (t'.active T) := by
  let t' : Tables D Z W :=
    { Lb := t.Lb, Dm := t.Dm, Dc := t.Dc, η := t.η
      u := fun b l z => k (t.u b l (e.symm z))
      θ := fun b l z => t.θ b l (e.symm z) }
  let r : ∀ p, legs X' t.actLegs p → legs X t'.actLegs p := fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t', fun _ => rfl, fun _ => rfl, Res.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h, t', r, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

variable {Lb Dm : Type} {Dc : D.J → Type} [Fintype Lb] [Nonempty Lb] [Fintype Dm] [Nonempty Dm]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def fill (l : B → Fin n → Lb) (x : ∀ p, Fin n → objLegs D Lb Dm Dc X p) : ∀ p, Fin n → objLegs D Lb Dm Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.pairNode j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem tensorPow_obj_apply (T : Fam B Z W V X) (z : B → Fin n → Z × Lb) (w : B → Fin n → W)
    (x : ∀ p, Fin n → objLegs D Lb Dm Dc X p) : (obj D Lb Dm Dc T).pw n z w x =
      if x = fill (fun b i => (z b i).2) x ∧
          ∀ a, D.capOf a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.pw n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [Fam.pw, obj, Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j

open Classical in
def tablesOf (u : B → (Fin n → Z × Lb) → Fin n → W) (θ : B → (Fin n → Z × Lb) → ℚ)
    (φ : D.J → (∀ p, Fin n → objLegs D Lb Dm Dc X p) → ℚ) (x₀ : ∀ p, Fin n → objLegs D Lb Dm Dc X p) :
    Tables D (Fin n → Z) (Fin n → W) where
  Lb := Fin n → Lb
  Dm := Fin n → Dm
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def activeEntryLetters (u : B → (Fin n → Z × Lb) → Fin n → W) (θ : B → (Fin n → Z × Lb) → ℚ)
    (φ : D.J → (∀ p, Fin n → objLegs D Lb Dm Dc X p) → ℚ) (x₀ : ∀ p, Fin n → objLegs D Lb Dm Dc X p) :
    ∀ p, (Fin n → objLegs D Lb Dm Dc X (.inl p)) → legs (fun v => Fin n → X v) (tablesOf u θ φ x₀).actLegs p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def splitWords : (B → Fin n → Lb) × (B → Fin n → Z) ≃ (B → Fin n → Z × Lb) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem ite_sum_zero {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    (if c then ∑ z, f z else 0) = ∑ z, if c then f z else 0 := by
  split_ifs <;> simp

theorem evalNew_obj {P₀ : Type} (T : Fam B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × Lb) → Fin n → W) (θ : B → (Fin n → Z × Lb) → ℚ)
    {φ : D.J → (∀ p, Fin n → objLegs D Lb Dm Dc X p) → ℚ} (hφ : LocalAtNew (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → objLegs D Lb Dm Dc X p) :
    evalNew (Sum.map pl id) φ (((obj D Lb Dm Dc T).pw n).close u θ) x =
      (tablesOf u θ φ x₀).active (T.pw n) fun p => activeEntryLetters u θ φ x₀ p (x (.inl p)) := by
  classical
  have hold : ∀ (l : B → Fin n → Lb) (x' : ∀ p, Fin n → objLegs D Lb Dm Dc X p),
      (∀ p, (Sum.map pl id p).isLeft → x' p = x p) → x' = fill l x' → x' = fill l x := fun l x' h1 h2 => by
    have h3 : ∀ p, x' (.inl p) = x (.inl p) := fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [fill, h3]
  have hnew : ∀ (l : B → Fin n → Lb) p, (Sum.map pl id p).isLeft → fill l x p = x p := fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ' : ∀ (l : B → Fin n → Lb) j, φ j (fill l x) = (tablesOf u θ φ x₀).η j (l (D.pairNode j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) := fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl : j' = j := by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [evalNew, Fam.close, mul_sum, Tables.active]
  simp only [ite_sum_zero]
  rw [sum_comm, ← (splitWords (B := B) (Z := Z) (Lb := Lb) (n := n)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fill l x) _ (by simp), ite_eq_left (hnew l), tensorPow_obj_apply, mul_ite, mul_ite, mul_zero, mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [tensorPow_obj_apply, ite_eq_right fun h => hx (hold l x' h1 h.1), mul_zero, mul_zero]
    · rfl

end AbcFoundations.Tiling.ActiveEntry
