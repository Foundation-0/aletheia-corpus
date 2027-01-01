import UniversalDet.RowNormal

namespace UniversalDet.Row
noncomputable section
open ZFSet Iteration Forcing
variable {M P R L F N B U p g : Z} {α : Type} {γ δ : Ord}

def includes : Form (Fin 2) :=
  (show Expressible (fun _ (v : Fin 2 → Z) => ∀ z ∈ v 1, z ∈ v 0) by firstOrder).choose

def Extends (M P R p L F : Z) :=
  ∃ N ∈ M, ∃ B ∈ M, Depicts M L N ∧ Depicts M F B ∧ forces M P R p includes ![N,B]

theorem extends_code (p r a l f : α) :
    Expressible (fun W v => Extends W (v p) (v r) (v a) (v l) (v f)) := by
  unfold Extends
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply depicts_code
  apply Expressible.conj
  · apply depicts_code
  let k := fun i : α => some (some i)
  have h := forces_code includes (k p) (k r) (k a) ![some none,none]
  have e (v : Option (Option α) → Z) : v ∘ ![some none,none] = ![v (some none),v none] := by
    funext i; fin_cases i <;> rfl
  simp only [e] at h
  exact h

theorem includes_iff (m : ModelsZF M) (hn : N ∈ M) (hb : B ∈ M)
    (hl : L ∈ M) (hf : F ∈ M) (s : Depicts M L N) (t : Depicts M F B)
    (d : Typed P (slot γ δ) U L) (e : Typed P (slot γ δ) U F)
    (tr : (extension M g).IsTransitive) :
    Holds (extension M g) includes (val g ∘ ![N,B]) ↔ active F g ⊆ active L g := by
  have h : Expressible (fun _ (v : Fin 2 → Z) => ∀ z ∈ v 1, z ∈ v 0) := by firstOrder
  have hv : InModel (extension M g) (val g ∘ ![N,B]) := by
    intro i; fin_cases i
    · exact (eval_extension _ _ _).mpr ⟨_,hn,rfl⟩
    · exact (eval_extension _ _ _).mpr ⟨_,hb,rfl⟩
  refine (h.choose_spec _ tr _ _ hv).trans ?_
  change (∀ z ∈ val g B, z ∈ val g N) ↔ _
  constructor
  · intro k
    rintro ⟨x,y⟩ a
    exact (s.link (x := x) (y := y) m hl hn d).mp (k _ ((t.link (x := x) (y := y) m hf hb e).mpr a))
  · intro k z h
    obtain ⟨x,y,a,rfl⟩ := (t.read m hf hb e).mp h
    exact (s.link (x := x) (y := y) (g := g) m hl hn d).mpr (@k (x,y) a)

theorem extends_iff (c : Context M P R γ δ) (hp : p ∈ P)
    (hl : L ∈ M) (hf : F ∈ M)
    (d : Typed P (slot γ δ) U L) (e : Typed P (slot γ δ) U F) :
    Extends M P R p L F ↔ ∀ g, Generic M P R g → p ∈ g → active F g ⊆ active L g := by
  have b := c.base
  have eq (N : Z) (hn : N ∈ M) (B : Z) (hb : B ∈ M) (s : Depicts M L N) (t : Depicts M F B) :
      forces M P R p includes ![N,B] ↔
        ∀ g, Generic M P R g → p ∈ g → active F g ⊆ active L g := by
    have v : InModel M ![N,B] := by intro i; fin_cases i; exact hn; exact hb
    rw [b.semantics c.count hp includes _ v]
    exact forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ =>
      includes_iff b.model hn hb hl hf s t d e (b.transitive g)
  constructor
  · rintro ⟨_,hn,_,hb,s,t,w⟩
    exact (eq _ hn _ hb s t).mp w
  · intro h
    obtain ⟨N,hn,s⟩ := d.name b.model hl
    obtain ⟨B,hb,t⟩ := e.name b.model hf
    exact ⟨N,hn,B,hb,s,t,(eq N hn B hb s t).mpr h⟩

end
end UniversalDet.Row
