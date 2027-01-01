import SmallRange.Rep
import VerificationMaster.Traces

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

theorem collect (m : ModelsZF M) (d : I ∈ M) {P : Z → Z → Prop}
    (h : Rel M fun v : Option Unit → Z => P (v (some ())) (v none)) :
    ∃ B ∈ M, ∀ i ∈ I, (∃ y ∈ M, P i y) → ∃ y ∈ B, P i y := by
  obtain ⟨γ,g,c,hc,φ,t⟩ := h
  let Q : Forcing.Binary γ :=
    fun W v x y => Holds W φ (Sum.elim (bindVar y (fun _ => x)) v)
  have f : Forcing.Definable Q := by
    intro β a i j
    let r : Option Unit ⊕ γ → β := Sum.elim (fun t => Option.elim t j (fun _ => i)) a
    refine Block.change (Forcing.pure_expr φ r) ?_
    intro N v
    have e : v ∘ r = Sum.elim (bindVar (v j) (fun _ => v i)) (v ∘ a) := by
      funext i
      rcases i with (_|_)|_ <;> rfl
    rw [e]
  have u {i y : Z} (hi : i ∈ I) (hy : y ∈ M) : Q M c i y ↔ P i y :=
    t (bindVar y (fun _ => i)) (by rintro (_|_); exact hy; exact m.trans _ d hi)
  obtain ⟨B,b,k⟩ := Forcing.collection m d f hc
  refine ⟨_,b,?_⟩
  rintro i hi ⟨y,hy,l⟩
  obtain ⟨z,e,r⟩ := k i hi ⟨y,hy,(u hi hy).mpr l⟩
  exact ⟨_,e,(u hi (m.trans _ b e)).mp r⟩

theorem holds_rel {β : Type} (p : Form ι) (f : ι → (β → Z) → Z)
    (h : ∀ i, Tm M (f i)) : Rel M fun v => Holds M p (fun i => f i v) := by
  induction p generalizing β with
  | eq i j => exact (h i).eq (h j)
  | mem i j => exact (h i).mem (h j)
  | pred i => exact ((h i).eq (h i)).neg.iff_of (by simp [Holds,Form.sat])
  | neg p ih => exact (ih f h).neg
  | conj p q l r => exact (l f h).conj (r f h)
  | @ex ι p ih =>
    let g : Option ι → (Option β → Z) → Z :=
      fun i v => Option.elim i (v none) (fun j => f j (v ∘ some))
    have u (i : Option ι) : Tm M (g i) := by
      rcases i with _|i
      · exact Tm.var none
      exact (h i).lift some
    have e (v : Option β → Z) :
        (fun i => g i v) = bindVar (v none) (fun i => f i (v ∘ some)) := by
      funext i; cases i <;> rfl
    apply Rel.ex (P := fun v x => Holds M p (bindVar x (fun i => f i v)))
    exact (ih g u).iff_of fun v _ => by rw [e]

def read (a : ι → Z) (i : Z) := fun k => ev (a k) i

theorem Frame.witness (w : Frame M I K U) [Fintype ι] (a : ι → Z)
    (u : ∀ i, Rep M I K (a i)) (p : Form (Option ι)) :
    ∃ F, Rep M I K F ∧ ∀ i ∈ I, Holds M p.ex (read a i) →
      Holds M p (bindVar (ev F i) (read a i)) := by
  let P := fun i y => Holds M p (bindVar y (read a i))
  have r : Rel M (fun v : Option Unit → Z => P (v (some ())) (v none)) := by
    let f : Option ι → (Option Unit → Z) → Z := fun i v =>
      (bindVar (v none) (read a (v (some ())))) i
    apply holds_rel p f
    rintro (_|i)
    · exact Tm.var none
    exact ((u i).read w).lift some
  have m := w.model
  obtain ⟨B,b,h⟩ := collect m w.dom r
  obtain ⟨s⟩ := selection_exists m w.zfc.2 b
  let C := fun i => B.sep (P i)
  have c : Fn M C := Tm.sep (P := fun v y => P (v ()) y) m (Tm.const b) r
  let g := fun i => ev s.graph (C i)
  have l : Fn M g := Tm.app m (Tm.const s.member) c
  obtain ⟨F,f,e⟩ := w.tuple a u
  refine ⟨_,w.factors f l ?_,?_⟩
  · intro i hi j hj q
    have t : read a i = read a j := e _ hi _ hj q
    unfold g C P
    rw [t]
  intro i hi y
  obtain ⟨x,t,r⟩ := h i hi y
  rw [ev_graph hi]
  have ne : (C i).Nonempty := ⟨x,mem_sep.mpr ⟨t,r⟩⟩
  exact (mem_sep.mp (SC.selection s (c.val (m.trans _ w.dom hi)) sep_subset ne)).2

end
end VerificationMaster.SmallRange
