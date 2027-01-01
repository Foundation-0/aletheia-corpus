import Standard.Family

namespace UniversalDet.Standard
noncomputable section
open ZFSet
variable {α β : Type} {S : Z → Prop} {M N : Model} {U V : Z} {j : Z → Z}

theorem formula (p : Form α) (d r t : β) (g : α → β) :
    Expressible (fun _ v => (Model.mk (v d) (v r) (v t)).truth p (v ∘ g)) := by
  induction p generalizing β with
  | eq i j => exact Expressible.eq (g i) (g j)
  | mem i j => exact Expressible.link (g i) (g j) r
  | pred i => exact Expressible.member (g i) t
  | neg p h => exact (h d r t g).neg
  | conj p q h k => exact (h d r t g).conj (k d r t g)
  | @ex α p h =>
    apply Expressible.bounded (R := fun _ v x =>
      (Model.mk (v d) (v r) (v t)).truth p (bindVar x (v ∘ g))) d
    have e (v : Option β → Z) :
        bindVar (v none) ((v ∘ some) ∘ g) = v ∘ Option.map g := by
      funext i
      cases i <;> rfl
    simp only [e]
    exact h (some d) (some r) (some t) (Option.map g)

theorem transfer {β : Type} [Fintype β] {Q : Z → (β → Z) → Prop}
    (h : Expressible Q) (e : Elementary S U V j) (u : U.IsTransitive) (w : V.IsTransitive)
    (v : β → Z) (hv : InModel U v) : Q U v ↔ Q V (j ∘ v) := by
  obtain ⟨p,hp⟩ := h
  exact (hp U u S v hv).symm.trans ((Iteration.finite_transfer e p hv).trans
     (hp V w S (j ∘ v) (fun i => e.maps (hv i))))

theorem reflect_eq (e : Elementary S U V j) {x y : Z} (a : x ∈ U) (b : y ∈ U) :
    j x = j y → x = y := by
  let v : Fin 2 → Z := ![x,y]
  have hv : InModel U v := by
    intro i
    fin_cases i
    · exact a
    · exact b
  exact (e.2 2 (.eq 0 1) v hv).mpr

theorem restriction (e : Elementary S U V j) (u : U.IsTransitive) (w : V.IsTransitive)
    (h : M.code ∈ U) (k : j M.code = N.code) : Embeds M N j := by
  obtain ⟨d,r,t⟩ := Model.parts u h
  have rt := snd_in u h
  unfold Model.code at h k
  rw [e.ordered u w d rt h,e.ordered u w r t rt] at k
  obtain ⟨hd,hr,ht⟩ := (and_congr Iff.rfl pair_inj).mp (pair_inj.mp k)
  refine ⟨fun x a => hd ▸ (e.mem (u _ d a) d).mp a,fun _ a _ b =>
    reflect_eq e (u _ d a) (u _ d b),?_⟩
  intro n p v hv
  let g : Fin n → Option (Option (Option (Fin n))) := fun i => some (some (some i))
  let z := bindVar M.domain (bindVar M.rel (bindVar M.mark v))
  have hz : InModel U z := Limit.in_bind d (Limit.in_bind r
    (Limit.in_bind t (fun i => u _ d (hv i))))
  have a := transfer (formula p none (some none) (some (some none)) g) e u w z hz
  change M.truth p v ↔ (Model.mk (j M.domain) (j M.rel) (j M.mark)).truth p (j ∘ v) at a
  rwa [hd,hr,ht] at a

end
end UniversalDet.Standard
