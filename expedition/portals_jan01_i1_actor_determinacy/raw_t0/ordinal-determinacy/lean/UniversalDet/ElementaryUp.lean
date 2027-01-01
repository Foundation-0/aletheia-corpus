import UniversalDet.LimitDown
/-! Transfer of whole finite-parameter schemes through an elementary map.
The parameters in the upper model need not lie in the range. -/
namespace UniversalDet
noncomputable section
open ZFSet Limit.Down
variable {M N : Z} {S : Z → Prop} {j : Z → Z}

theorem Elementary.universal (e : Elementary S M N j) (n : ℕ) (p : Form (Fin n)) :
    (∀ v, InModel M v → p.sat M S v) ↔ ∀ v, InModel N v → p.sat N S v := by
  induction n with
  | zero =>
    have h (W : Z) : (∀ v, InModel W v → p.sat W S v) ↔ p.sat W S Fin.elim0 := by
      refine ⟨fun a => a _ (fun i => Fin.elim0 i),fun a v _ => ?_⟩
      rwa [show v = Fin.elim0 from funext fun i => Fin.elim0 i]
    rw [h,h]
    have k := e.2 0 p Fin.elim0 (fun i => Fin.elim0 i)
    rwa [show j ∘ (Fin.elim0 : Fin 0 → Z) = Fin.elim0 from funext fun i => Fin.elim0 i] at k
  | succ n ih =>
    let f : Fin (n+1) → Option (Fin n) := Fin.cases none some
    let q := Form.all (Comparison.Hull.rename f p)
    have h (W : Z) : (∀ v, InModel W v → p.sat W S v) ↔ ∀ v, InModel W v → q.sat W S v := by
      constructor
      · intro a v hv
        unfold q
        rw [Form.sat_all]
        intro x hx
        rw [Comparison.Hull.sat_rename]
        apply a
        intro i
        cases i using Fin.cases with
        | zero => exact hx
        | succ k => exact hv k
      · intro a v hv
        have l := (Form.sat_all _ _ _ _).mp (a (v ∘ Fin.succ) (fun i => hv _)) (v 0) (hv 0)
        rw [Comparison.Hull.sat_rename] at l
        have eq : bindVar (v 0) (v ∘ Fin.succ) ∘ f = v := by
          funext i
          cases i using Fin.cases <;> rfl
        rwa [eq] at l
    exact (h M).trans ((ih q).trans (h N).symm)

theorem Elementary.scheme (e : Elementary S M N j) (m : M.IsTransitive)
    (d : N.IsTransitive) {n : ℕ} {P : Z → (Fin n → Z) → Prop}
    (h : Expressible P) :
    (∀ v, InModel M v → P M v) ↔ ∀ v, InModel N v → P N v := by
  obtain ⟨p,hp⟩ := h
  have map (W : Z) (t : W.IsTransitive) :
      (∀ v, InModel W v → p.sat W S v) ↔ ∀ v, InModel W v → P W v :=
    forall_congr' fun v => forall_congr' fun hv => hp W t S v hv
  exact (map M m).symm.trans ((e.universal _ p).trans (map N d))

theorem Elementary.sep_up (e : Elementary S M N j) (m : ModelsZF M)
    (d : N.IsTransitive) : Separates N := by
  intro k p v hv a ha
  have h : Sep p N v := (e.scheme m.trans d (code_sep p)).mp
    (fun w hw x hx => ⟨_,m.sep k p w hw _ hx,fun _ _ => mem_sep⟩) v hv
  obtain ⟨u,hu,g⟩ := h _ ha
  have eq : u = a.sep (fun y => Holds N p (bindVar y v)) := by
    ext y
    rw [mem_sep]
    exact ⟨fun hy => (g _ (d _ hu hy)).mp hy,fun hy => (g _ (d _ ha hy.1)).mpr hy⟩
  exact eq ▸ hu

theorem Elementary.repl_up (e : Elementary S M N j) (m : ModelsZF M)
    (d : N.IsTransitive) : Replaces N := by
  intro k p v hv a ha unique
  have h : Repl p N v := (e.scheme m.trans d (code_repl p)).mp (by
    intro w hw x hx t
    obtain ⟨b,hb,h⟩ := m.repl k p w hw _ hx (total_iff.mp t)
    exact ⟨b,hb,fun y hy => (h y).trans (and_iff_right hy)⟩) v hv
  obtain ⟨u,hu,g⟩ := h _ ha (total_iff.mpr unique)
  exact ⟨u,hu,fun y => ⟨fun hy => ⟨d _ hu hy,(g _ (d _ hu hy)).mp hy⟩,
    fun hy => (g _ hy.1).mpr hy.2⟩⟩
end
end UniversalDet
