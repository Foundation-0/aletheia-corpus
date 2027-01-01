import UniversalDet.Express

/-! Transitive bounds inside transitive ZF models.
Use the least transitive set containing the argument as an element. -/
namespace UniversalDet
noncomputable section
open ZFSet
variable {α : Type} {M x y : Z}

theorem InModel.cons {v : α → Z} (hv : InModel M v) (hx : x ∈ M) :
    InModel M (bindVar x v) := by
  rintro (_|i)
  · exact hx
  · exact hv i

theorem Expressible.repl {n : ℕ} {P : Z → (Option (Option (Fin n)) → Z) → Prop}
    (h : Expressible P) (m : ModelsZF M)
    {a : Z} (ha : a ∈ M) (v : Fin n → Z) (hv : InModel M v)
    (tot : ∀ x ∈ a, ∃! y, y ∈ M ∧ P M (bindVar y (bindVar x v))) :
    ∃ b ∈ M, ∀ y, y ∈ b ↔ y ∈ M ∧ ∃ x ∈ a, P M (bindVar y (bindVar x v)) := by
  obtain ⟨p,hp⟩ := h
  have k (x) (hx : x ∈ a) (y) (hy : y ∈ M) :
      Holds M p (bindVar y (bindVar x v)) ↔ P M (bindVar y (bindVar x v)) :=
    hp M m.trans _ _ ((hv.cons (m.trans _ ha hx)).cons hy)
  have htot : ∀ x ∈ a, ∃! y, y ∈ M ∧ Holds M p (bindVar y (bindVar x v)) := by
    intro x hx
    obtain ⟨y,⟨hy,py⟩,uniq⟩ := tot x hx
    exact ⟨y,⟨hy,(k _ hx _ hy).mpr py⟩,fun z hz => uniq z ⟨hz.1,(k _ hx _ hz.1).mp hz.2⟩⟩
  obtain ⟨b,hb,h⟩ := m.repl n p v hv a ha htot
  refine ⟨b,hb,fun y => (h y).trans ?_⟩
  apply and_congr_right
  intro hy
  exact exists_congr fun x => and_congr_right fun hx => k x hx y hy

theorem ModelsZF.sing (m : ModelsZF M) (hx : x ∈ M) : ({x} : Z) ∈ M := by
  simpa only [pair_eq_singleton] using m.pair _ hx _ hx

theorem ModelsZF.adjoin (m : ModelsZF M) (hx : x ∈ M) (hy : y ∈ M) :
    insert x y ∈ M := by
  rw [insert_eq]
  exact m.un (m.sing hx) hy

def BaseTrans (a : Z) : Prop := ∀ x ∈ a, ∀ y ∈ x, y ∈ a

def LeastBound (M x a : Z) : Prop :=
  x ∈ a ∧ BaseTrans a ∧ ∀ b ∈ M, x ∈ b → BaseTrans b → ∀ y ∈ a, y ∈ b

theorem leastBound_code : Expressible
    (fun M (v : Option (Option (Fin 0)) → Z) => LeastBound M (v (some none)) (v none)) := by
  unfold LeastBound BaseTrans
  firstOrder

theorem ModelsZF.leastBound (m : ModelsZF M) (hx : x ∈ M) :
    ∃! a, a ∈ M ∧ LeastBound M x a := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    let v : Fin 0 → Z := Fin.elim0
    obtain ⟨b,hb,hb'⟩ := leastBound_code.repl m hx v (fun i => Fin.elim0 i)
      (fun y hy => ih y hy (m.trans _ hx hy))
    change ∀ a, a ∈ b ↔ a ∈ M ∧ ∃ y ∈ x, LeastBound M y a at hb'
    let a : Z := insert x (⋃₀ b)
    have ha : a ∈ M := m.adjoin hx (m.union _ hb)
    have h : LeastBound M x a := by
      refine ⟨mem_insert _ _,?_,?_⟩
      · intro y hy z hz
        apply mem_insert_of_mem
        rcases mem_insert_iff.mp hy with rfl | h
        · obtain ⟨u,⟨hu,hu'⟩,_⟩ := ih z hz (m.trans _ hx hz)
          exact mem_sUnion.mpr ⟨u,(hb' u).mpr ⟨hu,z,hz,hu'⟩,hu'.1⟩
        · obtain ⟨u,hu,hyu⟩ := mem_sUnion.mp h
          obtain ⟨_,_,_,bound⟩ := (hb' u).mp hu
          exact mem_sUnion.mpr ⟨u,hu,bound.2.1 _ hyu _ hz⟩
      · intro c hc hxc tc y hy
        rcases mem_insert_iff.mp hy with rfl | h
        · exact hxc
        obtain ⟨u,hu,hyu⟩ := mem_sUnion.mp h
        obtain ⟨_,z,hz,bound⟩ := (hb' u).mp hu
        exact bound.2.2 _ hc (tc _ hxc _ hz) tc _ hyu
    refine ⟨a,⟨ha,h⟩,?_⟩
    rintro c ⟨hc,t⟩
    exact ZFSet.ext fun y => ⟨t.2.2 _ ha h.1 h.2.1 y,h.2.2 _ hc t.1 t.2.1 y⟩

theorem ModelsZF.bound (m : ModelsZF M) (hx : x ∈ M) (hy : y ∈ M) :
    ∃ a ∈ M, a.IsTransitive ∧ x ∈ a ∧ y ∈ a := by
  obtain ⟨a,⟨ha,h,h',_⟩,_⟩ := m.leastBound (m.pair _ hx _ hy)
  exact ⟨a,ha,fun z hz t ht => h' z hz t ht,h' _ h x (mem_pair.mpr (.inl rfl)),
    h' _ h y (mem_pair.mpr (.inr rfl))⟩
end
end UniversalDet
