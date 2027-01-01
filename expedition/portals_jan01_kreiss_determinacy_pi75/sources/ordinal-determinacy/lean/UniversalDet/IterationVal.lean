import UniversalDet.Express

/-!
Evaluation of arbitrary raw names by a filter coded as a set.
Ill-formed entries contribute nothing.
-/
namespace UniversalDet.Iteration
open ZFSet
noncomputable section

variable {x y u p t G W M U F : Z}

theorem first_lower (h : pair u p ∈ t) : u.rank < t.rank :=
  (rank_lt_of_mem (show u ∈ ({u} : Z) by simp)).trans
    ((rank_lt_of_mem (show ({u} : Z) ∈ pair u p by simp [pair])).trans (rank_lt_of_mem h))

abbrev Children (G t : Z) := {u : (⋃₀ (⋃₀ t)) // ∃ p ∈ G, pair u.val p ∈ t}

theorem child_lower (a : Children G t) : a.val.val.rank < t.rank := by
  obtain ⟨_,_,h⟩ := a.property
  exact first_lower h

def val (G t : Z) : Z :=
  ZFSet.range (fun a : Children G t => val G a.val.val)
termination_by t.rank
decreasing_by exact child_lower a

theorem mem_val : x ∈ val G t ↔ ∃ u : Z, ∃ p ∈ G, pair u p ∈ t ∧ val G u = x := by
  rw [val,mem_range]
  constructor
  · rintro ⟨⟨u,p,hp,he⟩,eq⟩
    exact ⟨u.val,p,hp,he,eq⟩
  · rintro ⟨u,p,hp,he,eq⟩
    have h := mem_sUnion_of_mem (show u ∈ ({u} : Z) by simp)
      (mem_sUnion_of_mem (show ({u} : Z) ∈ pair u p by simp [pair]) he)
    exact ⟨⟨⟨u,h⟩,p,hp,he⟩,eq⟩

theorem mem_val_ground (hM : M.IsTransitive) (ht : t ∈ M) :
    x ∈ val G t ↔ ∃ u ∈ M, ∃ p ∈ G, pair u p ∈ t ∧ val G u = x := by
  rw [mem_val]
  exact ⟨fun ⟨u,p,hp,he,eq⟩ => ⟨u,fst_in hM (hM _ ht he),p,hp,he,eq⟩,
    fun ⟨u,_,h⟩ => ⟨u,h⟩⟩

/-- Partial evaluation graphs closed downwards under used subnames.
The domain may be any subset of the transitive name space M. -/
def PartialVal (M U G F : Z) : Prop :=
  ∀ t ∈ M, ∀ x ∈ U, pair t x ∈ F →
    (∀ u ∈ M, ∀ p ∈ G, pair u p ∈ t → ∃ y ∈ x, pair u y ∈ F) ∧
    (∀ y ∈ x, ∃ u ∈ M, ∃ p ∈ G, pair u p ∈ t ∧ pair u y ∈ F)

theorem PartialVal.correct (h : PartialVal M U G F) (hm : M.IsTransitive)
    (hu : U.IsTransitive) (ht : t ∈ M) (hx : x ∈ U) (he : pair t x ∈ F) :
    x = val G t := by
  induction t using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) generalizing x with
  | h t ih =>
    obtain ⟨one,two⟩ := h t ht x hx he
    ext y
    rw [mem_val_ground hm ht]
    constructor
    · intro hy
      obtain ⟨u,hU,p,hp,hup,huy⟩ := two y hy
      exact ⟨u,hU,p,hp,hup,(ih u (first_lower hup) hU (hu _ hx hy) huy).symm⟩
    · rintro ⟨u,hU,p,hp,hup,rfl⟩
      obtain ⟨z,hz,huz⟩ := one u hU p hp hup
      rwa [← ih u (first_lower hup) hU (hu _ hx hz) huz]

def possible (W M U G : Z) : Z :=
  (prod M U).sep fun z => ∃ f ∈ W, z ∈ f ∧ PartialVal M U G f

theorem possible_mem (m : ModelsZF W) (hm : M ∈ W) (hu : U ∈ W) (hg : G ∈ W) :
    possible W M U G ∈ W := by
  let v : Fin 3 → Z := ![M,U,G]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact hm
    · exact hu
    · exact hg
  have e : Expressible (fun V (r : Option (Fin 3) → Z) =>
      ∃ f ∈ V, r none ∈ f ∧ PartialVal (r (some 0)) (r (some 1)) (r (some 2)) f) := by
    unfold PartialVal
    firstOrder
  exact e.sep m (m.product hm hu) v hv

theorem possible_correct (hm : M.IsTransitive) (hu : U.IsTransitive)
    (he : pair t x ∈ possible W M U G) : x = val G t := by
  obtain ⟨h,f,_,hf,hv⟩ := mem_sep.mp he
  obtain ⟨ht,hx⟩ := pair_mem_prod.mp h
  exact hv.correct hm hu ht hx hf

theorem possible_closed (hu : U.IsTransitive) : PartialVal M U G (possible W M U G) := by
  intro t ht x hx he
  obtain ⟨_,f,hf,hfx,hv⟩ := mem_sep.mp he
  obtain ⟨one,two⟩ := hv t ht x hx hfx
  constructor
  · intro u hU p hp hup
    obtain ⟨y,hy,huy⟩ := one u hU p hp hup
    exact ⟨y,hy,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hU,hu _ hx hy⟩,f,hf,huy,hv⟩⟩
  · intro y hy
    obtain ⟨u,hU,p,hp,hup,huy⟩ := two y hy
    exact ⟨u,hU,p,hp,hup,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hU,hu _ hx hy⟩,f,hf,huy,hv⟩⟩

/-- When M and its valuation fit inside W, the evaluation graph on M
belongs to W by separation. No simultaneous recursion inside W is used. -/
theorem valuation_graph (m : ModelsZF W) (hm : M.IsTransitive) (hu : U.IsTransitive)
    (hMW : M ∈ W) (hUW : U ∈ W) (hg : G ∈ W) (maps : ∀ t ∈ M, val G t ∈ U) :
    graphOn M (val G) ∈ W := by
  let F := possible W M U G
  have hF := possible_mem m hMW hUW hg
  have total : ∀ t ∈ M, pair t (val G t) ∈ F := by
    intro t ht
    induction t using WellFounded.induction
        (show WellFounded (fun a b : Z => a.rank < b.rank) from
          InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
    | h t ih =>
      have hx := maps t ht
      let z := pair t (val G t)
      have hz : z ∈ W := m.ordered (m.trans _ hMW ht) (m.trans _ hUW hx)
      have hnew : insert z F ∈ W := by
        rw [insert_eq]
        exact m.un (by simpa only [pair_eq_singleton] using m.pair _ hz _ hz) hF
      refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ht,hx⟩,_,hnew,mem_insert _ _,?_⟩
      intro s hs y hy he
      rcases mem_insert_iff.mp he with e|e
      · obtain ⟨rfl,rfl⟩ := pair_inj.mp e
        constructor
        · intro u hU p hp hup
          exact ⟨_,mem_val.mpr ⟨u,p,hp,hup,rfl⟩,mem_insert_of_mem _
            (ih u (first_lower hup) hU)⟩
        · intro v hv
          obtain ⟨u,hU,p,hp,hup,rfl⟩ := (mem_val_ground hm hs).mp hv
          exact ⟨u,hU,p,hp,hup,mem_insert_of_mem _ (ih u (first_lower hup) hU)⟩
      · obtain ⟨one,two⟩ := possible_closed hu s hs y hy e
        constructor
        · intro u hU p hp hup
          obtain ⟨v,hv,huv⟩ := one u hU p hp hup
          exact ⟨v,hv,mem_insert_of_mem _ huv⟩
        · intro v hv
          obtain ⟨u,hU,p,hp,hup,huv⟩ := two v hv
          exact ⟨u,hU,p,hp,hup,mem_insert_of_mem _ huv⟩
  have eq : graphOn M (val G) = F := by
    ext z
    rw [mem_graphOn]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact total t ht
    · intro h
      obtain ⟨t,ht,x,_,rfl⟩ := mem_prod.mp (mem_sep.mp h).1
      exact ⟨t,ht,by rw [possible_correct hm hu h]⟩
  rwa [eq]

end
end UniversalDet.Iteration
