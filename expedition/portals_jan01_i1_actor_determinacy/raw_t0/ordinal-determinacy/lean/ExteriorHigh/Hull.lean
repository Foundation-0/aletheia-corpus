import Standard.Result
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

theorem inside (w : ModelsZF W) (m : ModelsZF M) (e : Map W M π) (h : X ∈ W) :
    X ∈ (Berkeley.N W).carrier ↔ π X ∈ (Berkeley.N M).carrier := by
  rw [← Berkeley.inside_iff w, ← Berkeley.inside_iff m]
  exact (Berkeley.inside_code (0 : Fin 1)).transfer e.elem e.left e.right ![X]
    (by intro i; fin_cases i; exact h)

theorem hull (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : IsPayoff (Berkeley.N M).carrier X A) (hy : Y ∈ M) :
    ∃ (W : Z) (π : Z → Z), Map W M π ∧ ModelsZFC W ∧ UnboundedSupercompacts W ∧
      ∃ x ∈ (Berkeley.N W).carrier, x.Nonempty ∧ π x = X ∧
      ∃ a, IsPayoff (Berkeley.N W).carrier x a ∧ π a = A ∧ Named W π Y := by
  have sub : ({X,A,Y} : Set Z) ⊆ (M : Set Z) := by
    rintro z (rfl|rfl|rfl)
    · exact Berkeley.sub _ hx
    · exact Berkeley.sub _ ha.1
    · exact hy
  obtain ⟨W,π,e,f,_⟩ := map_in m.1.trans m.1.omega_mem sub
    (by exact (((Set.countable_singleton Y).insert A).insert X)) (fun _ _ => False)
  obtain ⟨x,xw,rfl⟩ := f X (by simp)
  obtain ⟨a,aw,rfl⟩ := f A (by simp)
  have w := Down.model e.elem e.left m.1 e.omega
  have wz : ModelsZFC W := ⟨w,(e.elem.choice w m.1).mpr m.2⟩
  refine ⟨W,π,e,wz,(CardinalCode.unbounded w m.1 e.elem).mpr u,
    x,(inside w m.1 e xw).mpr hx,?_,rfl,a,⟨(inside w m.1 e aw).mpr ha.1,?_⟩,rfl,f Y (by simp)⟩
  · have p : Expressible (fun _ (v : Fin 1 → Z) => ∃ z ∈ v 0, z = z) := by firstOrder
    obtain ⟨b,hb⟩ := ne
    obtain ⟨b,k,_⟩ := (p.transfer e.elem e.left e.right ![x]
      (by intro i; fin_cases i; exact xw)).mpr ⟨b,hb,rfl⟩
    exact ⟨b,k⟩
  · have p : Expressible (fun _ (v : Fin 3 → Z) => ∀ z ∈ v 0, IsFunc (v 1) (v 2) z) := by firstOrder
    have h := p.transfer e.elem e.left e.right ![a,omegaZ,x] (by
      intro i; fin_cases i
      · exact aw
      · exact w.omega_mem
      · exact xw)
    change (∀ z ∈ a, IsFunc omegaZ x z) ↔ ∀ z ∈ π a, IsFunc (π omegaZ) (π x) z at h
    rw [e.fix] at h
    exact fun p hp => isFunc_iff_play.mp (h.mpr (fun _ k => isFunc_iff_play.mpr (ha.2 _ k)) p hp)

end
end UniversalDet.ExteriorHigh
