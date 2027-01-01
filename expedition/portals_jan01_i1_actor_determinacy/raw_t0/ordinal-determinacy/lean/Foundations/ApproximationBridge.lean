import Foundations.PullApproximation

/-! Reduce approximation to membership of the one graph in the
target inner model. No weak-extender-model assumption is used. -/
namespace UniversalDet.Foundations.Transfer
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley
variable {M D V J L W X Y K B A F Q S C G : Z} {δ θ α : Ord} {i : Z → Z}

theorem bridge (d : ModelsZF D) (u : Image D) (v : ModelsZF u.target)
    (j : ModelsZF (N D).carrier) (l : ModelsZF (N u.target).carrier)
    (inc : (N D).carrier ⊆ (N u.target).carrier)
    (hd : δ.toZFSet ∈ (N D).carrier) (ha : A ∈ D) (hb : B ∈ (N D).carrier) (subA : A ⊆ B)
    (hc : C ∈ (N D).carrier) (hf : F ∈ (N D).carrier) (onto : Onto C B F)
    (small : C.rank < (u.map δ.toZFSet).rank) (graph : graphOn C u.map ∈ (N u.target).carrier)
    (test : Test (N D).carrier δ B A) : A ∈ (N u.target).carrier := by
  let r := innerImage d v u rfl j l
  have t := transfer_test d u j r l rfl (sub D) hd hb ha test
  exact pullback d u l ha (sub D hb) subA (sub D hc) (sub D hf) onto (inc hb) (inc hc) (inc hf)
    (r.elem.maps hb) (r.elem.maps hc) (r.elem.maps hf) graph small t

theorem capture_rank (m : ModelsZF M) (unb : UnboundedExtendibles M) (hd : δ.toZFSet ∈ M)
    (hb : B ∈ (N M).carrier) :
    ∃ θ > δ, ExtendibleIn M θ ∧ B ∈ rankIn M θ ∧
      ∀ D, D = rankIn M θ → Agreement.Correct D M → B ∈ (N D).carrier := by
  obtain ⟨η,he,α,ha,k⟩ := (mem_iff m).mp hb
  have mx {a b : Ord} (u : a.toZFSet ∈ M) (v : b.toZFSet ∈ M) : (max a b).toZFSet ∈ M := by
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  obtain ⟨θ,t,e⟩ := unb _ (mx hd (mx (m.rankOrdinal (sub M hb)) (mx he ha)))
  simp only [max_lt_iff] at t
  refine ⟨θ,t.1,e,rankIn_iff.mpr ⟨sub M hb,t.2.1⟩,?_⟩
  rintro D rfl c
  have w := Preserve.ranked he t.2.2.1
  apply (mem_iff c.small).mpr
  exact ⟨_,w,_,Preserve.ranked ha t.2.2.2,by rwa [c.stage w α]⟩

theorem alphabet_eq (m : ModelsZFC D) (cnt : (D : Set Z).Countable)
    (unb : UnboundedSupercompacts D) (h : TowerTheorem) (a : Alphabet (N D).carrier C) :
    ∃ η : Ord, η.toZFSet ∈ D ∧ C = sets D η.toZFSet := by
  obtain ⟨η,he,t⟩ := a
  obtain ⟨κ,_,sc⟩ := unb Ordinal.omega0 m.1.omega_mem
  have supply := h D m cnt unb
  obtain ⟨s,k⟩ := supply κ sc
  have eq := algebra_at m cnt unb supply.hereditary sc s k.1.reps k.2.1 k.comparison η
  exact ⟨η,sub D he,ZFSet.ext fun z => (t z).trans (eq z).symm⟩

end
end UniversalDet.Foundations.Transfer
