import UniversalDet.SearchNice

/-! Every bounded name is always a play, and every actual play in the
set-forcing extension has such a name. -/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet Iteration
local notation "P₂" => ZFSet.pair
variable {M P R o Y g t z : Z}

/-- Only the ZF part of the usual preservation theorem for set forcing. -/
def ExtendsZF (M P R : Z) :=
  ∀ g, Forcing.Generic M P R g → ModelsZF (Forcing.extension M g)

namespace Order
variable (a : Order M P R o Y)

include a in
theorem inclusion (gen : Forcing.Generic M P R g) : M ⊆ Forcing.extension M g :=
  Forcing.ground_in a.m (Forcing.eval_extension _ _) (a.top.member gen) a.top_mem

def checkEnv (t z : Z) : Fin 5 → Z :=
  ![t,check o omegaZ,check o Y,check o a.defaultGraph,check o z]

theorem checkEnv_in (ht : t ∈ M) (hz : z ∈ prod omegaZ Y) :
    InModel M (a.checkEnv t z) := by
  intro i
  fin_cases i
  · exact ht
  · exact a.env_in 4
  · exact a.env_in 5
  · exact a.env_in 6
  · exact Forcing.check_mem a.m a.top_mem
      (a.m.trans _ (a.m.product a.m.omega_mem a.inside) hz)

theorem decide (gen : Forcing.Generic M P R g) (m : ModelsZF (Forcing.extension M g))
    (ht : t ∈ M) (hz : z ∈ prod omegaZ Y) :
    (∃ q ∈ g, Forcing.forces M P R q normalForm (a.checkEnv t z)) ↔
    ((IsFunc omegaZ Y (val g t) → z ∈ val g t) ∧
      (¬ IsFunc omegaZ Y (val g t) → z ∈ a.defaultGraph)) := by
  have hv := a.checkEnv_in ht hz
  have h : InModel (Forcing.extension M g) (val g ∘ a.checkEnv t z) :=
    fun i => (Forcing.eval_extension M g _).mpr ⟨_,hv i,rfl⟩
  rw [← a.base.truth gen _ _ hv,normal_iff m.trans h]
  change (IsFunc (val g (check o omegaZ)) (val g (check o Y)) (val g t) →
    val g (check o z) ∈ val g t) ∧ (¬IsFunc (val g (check o omegaZ)) (val g (check o Y))
      (val g t) → val g (check o z) ∈ val g (check o a.defaultGraph)) ↔ _
  simp only [val_check (a.top.member gen)]

theorem mem_normal (gen : Forcing.Generic M P R g) (m : ModelsZF (Forcing.extension M g))
    (ht : t ∈ M) :
    z ∈ val g (a.normalize t) ↔ z ∈ prod omegaZ Y ∧
      (IsFunc omegaZ Y (val g t) → z ∈ val g t) ∧
      (¬ IsFunc omegaZ Y (val g t) → z ∈ a.defaultGraph) := by
  rw [mem_val]
  constructor
  · rintro ⟨b,q,hq,k,rfl⟩
    obtain ⟨_,c,_,r,_,e,⟨u,_,hu⟩,force⟩ := mem_sep.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨hz,rfl⟩ := pair_graphOn.mp hu
    rw [val_check (a.top.member gen)]
    exact ⟨hz,(a.decide gen m ht hz).mp ⟨_,hq,force⟩⟩
  · rintro ⟨hz,k⟩
    obtain ⟨q,hq,force⟩ := (a.decide gen m ht hz).mpr k
    have hb := a.entry_in hz
    have hp := gen.cond _ hq
    exact ⟨_,q,hq,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hb,hp⟩,_,hb,q,hp,rfl,
      ⟨_,a.m.trans _ (a.m.product a.m.omega_mem a.inside) hz,pair_graphOn.mpr ⟨hz,rfl⟩⟩,
      force⟩,val_check (a.top.member gen) z⟩

theorem normalize_correct (gen : Forcing.Generic M P R g)
    (m : ModelsZF (Forcing.extension M g)) (ht : t ∈ M)
    (h : IsFunc omegaZ Y (val g t)) : val g (a.normalize t) = val g t := by
  ext z
  rw [a.mem_normal gen m ht]
  exact ⟨fun k => k.2.1 h,fun k => ⟨h.1 k,fun _ => k,fun n => (n h).elim⟩⟩

theorem names_are_plays (gen : Forcing.Generic M P R g)
    (m : ModelsZF (Forcing.extension M g)) (ht : t ∈ a.names) :
    ∃ x : Play (El Y), val g t = playZ x := by
  obtain ⟨u,hu,rfl⟩ := a.names_iff.mp ht
  by_cases h : IsFunc omegaZ Y (val g u)
  · obtain ⟨x,e⟩ := isFunc_iff_play.mp h
    exact ⟨x,(a.normalize_correct gen m hu h).trans e.symm⟩
  · refine ⟨fun _ => a.default,?_⟩
    ext z
    rw [a.mem_normal gen m hu,a.default_eq]
    exact ⟨fun k => k.2.2 h,fun k =>
      ⟨(play_isFunc _).1 k,fun y => (h y).elim,fun _ => k⟩⟩

theorem has_name (gen : Forcing.Generic M P R g) (m : ModelsZF (Forcing.extension M g))
    (x : Play (El Y)) (hx : old (Forcing.extension M g) x) :
    ∃ t ∈ a.names, val g t = playZ x := by
  obtain ⟨t,ht,h⟩ := (Forcing.eval_extension M g _).mp hx
  exact ⟨a.normalize t,a.names_iff.mpr ⟨t,ht,rfl⟩,
    (a.normalize_correct gen m ht (by rw [h]; exact play_isFunc x)).trans h⟩

end Order
end
end UniversalDet.Search.Code.Small
