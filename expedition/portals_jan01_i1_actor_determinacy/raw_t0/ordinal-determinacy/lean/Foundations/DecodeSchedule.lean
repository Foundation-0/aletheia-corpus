import Foundations.Requests

/-! Recode the schedule by an arbitrary internal surjection.
A bijection of the naturals with the move set is unnecessary. -/
namespace UniversalDet.Foundations.Schedule
noncomputable section
open ZFSet Search.Code Companion
variable {M X Y E R : Z} {δ : Ord}

def pullRequest (M X Y F R : Z) := (prod (Positions M X) X).sep fun z =>
  ∃ s ∈ M, ∃ a ∈ X, z = pair s a ∧ ∃ n ∈ omegaZ, ∃ t ∈ M, ∃ b ∈ Y,
    PushRel X Y F n s t ∧ pair a b ∈ F ∧ pair t b ∈ R

theorem pullRequest_mem (m : ModelsZF M) (hx : X ∈ M) (hy : Y ∈ M)
    {f : Letter X → Letter Y} (hf : letterZ f ∈ M) (hr : R ∈ M) :
    pullRequest M X Y (letterZ f) R ∈ M := by
  have code : Expressible (fun D (v : Option (Fin 5) → Z) =>
    ∃ s ∈ D, ∃ a ∈ v (some 0), v none = pair s a ∧
    ∃ n ∈ v (some 1), ∃ t ∈ D, ∃ b ∈ v (some 2),
    PushRel (v (some 0)) (v (some 2)) (v (some 3)) n s t ∧
      pair a b ∈ v (some 3) ∧ pair t b ∈ v (some 4)) := by
    unfold PushRel
    firstOrder
  exact code.sep m (m.product (positions_in m hx) hx) ![X,omegaZ,Y,letterZ f,R] (by
    intro i; fin_cases i; exact hx; exact m.omega_mem; exact hy; exact hf; exact hr)

theorem pull_iff (m : ModelsZF M) (hx : X ∈ M) (hy : Y ∈ M)
    (f : Letter X → Letter Y) (l : List (Letter X)) (a : Letter X) :
    pair (posZ l) a.val ∈ pullRequest M X Y (letterZ f) R ↔
      pair (posZ (l.map f)) (f a).val ∈ R := by
  constructor
  · intro h
    obtain ⟨s,_,x,_,eq,n,hn,t,_,b,_,rel,e,k⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain ⟨j,rfl⟩ := omegaZ_cases hn
    obtain ⟨u,len,eq⟩ := posZ_onto rel.1
    obtain rfl := posZ_injective eq
    rw [← len] at rel
    rw [push_graph_unique f _ rel,(letterZ_at f a b).mp e]
    exact k
  · intro h
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨position m hx l,a.property⟩,_,
      posZ_internal m hx l,_,a.property,rfl,_,natZ_in_omega _,_,
      posZ_internal m hy (l.map f),_,(f a).property,push_graph f l,
      (letterZ_at f a _).mpr rfl,h⟩

theorem recode (m : ModelsZF M) (hx : X ∈ M) (hy : Y ∈ M)
    {f : Letter X → Letter Y} (hf : letterZ f ∈ M) (onto : Function.Surjective f)
    {x : Play (Letter X)} (h : Realizes M x) : Realizes M (f ∘ x) := by
  intro R hr r N
  have rp : Responds X (pullRequest M X Y (letterZ f) R) := by
    intro l
    obtain ⟨b,hb⟩ := r (l.map f)
    obtain ⟨a,rfl⟩ := onto b
    exact ⟨a,(pull_iff m hx hy f l a).mpr hb⟩
  obtain ⟨i,lt,k⟩ := h _ (pullRequest_mem m hx hy hf hr) rp N
  refine ⟨i,lt,?_⟩
  simpa only [prefixAt,List.map_ofFn,Function.comp_def] using
    (pull_iff m hx hy f _ _).mp k

theorem enumeration (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (hy : Y ∈ M)
    (ne : δ.toZFSet.Nonempty) {f : Letter δ.toZFSet → Letter Y}
    (hf : letterZ f ∈ M) (onto : Function.Surjective f) (col : Collapsed M δ E) :
    ∃ y : Play (Letter Y), Tracks E _ y ∧ Function.Surjective y ∧ Realizes M y := by
  obtain ⟨x,hx,r⟩ := schedule m hd ne col
  have h := recode m hd hy hf onto r
  have em := col.1.1
  have sub := col.2.1
  refine ⟨f ∘ x, compose_play em em.omega_mem (sub hd) (sub hy) _ (sub hf) x hx,?_,h⟩
  intro a
  obtain ⟨n,_,e⟩ := hits m hy h a 0
  exact ⟨n,e⟩

end
end UniversalDet.Foundations.Schedule
