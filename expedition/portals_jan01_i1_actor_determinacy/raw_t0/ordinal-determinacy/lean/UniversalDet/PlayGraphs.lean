import UniversalDet.GraphInduction
import UniversalDet.IterationGround

/-! The play predicate and its first-order definition. -/
namespace UniversalDet
noncomputable section
open ZFSet
variable {X Y f I M N : Z} {S : Z → Prop} {j : Z → Z}

theorem isFunc_iff :
    IsFunc I X f ↔ f ⊆ prod I X ∧ UniqueValues f ∧
      ∀ i ∈ I, ∃ y ∈ X, pair i y ∈ f := by
  constructor
  · intro h
    refine ⟨h.1,?_,?_⟩
    · intro i y z a b
      exact (h.2 i (pair_mem_prod.mp (h.1 a)).1).unique a b
    · intro i hi
      obtain ⟨y,hy,_⟩ := h.2 i hi
      exact ⟨y,(pair_mem_prod.mp (h.1 hy)).2,hy⟩
  · rintro ⟨h,u,t⟩
    refine ⟨h,?_⟩
    intro i hi
    obtain ⟨y,_,hy⟩ := t i hi
    exact ⟨y,hy,fun _ hz => u hz hy⟩

theorem play_isFunc (x : Play (Letter X)) : IsFunc omegaZ X (playZ x) := by
  constructor
  · intro p hp
    obtain ⟨n,rfl⟩ := mem_range.mp hp
    exact pair_mem_prod.mpr ⟨natZ_in_omega n,(x n).property⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨(x n).val,(seqZ_apply _ _ _).mpr rfl,
      fun _ hy => ((seqZ_apply _ _ _).mp hy).symm⟩

theorem isFunc_iff_play : IsFunc omegaZ X f ↔ ∃ x : Play (Letter X), playZ x = f := by
  constructor
  · intro h
    have exist (n : ℕ) : ∃ a : Letter X, pair (natZ n) a.val ∈ f := by
      obtain ⟨a,ha,_⟩ := h.2 _ (natZ_in_omega n)
      exact ⟨⟨a,(pair_mem_prod.mp (h.1 ha)).2⟩,ha⟩
    let x : Play (Letter X) := fun n => (exist n).choose
    have hx (n : ℕ) : pair (natZ n) (x n).val ∈ f := (exist n).choose_spec
    refine ⟨x,?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨n,rfl⟩ := mem_range.mp hp
      exact hx n
    · intro hp
      obtain ⟨i,hi,y,_,rfl⟩ := mem_prod.mp (h.1 hp)
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      exact (seqZ_apply _ _ _).mpr ((h.2 _ (natZ_in_omega n)).unique (hx n) hp)
  · rintro ⟨x,rfl⟩
    exact play_isFunc x

namespace Form
variable {α : Type}

def mapping (i x f : α) : Form α :=
  .conj (all (imp (.mem none (some f)) (productMember (some i) (some x) none)))
    (.conj (uniqueValues f) (all (imp (.mem none (some i))
      (under (some x) (link (some none) none (some (some f)))))))

theorem sat_mapping (m : M.IsTransitive) (S : Z → Prop)
    (v : α → Z) (i x f : α) (hi : v i ∈ M) (hx : v x ∈ M) (hf : v f ∈ M) :
    (mapping i x f).sat M S v ↔ IsFunc (v i) (v x) (v f) := by
  rw [mapping, Form.sat, Form.sat, sat_unique m S v f hf, isFunc_iff,
    sat_all, sat_all]
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · constructor
    · intro h p hp
      have hm := m _ hf hp
      exact (sat_productMember m S (bindVar p v) (some i) (some x) none hi hx hm).mp
        ((sat_imp _ _ _ _ _).mp (h p hm) hp)
    · intro h p hm
      exact (sat_imp _ _ _ _ _).mpr fun hp =>
        (sat_productMember m S (bindVar p v) (some i) (some x) none hi hx hm).mpr (h hp)
  · have e (p : Z) :
        (under (some x) (link (some none) none (some (some f)))).sat M S (bindVar p v)
        ↔ ∃ y ∈ v x, pair p y ∈ v f := by
      rw [sat_under m S (bindVar p v) (some x) _ hx]
      apply exists_congr
      intro y
      exact and_congr Iff.rfl
        (sat_link m S (bindVar y (bindVar p v)) (some none) none (some (some f)) hf)
    constructor
    · exact fun h p hp => (e p).mp ((sat_imp _ _ _ _ _).mp (h p (m _ hi hp)) hp)
    · exact fun h p _ => (sat_imp _ _ _ _ _).mpr fun hp => (e p).mpr (h p hp)

def allMaps (i x a : α) : Form α :=
  all (imp (.mem none (some a)) (mapping (some i) (some x) none))

theorem sat_allMaps (m : M.IsTransitive) (S : Z → Prop)
    (v : α → Z) (i x a : α) (hi : v i ∈ M) (hx : v x ∈ M) (ha : v a ∈ M) :
    (allMaps i x a).sat M S v ↔ ∀ p ∈ v a, IsFunc (v i) (v x) p := by
  rw [allMaps, sat_all]
  constructor
  · intro h p hp
    have hm := m _ ha hp
    exact (sat_mapping m S (bindVar p v) (some i) (some x) none hi hx hm).mp
      ((sat_imp _ _ _ _ _).mp (h p hm) hp)
  · intro h p hm
    exact (sat_imp _ _ _ _ _).mpr fun hp =>
      (sat_mapping m S (bindVar p v) (some i) (some x) none hi hx hm).mpr (h p hp)
end Form

theorem Elementary.maps_payoff (e : Elementary S M N j) (m : M.IsTransitive)
    (n : N.IsTransitive) {A J : Z} (hw : omegaZ ∈ M) (fix : j omegaZ = omegaZ)
    (hx : X ∈ M) (ha : IsPayoff M X A) (hJ : j A ∈ J) :
    IsPayoff J (j X) (j A) := by
  let v : Fin 3 → Z := ![omegaZ,X,A]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hw
    · exact hx
    · exact ha.1
  have old := (Form.sat_allMaps m S v 0 1 2 hw hx ha.1).mpr
    (fun p h => isFunc_iff_play.mpr (ha.2 p h))
  have new : ∀ p ∈ j A, IsFunc (j omegaZ) (j X) p :=
    (Form.sat_allMaps n S (j ∘ v) 0 1 2 (e.maps hw) (e.maps hx) (e.maps ha.1)).mp
      ((e.2 3 (.allMaps 0 1 2) v hv).mp old)
  rw [fix] at new
  exact ⟨hJ, fun p hp => isFunc_iff_play.mp (new p hp)⟩
end
end UniversalDet
