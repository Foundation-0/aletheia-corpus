import Foundations.Front

/-! Continuous substitution on a synchronized ground tree. Both the
visible move and the ordinal label of the initial node are ignored. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Descriptive Search.Code Search.Code.Small
variable {M X U : Z}

def delay {A : Type*} (T : tree A) : tree A :=
  ⟨{l | l = [] ∨ l.tail ∈ T}, by
    intro l a h
    change l = [] ∨ l.tail ∈ T
    cases l with
    | nil => exact .inl rfl
    | cons b l =>
      change b :: (l ++ [a]) = [] ∨ l ++ [a] ∈ T at h
      exact .inr (T.prop (h.resolve_left (by simp)))⟩

theorem delay_cons {A : Type*} {T : tree A} {a : A} {l : List A} :
    a :: l ∈ delay T ↔ l ∈ T := by
  change a :: l = [] ∨ l ∈ T ↔ _
  simp

def delayTest (M : Z) (v : Option (Fin 5) → Z) :=
  ∃ p ∈ M, ∃ r ∈ M, v none = pair p r ∧
    ∃ s ∈ M, ∃ t ∈ M, pair s t ∈ v (some 0) ∧
    ∃ a ∈ v (some 1), ∃ b ∈ v (some 2),
      Front M (v (some 3)) (v (some 1)) (v (some 4)) a s p ∧
      Front M (v (some 3)) (v (some 2)) (v (some 4)) b t r

set_option maxHeartbeats 1000000 in
theorem delay_code : Expressible delayTest := by
  unfold delayTest Front Prepend Succ
  firstOrder

theorem delay_mem (m : ModelsZF M) (hx : X ∈ M) (hu : U ∈ M)
    {T : tree (Letter X × Letter U)} (ht : treeZ T ∈ M) :
    treeZ (delay T) ∈ M := by
  let v := ![treeZ T,X,U,omegaZ,natZ 0]
  let e := nodeZ ([] : List (Letter X × Letter U))
  have he : e ∈ M := m.trans _ (nodeBound_mem m hx hu) (node_mem_bound m hx hu [])
  have eq : treeZ (delay T) = insert e ((nodeBound M X U).sep fun z =>
      delayTest M (bindVar z v)) := by
    ext z
    rw [mem_insert_iff,mem_sep]
    constructor
    · intro h
      obtain ⟨⟨l,hl⟩,rfl⟩ := mem_range.mp h
      cases l with
      | nil => exact .inl rfl
      | cons ab l =>
        have hp := posZ_internal m hx (ab.1 :: l.map Prod.fst)
        have hr := posZ_internal m hu (ab.2 :: l.map Prod.snd)
        exact .inr ⟨node_mem_bound m hx hu (ab :: l),_,hp,_,hr,rfl,_,
          posZ_internal m hx (l.map Prod.fst),_,posZ_internal m hu (l.map Prod.snd),
          (mem_treeZ T l).mpr (delay_cons.mp hl),_,ab.1.property,_,ab.2.property,
          (front_iff m hx ab.1 _ hp).mpr rfl,(front_iff m hu ab.2 _ hr).mpr rfl⟩
    · rintro (rfl|⟨_,p,hp,r,hr,rfl,s,_,t,_,h,a,ha,b,hb,f,g⟩)
      · exact (mem_treeZ (delay T) []).mpr (.inl rfl)
      change pair s t ∈ treeZ T at h
      obtain ⟨⟨l,hl⟩,eq⟩ := mem_range.mp h
      obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
      change a ∈ X at ha
      change b ∈ U at hb
      let ab : Letter X × Letter U := (⟨a,ha⟩,⟨b,hb⟩)
      rw [← (front_iff m hx ab.1 (l.map Prod.fst) hp).mp f,
          ← (front_iff m hu ab.2 (l.map Prod.snd) hr).mp g]
      exact (mem_treeZ (delay T) (ab :: l)).mpr (delay_cons.mpr hl)
  rw [eq]
  exact m.adjoin he (delay_code.sep m (nodeBound_mem m hx hu) v (by
    intro i; fin_cases i
    exact ht
    exact hx
    exact hu
    exact m.omega_mem
    exact natZ_mem m 0))

theorem prefix_succ {A : Type*} (u : Play A) (n : ℕ) :
    prefixAt u (n+1) = u 0 :: prefixAt (skip u) n := by
  rw [prefixAt,List.ofFn_succ]
  rfl

theorem branch_delay {A B : Type*} {T : tree (A × B)} {x : Play A} {w : Play B} :
    Branch (delay T) x w ↔ Branch T (skip x) (skip w) := by
  constructor
  · intro h n
    have r := h (n+1)
    rw [prefix_succ, delay_cons] at r
    exact r
  · intro h n
    cases n with
    | zero => exact .inl (by simp [prefixAt])
    | succ n =>
      rw [prefix_succ,delay_cons]
      exact h n

theorem project_delay (m : ModelsZF M) (hu : U ∈ M)
    {T : tree (Letter X × Letter U)} (a : Letter X) (x : Play (Letter X)) :
    Projects (delay T) (Tracks M _) (prepend a x) ↔ Projects T (Tracks M _) x := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨skip w,skip_mem m hu hw,branch_delay.mp h⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨prepend (w 0) w,prepend_mem m hu _ w hw,branch_delay.mpr h⟩

end
end UniversalDet.Foundations
