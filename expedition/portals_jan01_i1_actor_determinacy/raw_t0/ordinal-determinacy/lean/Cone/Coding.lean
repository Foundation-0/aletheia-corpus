import Boundary.Cones

namespace UniversalDet.Stronger.Cone
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Boundary.ChoiceGame
open Classical Companion
variable {D A x y z H : Z}

abbrev Move := Letter omegaZ
abbrev Pos := List Move

def val (a : Move) := (omegaZ_cases a.property).choose

theorem val_spec (a : Move) : natZ (val a) = a.val :=
  (omegaZ_cases a.property).choose_spec

theorem val_inj : Function.Injective val := by
  intro a b e
  exact Subtype.ext ((val_spec a).symm.trans ((congrArg natZ e).trans (val_spec b)))

def code (l : Pos) : ℕ := l.foldl (fun r a => Nat.pair r (val a) + 1) 0

theorem code_next (l : Pos) (a : Move) :
    code (l ++ [a]) = Nat.pair (code l) (val a) + 1 := by
  simp [code]

theorem code_inj : Function.Injective code := by
  intro l r
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    cases r using List.reverseRecOn with
    | nil => exact fun _ => rfl
    | append_singleton r b => rw [code_next]; exact fun h => (Nat.zero_ne_add_one _ h).elim
  | append_singleton l a ih =>
    cases r using List.reverseRecOn with
    | nil => rw [code_next]; exact fun h => (Nat.succ_ne_zero _ h).elim
    | append_singleton r b =>
      rw [code_next,code_next,Nat.add_right_cancel_iff,Nat.pair_eq_pair]
      exact fun ⟨h,k⟩ => by rw [ih h,val_inj k]

def certificate (D p n H : Z) : Prop :=
  ev H (natZ 0) = natZ 0 ∧ ∀ i ∈ n,
    ev H (insert i i) = insert (num D (ev H i) (ev p i)) (num D (ev H i) (ev p i))

theorem cert_codes (m : ModelsZF D) (l : Pos) (t : certificate D (posZ l) (natZ l.length) H)
    (i : ℕ) (h : i ≤ l.length) : ev H (natZ i) = natZ (code (l.take i)) := by
  induction i with
  | zero => simpa [code] using t.1
  | succ i ih =>
    have p : ev (posZ l) (natZ i) = l[i].val :=
      ev_eq (isFunc_iff.mp (posZ_isFunc l)).2.1 (posZ_at l i h)
    rw [natZ_step,t.2 _ (natZ_lt.mpr h),ih (Nat.le_of_succ_le h),p,← val_spec (l[i]),
      num_eq m,← natZ_step,List.take_add_one,List.getElem?_eq_getElem h,Option.toList_some,code_next]

theorem certificate_exists (m : ModelsZF D) (l : Pos) :
    ∃ H ∈ D, certificate D (posZ l) (natZ l.length) H := by
  let f := fun i : Z => natZ (code (l.take (Function.invFun natZ i)))
  have eq (i : ℕ) : f (natZ i) = natZ (code (l.take i)) := by
    have a : Function.Injective natZ := fun _ _ h => natZ_inj.mp h
    unfold f
    rw [Function.leftInverse_invFun a i]
  let T := graphOn (natZ (l.length+1)) f
  have hist (i : ℕ) (h : i ≤ l.length) : ev T (natZ i) = natZ (code (l.take i)) :=
    (ev_graph (natZ_lt.mpr (Nat.lt_succ_of_le h))).trans (eq i)
  refine ⟨T,finite_graph m f (fun _ _ => natZ_mem m _) _,?_,?_⟩
  · simpa [code] using hist 0 (Nat.zero_le _)
  intro i hi
  obtain ⟨j,h,rfl⟩ := natZ_cases hi
  have p : ev (posZ l) (natZ j) = l[j].val :=
    ev_eq (isFunc_iff.mp (posZ_isFunc l)).2.1 (posZ_at l j h)
  rw [← natZ_step,hist _ h,hist j h.le,p,← val_spec (l[j]),num_eq m,
    ← natZ_step,List.take_add_one,List.getElem?_eq_getElem h,Option.toList_some,code_next]


/-- A zero of this bit stream on a pair marks the strategy's unique answer. -/
def negative (D S : Z) := omegaZ.sep fun r =>
  ¬ ∃ p ∈ Positions D omegaZ, ∃ n ∈ omegaZ, ∃ H ∈ D, ∃ y ∈ omegaZ,
    IsFunc n omegaZ p ∧ certificate D p n H ∧ pair p y ∈ S ∧ num D (ev H n) y = r

set_option maxHeartbeats 1200000 in
theorem negative_real (m : ModelsZF D) {S : Z} (h : S ∈ D) : negative D S ∈ Cantor D := by
  have e := m.empty
  have o := m.omega_mem
  have w := positions_in m o
  have z := natZ_mem m 0
  have tab := table_mem m
  refine mem_powers.mpr ⟨Rel.sep m o ?_,sep_subset⟩
  unfold certificate num
  uniform

theorem negative_zero (m : ModelsZF D) (s : Strat) (l : Pos) (i : ℕ) :
    bit (negative D (strategyZ s)) (Nat.pair (code l) i) = 0 ↔ i = val (s l) := by
  have h : natZ (Nat.pair (code l) i) ∈ negative D (strategyZ s) ↔ ¬ i = val (s l) := by
    rw [negative,mem_sep,and_iff_right (natZ_in_omega _)]
    apply not_congr
    constructor
    · rintro ⟨p,_,n,hn,T,_,y,hy,P,c,b,e⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hn
      obtain ⟨r,a,rfl⟩ := posZ_onto P
      subst n
      obtain ⟨j,rfl⟩ := omegaZ_cases hy
      rw [cert_codes m r c _ le_rfl,List.take_length,num_eq m,natZ_inj,Nat.pair_eq_pair] at e
      obtain ⟨a,rfl⟩ := e
      obtain rfl := code_inj a
      exact natZ_inj.mp (((strategyZ_at _ _ _).mp b).symm.trans (val_spec _).symm)
    · rintro rfl
      obtain ⟨T,hT,c⟩ := certificate_exists m l
      refine ⟨_,Companion.position m m.omega_mem l,_,natZ_in_omega _,T,hT,_,natZ_in_omega _,
        posZ_isFunc l,c,(strategyZ_at _ _ _).mpr (val_spec _).symm,?_⟩
      rw [cert_codes m l c _ le_rfl,List.take_length,num_eq m]
  unfold bit
  simp only [h]
  split <;> simp_all


end
end UniversalDet.Stronger.Cone
