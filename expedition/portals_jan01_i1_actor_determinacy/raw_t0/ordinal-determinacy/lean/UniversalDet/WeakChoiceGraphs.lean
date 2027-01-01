import UniversalDet.WeakChoiceRun

/-!
# Internal strategy and complete state transcripts

The state graph is recovered by separation using finite certificates.
Both the strategy graph and the state transcript along each internal
play are then formed by separation from this same graph.
-/
namespace UniversalDet.Weak.Device
noncomputable section
open ZFSet Companion Iteration
variable {D K X : Z} {w : Program D X} {b : Seat}

def Test (K : Z) (v : Option (Fin 8) → Z) :=
  ∃ p ∈ v (some 7), ∃ r ∈ v (some 3), v none = pair p r ∧
    ∃ n ∈ v (some 0), ∃ f ∈ K, pair n r ∈ f ∧
      Run K (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3))
        (v (some 4)) (v (some 5)) (v (some 6)) n p f

set_option maxHeartbeats 1200000 in
theorem test_code : Expressible Test := by
  unfold Test Run Search.Code.Succ Answers
  firstOrder

variable (d : Device K w)

def states (b : Seat) := ZFSet.range fun l : List (Letter X) =>
  pair (posZ l) (d.current b l).val

theorem states_iff (l : List (Letter X)) (r : Z) :
    pair (posZ l) r ∈ d.states b ↔ (d.current b l).val = r := by
  simp [states,posZ_injective.eq_iff]

theorem states_mem (m : ModelsZF K) (hx : X ∈ K) (hb : w.state ∈ K) (b : Seat) :
    d.states b ∈ K := by
  let P := Positions K X
  have hp := positions_in m hx
  let v := ![omegaZ,natZ 0,X,w.state,d.table,rounds b K,w.start.val,P]
  have hv : InModel K v := by
    intro i; fin_cases i
    exact m.omega_mem
    exact natZ_mem m _
    exact hx
    exact hb
    exact d.internal
    exact rounds_mem m _
    exact m.trans _ hb w.start.property
    exact hp
  have eq : d.states b = (prod P w.state).sep (fun z => Test K (bindVar z v)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨l,rfl⟩ := mem_range.mp h
      have p := position m hx l
      have r := (d.current b l).property
      exact ⟨pair_mem_prod.mpr ⟨p,r⟩,_,p,_,r,rfl,_,natZ_in_omega l.length,_,
        d.cert_mem (b := b) m hb l,(Match.history_mem _ _ _).mpr
          ⟨l.length,Nat.lt_succ_self _,rfl⟩,d.run_exists m hx l⟩
    · rintro ⟨_,_,_,r,_,rfl,n,hn,f,_,a,t⟩
      obtain ⟨j,rfl⟩ := omegaZ_cases hn
      obtain ⟨l,rfl,rfl⟩ := posZ_onto (X := X) t.1
      obtain ⟨_,_,_,g⟩ := t.2.1
      exact (d.states_iff l r).mpr (isFunc_unique g (d.run_unique m l t _ le_rfl) a)
  rw [eq]
  exact test_code.sep m (m.product hp hb) v hv

def strategy (b : Seat) : Strategy (Letter X) :=
  fun l => (d.pick l (d.current b l)).2

theorem strategy_mem (m : ModelsZF K) (hx : X ∈ K) (hb : w.state ∈ K) (b : Seat) :
    strategyZ (d.strategy b) ∈ K := by
  let P := Positions K X
  let T := fun (M : Z) (v : Option (Fin 5) → Z) =>
    ∃ p ∈ v (some 0), ∃ x ∈ v (some 1), v none = pair p x ∧
      ∃ r ∈ v (some 2), pair p r ∈ v (some 3) ∧
        ∃ s ∈ v (some 2), Answers M (v (some 4)) p r s x
  have e : Expressible T := by unfold T Answers; firstOrder
  let v := ![P,X,w.state,d.states b,d.table]
  have hp := positions_in m hx
  have hv : InModel K v := by
    intro i; fin_cases i
    exact hp
    exact hx
    exact hb
    exact d.states_mem m hx hb _
    exact d.internal
  have eq : strategyZ (d.strategy b) = (prod P X).sep (fun z => T K (bindVar z v)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨l,rfl⟩ := mem_range.mp h
      have p := position m hx l
      have x := (d.strategy b l).property
      exact ⟨pair_mem_prod.mpr ⟨p,x⟩,_,p,_,x,rfl,_,(d.current b l).property,
        (d.states_iff (b := b) l _).mpr rfl,_,(d.pick l (d.current b l)).1.property,
        (d.exact_answer _ _ _ _).mpr ⟨rfl,rfl⟩⟩
    · rintro ⟨_,p,hp',x,_,rfl,r,_,hr,s,_,hs⟩
      obtain ⟨l,rfl⟩ := as_list (W := K) (X := X) hp'
      obtain rfl := (d.states_iff (b := b) l r).mp hr
      exact (strategyZ_at _ _ _).mpr ((d.exact_answer l (d.current b l) s x).mp hs).2
  rw [eq]
  exact e.sep m (m.product hp hx) v hv

def path (b : Seat) (x : Play (Letter X)) := fun i => d.current b (prefixAt x i)

theorem path_mem (m : ModelsZF K) (hx : X ∈ K) (hb : w.state ∈ K) (b : Seat)
    (x : Play (Letter X)) (h : playZ x ∈ K) : playZ (d.path b x) ∈ K := by
  let T := fun (M : Z) (v : Option (Fin 5) → Z) =>
    ∃ i ∈ v (some 0), ∃ r ∈ v (some 1), v none = pair i r ∧
      ∃ p ∈ M, IsFunc i (v (some 2)) p ∧
        (∀ z ∈ p, z ∈ v (some 3)) ∧ pair p r ∈ v (some 4)
  have e : Expressible T := by unfold T; firstOrder
  let v := ![omegaZ,w.state,X,playZ x,d.states b]
  have hv : InModel K v := by
    intro i; fin_cases i
    exact m.omega_mem
    exact hb
    exact hx
    exact h
    exact d.states_mem m hx hb _
  have eq : playZ (d.path b x) = (prod omegaZ w.state).sep (fun z => T K (bindVar z v)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro hz
      refine ⟨(play_isFunc _).1 hz,?_⟩
      obtain ⟨i,rfl⟩ := mem_range.mp hz
      exact ⟨_,natZ_in_omega i,_,(d.path b x i).property,rfl,_,posZ_internal m hx _,
        Match.history x i,fun _ a => prefix_sub x i a,(d.states_iff (b := b) _ _).mpr rfl⟩
    · rintro ⟨_,i,hi,r,_,rfl,p,_,f,s,t⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      obtain rfl := Match.agree (Match.history x n) f (isFunc_unique (play_isFunc x))
        (prefix_sub x n) (fun _ a => s _ a)
      exact (seqZ_apply _ _ _).mpr ((d.states_iff (b := b) _ r).mp t)
  rw [eq]
  exact e.sep m (m.product m.omega_mem hb) v hv

end
end UniversalDet.Weak.Device
