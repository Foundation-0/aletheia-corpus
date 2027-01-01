import UniversalDet.SearchChoice

/-! A finite initial segment of the chosen enumerations is a function on
the successor of the stem length. Uniqueness is proved by induction in
the ambient universe. -/
namespace UniversalDet.Search.Code
noncomputable section
variable {M C Ω : Z} {c : Parameters} {w : Ground M c}

def Succ (n k : Z) := n ∈ k ∧ (∀ i ∈ n, i ∈ k) ∧ (∀ i ∈ k, i ∈ n ∨ i = n)

theorem succ_iff (n : ℕ) (z : Z) : Succ (natZ n) z ↔ natZ (n+1) = z := by
  have eq : ∀ i, i ∈ natZ (n+1) ↔ i ∈ natZ n ∨ i = natZ n := by
    intro i
    unfold natZ
    rw [Nat.cast_add,Nat.cast_one,Ordinal.toZFSet_add_one,ZFSet.insert_eq,
      ZFSet.mem_union,ZFSet.mem_singleton]
    exact or_comm
  constructor
  · rintro ⟨h,a,b⟩
    ext i
    rw [eq]
    exact ⟨fun hi => hi.elim (a _) (fun e => e.symm ▸ h),b i⟩
  · rintro rfl
    exact ⟨natZ_lt.mpr (Nat.lt_succ_self _),fun i hi => (eq i).mpr (.inl hi),
      fun i => (eq i).mp⟩

def Advance (M P X D C Ω R T B G ω s u h k i : Z) :=
  ∃ j ∈ k, ∃ q ∈ P, ∃ y ∈ P, ∃ x ∈ X, ∃ r ∈ D, ∃ t ∈ D, ∃ p ∈ D,
    Succ i j ∧ ZFSet.pair i q ∈ h ∧ ZFSet.pair j y ∈ h ∧ ZFSet.pair i x ∈ s ∧
    TripleAt Ω R T B u i r t p ∧ Step M P D C G ω q x r t p y

def Run (M P X D C Ω R T B G ω zero start s u n z : Z) :=
  ∃ k ∈ M, ∃ h ∈ M, Succ n k ∧ ZFSet.IsFunc k P h ∧ ZFSet.pair zero start ∈ h ∧
    ZFSet.pair n z ∈ h ∧ ∀ i ∈ n, Advance M P X D C Ω R T B G ω s u h k i

namespace Setup
variable (a : Setup w C Ω)

def runAt (l : Stems (c 1) Ω) (z : Z) :=
  Run M (c 11) (c 1) (c 0) C Ω (RCode a.f) (TCode a.f) (PCode a.f) a.select.graph
    omegaZ (natZ 0) (playZ a.init) (posZ (l.map Prod.fst)) (posZ (l.map Prod.snd))
    (natZ l.length) z

def value (l : Stems (c 1) Ω) (i : ℕ) : El (c 11) :=
  ⟨_,a.enum_inside (l.take i)⟩

theorem follows (l : Stems (c 1) Ω) {i : ℕ} (hi : i < l.length) (z : Z) :
    a.next (a.state (l.take i)) l[i] z ↔ (a.value l (i+1)).val = z := by
  change _ ↔ playZ (a.schedule (l.take (i+1))) = z
  rw [List.take_succ_eq_append_getElem hi]
  exact (a.at_step _ _).2 _

theorem run (l : Stems (c 1) Ω) : a.runAt l (playZ (a.schedule l)) := by
  let s := prefixAt (a.value l) (l.length+1)
  have len : s.length = l.length+1 := prefix_length _ _
  have entries (i : ℕ) (hi : i ≤ l.length) :
      ZFSet.pair (natZ i) (a.value l i).val ∈ posZ s := by
    have h := posZ_at s i (by rw [len]; exact Nat.lt_succ_of_le hi)
    simpa only [s,prefixAt,List.getElem_ofFn] using h
  have func := posZ_isFunc s
  rw [len] at func
  refine ⟨_,natZ_mem w.model (l.length+1),_,posZ_internal w.model (w.inside 11) s,
    (succ_iff _ _).mpr rfl,func,?_,?_,?_⟩
  · simpa [value,start] using entries 0 (Nat.zero_le _)
  · simpa [value] using entries l.length le_rfl
  · intro i hi
    obtain ⟨n,hn,rfl⟩ := natZ_cases hi
    let b := a.f l[n].2
    exact ⟨_,natZ_lt.mpr (Nat.succ_lt_succ hn),_,(a.value l n).property,
      _,(a.value l (n+1)).property,_,l[n].1.property,_,b.1.property,_,b.2.1.property,
      _,b.2.2.property,(succ_iff _ _).mpr rfl,entries n hn.le,entries _ hn,
      (leftAt_iff l hn _).mpr rfl,(tripleAt_iff a.f l hn _ _ _).mpr ⟨rfl,rfl,rfl⟩,
      (a.follows l hn _).mpr rfl⟩

theorem run_unique (l : Stems (c 1) Ω) {z : Z} (h : a.runAt l z) :
    playZ (a.schedule l) = z := by
  obtain ⟨k,_,b,_,hk,hb,h0,hz,steps⟩ := h
  obtain rfl := (succ_iff _ _).mp hk
  have entry (i : ℕ) (hi : i ≤ l.length) :
      ZFSet.pair (natZ i) (a.value l i).val ∈ b := by
    induction i with
    | zero => simpa [value,start] using h0
    | succ i ih =>
      have lt : i < l.length := hi
      obtain ⟨j,_,q,_,y,_,x,_,r,_,t,_,p,_,hj,hq,hy,hx,tr,st⟩ :=
        steps _ (natZ_lt.mpr lt)
      obtain rfl := (succ_iff _ _).mp hj
      obtain rfl := (hb.2 _ (natZ_lt.mpr (Nat.lt_succ_of_le lt.le))).unique (ih lt.le) hq
      obtain rfl := (leftAt_iff l lt _).mp hx
      obtain ⟨rfl,rfl,rfl⟩ := (tripleAt_iff a.f l lt _ _ _).mp tr
      rw [(a.follows l lt _).mp st]
      exact hy
  have out := (hb.2 _ (natZ_lt.mpr (Nat.lt_succ_self l.length))).unique
    (entry l.length le_rfl) hz
  simpa [value] using out

end Setup
end
end UniversalDet.Search.Code
