import MLTests

/-! Simultaneous strict-past diagonalization with countably many
    rows. Only the ordinal coordinate is used for recursion. -/
namespace UniversalDet.MitchellChoice.Descent
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small Measure TA
variable {W I J N L T X Y B F U V a b i : Z}

def RowSlice (X i b B : Z) :=
  (∀ j ∈ B, j ∈ i ∧ pair j b ∈ X) ∧ ∀ j ∈ i, pair j b ∈ X → j ∈ B

def Later (W N T X i a : Z) :=
  ∃ b ∈ N, a ∈ b ∧ ∃ u ∈ W, u = pair a b ∧ ∃ F ∈ W, pair u F ∈ T ∧
    ∃ B ∈ W, RowSlice X i b B ∧ pair i B ∈ F

def Solve (W N T X I : Z) :=
  ∀ i ∈ I, ∀ a ∈ N, pair i a ∈ X ↔ ¬ Later W N T X i a

theorem past (e : ∀ j ∈ i, ∀ b ∈ N, pair j b ∈ X ↔ pair j b ∈ Y) :
    Later W N T X i a → Later W N T Y i a := by
  rintro ⟨b,h,t,u,d,r,F,f,r',B,m,⟨v,z⟩,q⟩
  refine ⟨b,h,t,u,d,r,F,f,r',B,m,⟨?_,?_⟩,q⟩
  · intro j k
    obtain ⟨w,s⟩ := v _ k
    exact ⟨w,(e j w b h).mp s⟩
  exact fun j w s => z j w ((e j w b h).mpr s)

theorem past_iff (e : ∀ j ∈ i, ∀ b ∈ N, pair j b ∈ X ↔ pair j b ∈ Y) :
    Later W N T X i a ↔ Later W N T Y i a :=
  ⟨past e,past fun j w b h => (e j w b h).symm⟩

theorem common (o : I.IsOrdinal) (l : Solve W N T X I) (r : Solve W N T Y I) :
    ∀ i ∈ I, ∀ a ∈ N, pair i a ∈ X ↔ pair i a ∈ Y := by
  intro i
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro hi a ha
    rw [l i hi a ha,r i hi a ha]
    exact not_congr (past_iff fun j k => ih j k (o.mem_trans k hi))

def system (W I N T : Z) :=
  filterPairs (prod I N) fun i a => ∃ X ∈ W, Solve W N T X i ∧ ¬ Later W N T X i a

theorem system_mem (m : ModelsZF W) (hi : I ∈ W) (hn : N ∈ W) (ht : T ∈ W) :
    system W I N T ∈ W := by
  have code : Definable (α := Fin 2) (fun V t i a =>
      ∃ X ∈ V, Solve V (t 0) (t 1) X i ∧ ¬ Later V (t 0) (t 1) X i a) := by
    intro α f i a
    unfold Solve Later RowSlice
    firstOrder
  exact internal_pairs m (m.product hi hn) (@code) (v := ![N,T])
    (by intro j; fin_cases j; exact hn; exact ht)

theorem solution (o : I.IsOrdinal) (h : system W I N T ∈ W) :
    Solve W N T (system W I N T) I := by
  let Z₀ := system W I N T
  intro i
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro hi a ha
    have e : Solve W N T Z₀ i := fun j k => ih j k (o.mem_trans k hi)
    constructor
    · intro t
      obtain ⟨_,X,_,l,b⟩ := pair_filterPairs.mp t
      exact fun v => b (past (common (o.mem hi) e l) v)
    exact fun v => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,ha⟩,_,h,e,v⟩

theorem slice (hi : i ∈ I) (o : I.IsOrdinal) :
    RowSlice X i b B ↔ B = TA.fiber I X b ∩ i := by
  constructor
  · rintro ⟨s,k⟩
    ext j
    rw [mem_inter,TA.fiber,mem_sep]
    exact ⟨fun w => ⟨⟨o.mem_trans (s j w).1 hi,(s j w).2⟩,(s j w).1⟩,
      fun w => k _ w.2 w.1.2⟩
  rintro rfl
  refine ⟨fun _ k => ⟨(mem_inter.mp k).2,(mem_sep.mp (mem_inter.mp k).1).2⟩,?_⟩
  exact fun _ k z => mem_inter.mpr ⟨mem_sep.mpr ⟨o.mem_trans k hi,z⟩,k⟩

theorem later_iff (m : ModelsZF W) (o : I.IsOrdinal) (hi : I ∈ W) (hn : N ∈ W)
    (hx : X ∈ W) (ht : T ∈ W) (d : i ∈ I) :
    Later W N T X i a ↔ ∃ b ∈ N, a ∈ b ∧ ∃ F, pair (pair a b) F ∈ T ∧
      i ∈ trial I F (TA.fiber I X b) := by
  constructor
  · rintro ⟨b,k,l,_,_,rfl,F,_,u,B,_,s,v⟩
    exact ⟨b,k,l,F,u,mem_sep.mpr ⟨d,(slice d o).mp s ▸ v⟩⟩
  rintro ⟨b,k,l,F,u,v⟩
  have t := m.trans _ ht u
  exact ⟨b,k,l,_,fst_in m.trans t,rfl,F,snd_in m.trans t,u,_,
    m.intersection (TA.fiber_in m hi hx (m.trans _ hn k)) (m.trans _ hi d),
    (slice d o).mpr rfl,(mem_sep.mp v).2⟩

#print axioms solution
#print axioms later_iff
end
end UniversalDet.MitchellChoice.Descent
