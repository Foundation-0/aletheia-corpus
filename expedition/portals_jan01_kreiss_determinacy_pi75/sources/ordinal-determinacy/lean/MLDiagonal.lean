import MLSystem

/-! A descending omega-chain of strict prefix tests on countably
    complete measures would solve P(n) ↔ (∀ j > n, ¬P(j)). -/
namespace UniversalDet.MitchellChoice.Descent
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small Measure TA
variable {W I N T X F a b i U V : Z}

def skip (W I T X a b : Z) := I.sep fun i =>
  ¬ ∃ u ∈ W, u = pair a b ∧ ∃ F ∈ W, pair u F ∈ T ∧ ∃ B ∈ W, RowSlice X i b B ∧ pair i B ∈ F

theorem skip_table (m : ModelsZF W) (hi : I ∈ W) (x : X ∈ W) (t : T ∈ W) (ha : a ∈ W) :
    ∃ f ∈ W, IsFunc omegaZ (powers W I) f ∧
      ∀ b ∈ omegaZ, pair b (skip W I T X a b) ∈ f := by
  have e : Definable (α := Fin 3) (fun M v b i =>
      ¬ ∃ u ∈ M, u = pair (v 0) b ∧ ∃ F ∈ M, pair u F ∈ v 1 ∧ ∃ B ∈ M,
        RowSlice (v 2) i b B ∧ pair i B ∈ F) := by
    intro α g b i
    unfold RowSlice
    firstOrder
  obtain ⟨f,hf,l,k⟩ := section_graph m m.omega_mem hi (@e) (v := ![a,T,X])
    (by intro j; fin_cases j; exact ha; exact t; exact x)
  refine ⟨f,hf,l,?_⟩
  intro b hb
  have h := k b hb
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h
  exact h

theorem skip_eq (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal) (x : X ∈ W)
    (t : T ∈ W) (v : UniqueValues T) (h : b ∈ omegaZ) (l : pair (pair a b) F ∈ T) :
    skip W I T X a b = I \ trial I F (TA.fiber I X b) := by
  ext i
  rw [skip,mem_sep,mem_sdiff]
  apply and_congr_right
  intro d
  apply not_congr
  constructor
  · rintro ⟨_,_,rfl,G,_,k,B,_,e,z⟩
    obtain rfl := v k l
    exact mem_sep.mpr ⟨d,(slice d o).mp e ▸ z⟩
  intro k
  have j := m.trans _ t l
  exact ⟨_,fst_in m.trans j,rfl,F,snd_in m.trans j,l,_,
    m.intersection (TA.fiber_in m hi x (m.trans _ m.omega_mem h)) (m.trans _ hi d),
    (slice d o).mpr rfl,(mem_sep.mp k).2⟩

theorem equations (s : Solve W omegaZ T X I) (ha : a ∈ omegaZ) (d : i ∈ I) :
    i ∈ TA.fiber I X a ↔ ∀ b ∈ omegaZ, a ∈ b → i ∈ skip W I T X a b := by
  rw [TA.fiber,mem_sep,and_iff_right d,s i d a ha]
  constructor
  · intro t b h k
    exact mem_sep.mpr ⟨d,fun e => t ⟨b,h,k,e⟩⟩
  rintro f ⟨b,h,k,t⟩
  exact (mem_sep.mp (f b h k)).2 t

theorem evaluate (m : ModelsZF W) (hi : I ∈ W) (x : X ∈ W) (t : T ∈ W)
    (s : Solve W omegaZ T X I) (ha : a ∈ omegaZ) (u : IsMeasure W I U) :
    TA.fiber I X a ∈ U ↔ ∀ b ∈ omegaZ, a ∈ b → skip W I T X a b ∈ U := by
  obtain ⟨f,hf,fn,k⟩ := skip_table m hi x t (m.trans _ m.omega_mem ha)
  constructor
  · intro j b h d
    exact u.upward _ j _ (pair_mem_prod.mp (fn.1 (k _ h))).2
      (fun _ e => (equations s ha ((u.parts j).2 e)).mp e b h d)
  intro good
  obtain ⟨S,z,v⟩ := u.meet_partial m hf (isFunc_iff.mp fn).2.1
  apply u.upward _ z _ (mem_powers.mpr
    ⟨TA.fiber_in m hi x (m.trans _ m.omega_mem ha),sep_subset⟩)
  intro i e
  apply (equations s ha ((u.parts z).2 e)).mpr
  exact fun b h d => v _ (good b h d) ⟨_,h,k _ h⟩ e

def Tests (W I T : Z) (p : ℕ → Z) :=
  ∀ n j : ℕ, n < j → ∃ F, pair (pair (natZ n) (natZ j)) F ∈ T ∧
    Works I (powers W I) (p j) (p n) F

theorem no_solution {P : ℕ → Prop} (e : ∀ n, P n ↔ ∀ j, n < j → ¬ P j) : False := by
  have never (n) (t : P n) : False := by
    have v := (e n).mp t
    exact v (n+1) (Nat.lt_succ_self _) ((e _).mpr (fun j l => v j (Nat.lt_trans (Nat.lt_succ_self _) l)))
  exact never 0 ((e _).mpr fun j _ => never j)

theorem impossible (m : ModelsZF W) (o : I.IsOrdinal) (hi : I ∈ W)
    {p : ℕ → Z} (u : ∀ n, IsMeasure W I (p n))
    (ht : T ∈ W) (unique : UniqueValues T) (tables : Tests W I T p) : False := by
  let X := system W I omegaZ T
  have hx : X ∈ W := system_mem m hi m.omega_mem ht
  have e (n) := evaluate m hi hx ht (solution o hx) (natZ_in_omega n) (u n)
  apply no_solution (P := fun n => TA.fiber I X (natZ n) ∈ p n)
  intro n
  rw [e n]
  have link (j : ℕ) (l : n < j) :
      skip W I T X (natZ n) (natZ j) ∈ p n ↔ TA.fiber I X (natZ j) ∉ p j := by
    obtain ⟨F,a,w⟩ := tables n j l
    have b : TA.fiber I X (natZ j) ∈ powers W I := mem_powers.mpr
      ⟨TA.fiber_in m hi hx (m.trans _ m.omega_mem (natZ_in_omega j)),sep_subset⟩
    have k := trial_in m hi (snd_in m.trans (m.trans _ ht a)) b
    rw [skip_eq m hi o hx ht unique (natZ_in_omega j) a,
      (works_iff m hi (u n)).mp w _ b]
    exact ⟨fun g f => (u n).excludes f g,fun f => ((u n).decides _ k).resolve_left f⟩
  constructor
  · exact fun z j l => (link j l).mp (z _ (natZ_in_omega j) (natZ_lt.mpr l))
  intro f b h d
  obtain ⟨j,rfl⟩ := omegaZ_cases h
  exact (link j (natZ_lt.mp d)).mpr (f j (natZ_lt.mp d))

#print axioms impossible
end
end UniversalDet.MitchellChoice.Descent
