import Category.Density
namespace UniversalDet.Stronger.Category
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Classical
variable {D F G p q i j k n c x y z A B : Z}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {P : Z → Z → Prop}
def Writes (D p x y : Z) :=
  ∀ i ∈ omegaZ, ∀ j ∈ width D (ev p i),
    (∀ k ∈ i, j ∉ width D (ev p k)) → Says D (ev p i) x y j

def wins (D : Z) (P : Z → Z → Prop) :=
  (sequences D omegaZ).sep fun p =>
    ∃ x ∈ Cantor D, ∃ y ∈ Cantor D, P x y ∧ Writes D p x y

theorem writes_rel {α : Type} [Fintype α] {a b r : (α → Z) → Z}
    (m : ModelsZF D) (hp : Tm D a) (hx : Tm D b) (hy : Tm D r) :
    Boundary.Rel D (fun v => Writes D (a v) (b v) (r v)) := by
  apply Boundary.Rel.ball m (Tm.const m.omega_mem)
  have c := Tm.app m (hp.lift some) (Tm.var none)
  apply Boundary.Rel.ball m ((hd_fn m).use c)
  apply Boundary.Rel.imp
  · apply Boundary.Rel.ball m (Tm.var (some none))
    exact ((Tm.var (some none)).mem ((hd_fn m).use
      (Tm.app m (((hp.lift some).lift some).lift some) (Tm.var none)))).neg
  exact says_rel m (c.lift some) ((hx.lift some).lift some) ((hy.lift some).lift some) (Tm.var none)

theorem payoff (m : ModelsZF D) (h : Boundary.Rel D (fun v : Fin 2 → Z => P (v 0) (v 1))) :
    IsPayoff D omegaZ (wins D P) := by
  refine ⟨Boundary.Rel.sep m (sequences_in m m.omega_mem) ?_,fun _ t =>
    isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp t).1).2⟩
  apply Boundary.Rel.bex m (Tm.const (cantor_mem m))
  apply Boundary.Rel.bex m (Tm.const (cantor_mem m))
  exact (h.lift ![some none,none]).conj
    (writes_rel m (Tm.var (some (some ()))) (Tm.var (some none)) (Tm.var none))

theorem play_mem (a : NatPlay) (ha : playZ a ∈ D) :
    playZ a ∈ sequences D omegaZ :=
  mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (play_isFunc a).1,ha⟩,play_isFunc a⟩

def Meets (D F x y : Z) :=
  ∀ i ∈ omegaZ, Available D F (history D i) x y

theorem played (m : ModelsZF D) (e : Meets D F x y) (a : NatPlay) (l : ℕ)
    (h : a l = counter D F x y (prefixAt a l)) :
    Good D F (posZ (prefixAt a l)) x y (a l).val := by
  obtain ⟨i,hi,b⟩ := history_all m a l
  have v := e _ hi
  rw [b] at v
  obtain ⟨c,hc,t⟩ := v
  rw [h]
  let s := omegaZ.sep (Good D F (posZ (prefixAt a l)) x y)
  have non : s.Nonempty := ⟨_,mem_sep.mpr ⟨hc,t⟩⟩
  exact (mem_sep.mp (least_mem sep_subset non)).2

theorem read_play (a : NatPlay) (i : ℕ) :
    ev (playZ a) (natZ i) = (a i).val :=
  ev_eq (isFunc_iff.mp (play_isFunc a)).2.1 ((seqZ_apply _ _ _).mpr rfl)

theorem writes (m : ModelsZF D) (s : Policy) (e : Meets D (strategyZ s) x y)
    (a : NatPlay)
    (first : ∀ j ∈ width D (a 0).val, Says D (a 0).val x y j)
    (step : ∀ l : ℕ, a (l+1) = counter D (strategyZ s) x y (prefixAt a (l+1)) ∨
      (a l = counter D (strategyZ s) x y (prefixAt a l) ∧ a (l+1) = s (prefixAt a (l+1)))) :
    Writes D (playZ a) x y := by
  intro i h
  obtain ⟨l,rfl⟩ := omegaZ_cases h
  rw [read_play]
  intro j hj old
  cases l with
  | zero => exact first _ hj
  | succ l =>
    rcases step l with u|⟨t,r⟩
    · exact (played m e a _ u).2.1 _ hj
    have g := (played m e a l t).2.2
    rw [reply_eq,← r] at g
    have k := old _ (natZ_lt.mpr (Nat.lt_succ_self l))
    rw [read_play] at k
    exact g _ hj k

theorem unique {a : NatPlay} {u v : Z} (hx : x ∈ Cantor D) (hy : y ∈ Cantor D)
    (hu : u ∈ Cantor D) (hv : v ∈ Cantor D)
    (full : ∀ j ∈ omegaZ, ∃ i ∈ omegaZ, j ∈ width D (ev (playZ a) i))
    (w : Writes D (playZ a) x y) (t : Writes D (playZ a) u v) :
    x = u ∧ y = v := by
  have eq (l : ℕ) : (natZ l ∈ x ↔ natZ l ∈ u) ∧ (natZ l ∈ y ↔ natZ l ∈ v) := by
    let R (i : Z) := natZ l ∈ width D (ev (playZ a) i)
    obtain ⟨i,b,e⟩ := ZFSet.mem_wf.has_min {i | i ∈ omegaZ ∧ R i} (full _ (natZ_in_omega l))
    have r : ∀ k ∈ i, ¬ R k :=
      fun k h g => e k ⟨(isOrdinal_toZFSet _).subset_of_mem b.1 h,g⟩ h
    have f := w _ b.1 _ b.2 r
    have g := t _ b.1 _ b.2 r
    exact ⟨f.1.symm.trans g.1,f.2.symm.trans g.2⟩
  exact ⟨real_ext hx hu (fun l => (eq l).1),real_ext hy hv (fun l => (eq l).2)⟩

theorem in_wins (m : ModelsZF D) (s : Policy) (hs : strategyZ s ∈ D)
    (win : ∀ a : NatPlay, playZ a ∈ D → Follows .first s a → playZ a ∈ wins D P)
    (hx : x ∈ Cantor D) (hy : y ∈ Cantor D)
    (u : prefixEq (width D (s []).val) (sample D (s []).val) x)
    (v : prefixEq (width D (s []).val) (other D (s []).val) y)
    (e : Meets D (strategyZ s) x y) : P x y := by
  let t := counter D (strategyZ s) x y
  let a := against s t
  have old := Match.internal m m.omega_mem hs (counter_mem m hs (mem_powers.mp hx).1 (mem_powers.mp hy).1)
  obtain ⟨_,b,hb,c,hc,h,f⟩ := mem_sep.mp (win a old (against_first s t))
  have start : a 0 = s [] := by rw [show a = against s t from rfl,against_first _ _ 0 rfl]; simp [prefixAt]
  have w : Writes D (playZ a) x y := by
    apply writes m s e
    · rw [start]
      exact fun i hi => ⟨u i hi,v i hi⟩
    intro l
    by_cases o : (l+1)%2 = 0
    · exact .inr ⟨against_second _ _ _ (ite_eq_right (by omega)),against_first _ _ _ (ite_eq_left o)⟩
    exact .inl (against_second _ _ _ (ite_eq_right o))
  have full : ∀ j ∈ omegaZ, ∃ i ∈ omegaZ, j ∈ width D (ev (playZ a) i) := by
    intro j hj
    obtain ⟨l,rfl⟩ := omegaZ_cases hj
    have r := (played m e a (l+l+1) (against_second _ _ _ (ite_eq_right (by omega)))).1
    rw [length_history] at r
    refine ⟨_,natZ_in_omega (l+l+1),?_⟩
    rw [read_play]
    exact ((isOrdinal_toZFSet _).mem (hd_mem m (a (l+l+1)).property)).mem_trans
      (natZ_lt.mpr (show l < l+l+1 by omega)) r
  obtain ⟨rfl,rfl⟩ := unique hx hy hb hc full w f
  exact h

theorem out_wins (m : ModelsZF D) (s : Policy) (hs : strategyZ s ∈ D)
    (win : ∀ a : NatPlay, playZ a ∈ D → Follows .second s a → playZ a ∉ wins D P)
    (hx : x ∈ Cantor D) (hy : y ∈ Cantor D)
    (e : Meets D (strategyZ s) x y) : ¬ P x y := by
  let t := counter D (strategyZ s) x y
  let a := against t s
  have old := Match.internal m m.omega_mem (counter_mem m hs (mem_powers.mp hx).1 (mem_powers.mp hy).1) hs
  intro k
  apply win a old (against_second t s)
  refine mem_sep.mpr ⟨play_mem a old,_,hx,_,hy,k,writes m s e a
    (played m e a 0 (against_first _ _ 0 rfl)).2.1 ?_⟩
  intro l
  by_cases o : (l+1)%2 = 0
  · exact .inl (against_first _ _ _ (ite_eq_left o))
  exact .inr ⟨against_first _ _ _ (ite_eq_left (by omega)),against_second _ _ _ (ite_eq_right o)⟩

end
end UniversalDet.Stronger.Category
