import Coding.Selection

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

theorem no_cover (m : ModelsZF D) (t : Theta D K) (hf : F ∈ D)
    (q : Injects K X F) {g : Z → Z} (p : Fn D g) :
    ¬ ∀ i ∈ K, ∃ z ∈ Cantor D, g z = ev F i := by
  intro c
  have k := t.1
  obtain ⟨b,s⟩ := t.2.2.1
  have h := m.trans _ k s
  let f (z : Z) := if ∃ i ∈ K, g z = ev F i
    then ⋃₀ (K.sep fun i => g z = ev F i) else b
  have w : Fn D f := by unfold f; model
  have u (i : Z) (a : i ∈ K) (z : Z) (e : g z = ev F i) : f z = i := by
    unfold f
    rw [ite_eq_left ⟨_,a,e⟩]
    exact singleton_union a fun j l => ⟨fun r => q.2 _ l _ a (r.symm.trans e),by rintro rfl; exact e⟩
  apply t.2.2.2.1
  apply image_fn m (cantor_mem m) w
  · intro z _
    by_cases e : ∃ i ∈ K, g z = ev F i
    · obtain ⟨i,l,r⟩ := e
      rwa [u i l z r]
    rw [show f z = b from ite_eq_right e]
    exact s
  intro i a
  obtain ⟨z,b,e⟩ := c i a
  exact ⟨_,b,u _ a _ e⟩

theorem fixed (m : ModelsZF D) (a : A ∈ D) : Fn D (trace D A) := by
  have r := (trace_fn m).use (show Fn D (fun z => pair A z) by model)
  simp only [left_pair,right_pair] at r
  exact r

theorem cover (m : ModelsZF D) (ad : AD D) (t : Theta D K)
    (s : X ⊆ powers D (Cantor D)) (hf : F ∈ D) (e : Injects K X F)
    (ha : A ∈ X) : ∃ i ∈ K, ∃ z ∈ Cantor D, trace D (ev F i) z = A := by
  apply Classical.byContradiction
  intro h
  apply no_cover m t hf e (fixed m (mem_powers.mp (s ha)).1)
  intro i a
  exact (compare m ad (s ha) (s (e.1 _ a))).resolve_right (fun u => h ⟨_,a,u⟩)

def ref (D K F A : Z) :=
  firstIn (K.sep fun i => ∃ z ∈ Cantor D, trace D (ev F i) z = A)

theorem reference (m : ModelsZF D) (hk : K ∈ D) (hf : F ∈ D) : Fn D (ref D K F) := by
  have fn (r : Z → Z) (a : Fn D r) :
      Fn D (fun x => firstIn (K.sep fun i =>
        ∃ z ∈ Cantor D, r (pair (ev F i) z) = x)) := by
    have h := cantor_mem m
    unfold firstIn
    model
  have u := fn _ (trace_fn m)
  simp only [left_pair,right_pair] at u
  exact u

theorem covers (m : ModelsZF D) (ad : AD D) (t : Theta D K)
    (s : X ⊆ powers D (Cantor D)) (hf : F ∈ D) (e : Injects K X F)
    (ha : A ∈ X) :
    ref D K F A ∈ K ∧ ∃ z ∈ Cantor D, trace D (ev F (ref D K F A)) z = A := by
  obtain ⟨i,a,l⟩ := cover m ad t s hf e ha
  exact mem_sep.mp (minimum
    (A := K.sep fun i => ∃ z ∈ Cantor D, trace D (ev F i) z = A)
    t.2.1 sep_subset ⟨_,mem_sep.mpr ⟨a,l⟩⟩)

end
end VerificationMaster.Coding
