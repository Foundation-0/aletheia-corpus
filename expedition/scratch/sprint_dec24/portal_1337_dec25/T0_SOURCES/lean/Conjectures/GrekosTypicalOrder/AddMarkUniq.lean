import Conjectures.GrekosTypicalOrder.AddMarkAux

/-!
# Uniqueness after adding a mark `a`

`E` is the old finite segment (`≤ M`), `Vt` the old tail, `P` the protected block of the tail
below `L`, and `I` the thinned part above.  The facts `K1`–`K6` are the avoidance conditions
produced by the thinning.
-/

namespace GrekosTypicalOrder

open Finset

structure AddData (E : Finset ℕ) (Vt P I : Set ℕ) (M L a d m : ℕ) : Prop where
  hEM : ∀ e ∈ E, e ≤ M
  hVt : ∀ v ∈ Vt, M < v ∧ v ≡ d [MOD m]
  hP : ∀ u ∈ P, u ≤ L ∧ u ∈ Vt
  hI : ∀ v ∈ I, v ∈ Vt
  ha : 2 * L + 2 * M < a
  had : ¬ a ≡ d [MOD m]
  K1 : ∀ v ∈ I, ∀ e ∈ E, ∀ e' ∈ E, v + e' ≠ a + e
  K2 : ∀ v ∈ I, ∀ e ∈ E, v + e ≠ 2 * a
  K3 : ∀ u ∈ I, ∀ v ∈ I, ∀ x ∈ insert a E, u + v ≠ x + a
  K4 : ∀ u ∈ I, ∀ v ∈ I, ∀ y ∈ E, u + a ≠ v + y
  K5 : ∀ v ∈ I, ∀ u ∈ P, ∀ x ∈ insert a E, u + v ≠ x + a
  K6 : ∀ v ∈ I, ∀ u ∈ P, ∀ y ∈ E, v + y ≠ u + a

theorem AddData.wV {E : Finset ℕ} {Vt P I : Set ℕ} {M L a d m : ℕ}
    (D : AddData E Vt P I M L a d m) {w : ℕ} (hw : w ∈ P ∪ I) : w ∈ Vt := by
  rcases hw with hw | hw
  · exact (D.hP w hw).2
  · exact D.hI w hw

theorem addmark_old {E : Finset ℕ} {Vt P I : Set ℕ} {M L a d m x : ℕ}
    (D : AddData E Vt P I M L a d m) (hx : x ∈ E) (hxd : ¬ x ≡ d [MOD m])
    (hold : UniqueAt ((E : Set ℕ) ∪ Vt) x) :
    UniqueAt (((insert a E : Finset ℕ) : Set ℕ) ∪ (P ∪ I)) x := by
  have hxM := D.hEM x hx
  have ha := D.ha
  have hF : UniqueAt ((insert a E : Finset ℕ) : Set ℕ) x :=
    uniqueAt_insert_old D.hEM (by omega) hx (hold.mono Set.subset_union_left)
  refine uniqueAt_thin hF hxd (fun w hw => (D.hVt w (D.wV hw)).2) ?_ ?_ ?_ ?_
  · intro w hw f hf g hg heq
    have hwV := D.wV hw
    have hwM := (D.hVt w hwV).1
    simp only [Finset.mem_insert] at hf hg
    rcases hf with rfl | hf <;> rcases hg with rfl | hg
    · omega
    · rcases hw with hw | hw
      · have := (D.hP w hw).1; have := D.hEM g hg; omega
      · exact D.K1 w hw x hx g hg (by omega) |>.elim
    · have := D.hEM f hf; omega
    · have := hold f (Set.mem_union_left _ (Finset.mem_coe.2 hf)) w (Set.mem_union_right _ hwV) g
        (Set.mem_union_left _ (Finset.mem_coe.2 hg)) (by omega)
      have := D.hEM f hf; omega
  · intro w hw f hf g hg heq
    have hwV := D.wV hw
    have hwM := (D.hVt w hwV).1
    simp only [Finset.mem_insert] at hf hg
    rcases hf with rfl | hf <;> rcases hg with rfl | hg
    · rcases hw with hw | hw
      · have := (D.hP w hw).1; omega
      · exact D.K2 w hw x hx (by omega)
    · rcases hw with hw | hw
      · have := (D.hP w hw).1; have := D.hEM g hg; omega
      · exact D.K1 w hw g hg x hx (by omega)
    · rcases hw with hw | hw
      · have := (D.hP w hw).1; have := D.hEM f hf; omega
      · exact D.K1 w hw f hf x hx (by omega)
    · have := hold w (Set.mem_union_right _ hwV) f (Set.mem_union_left _ (Finset.mem_coe.2 hf)) g
        (Set.mem_union_left _ (Finset.mem_coe.2 hg)) (by omega)
      have := D.hEM g hg; have := D.hEM f hf; omega
  · intro w hw w' hw' f hf hfx heq
    have hwV := D.wV hw
    have hw'V := D.wV hw'
    have hwM := (D.hVt w hwV).1
    have hw'M := (D.hVt w' hw'V).1
    simp only [Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · rcases hw' with hw' | hw'
      · rcases hw with hw | hw
        · have := (D.hP w hw).1; have := (D.hP w' hw').1; omega
        · exact D.K6 w hw w' hw' x hx (by omega)
      · rcases hw with hw | hw
        · have := (D.hP w hw).1; omega
        · exact D.K4 w' hw' w hw x hx (by omega)
    · have := hold w (Set.mem_union_right _ hwV) w' (Set.mem_union_right _ hw'V) f
        (Set.mem_union_left _ (Finset.mem_coe.2 hf)) (by omega)
      omega
  · intro w hw w' hw' f hf heq
    have hwV := D.wV hw
    have hw'V := D.wV hw'
    have hwM := (D.hVt w hwV).1
    have hw'M := (D.hVt w' hw'V).1
    simp only [Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · rcases hw with hw | hw <;> rcases hw' with hw' | hw'
      · have := (D.hP w hw).1; have := (D.hP w' hw').1; omega
      · exact D.K5 w' hw' w hw x (Finset.mem_insert_of_mem hx) (by omega)
      · exact D.K5 w hw w' hw' x (Finset.mem_insert_of_mem hx) (by omega)
      · exact D.K3 w hw w' hw' x (Finset.mem_insert_of_mem hx) (by omega)
    · have := D.hEM f hf; omega

theorem addmark_new {E : Finset ℕ} {Vt P I : Set ℕ} {M L a d m : ℕ}
    (D : AddData E Vt P I M L a d m) :
    UniqueAt (((insert a E : Finset ℕ) : Set ℕ) ∪ (P ∪ I)) a := by
  have ha := D.ha
  have hF := uniqueAt_insert_new D.hEM (show 2 * M < a by omega)
  refine uniqueAt_thin hF D.had (fun w hw => (D.hVt w (D.wV hw)).2) ?_ ?_ ?_ ?_
  · intro w hw f hf g hg heq
    have hwV := D.wV hw
    have hwM := (D.hVt w hwV).1
    have hwa : w ≠ a := fun h => D.had (h ▸ (D.hVt w hwV).2)
    simp only [Finset.mem_insert] at hf hg
    rcases hf with rfl | hf <;> rcases hg with rfl | hg
    · omega
    · rcases hw with hw | hw
      · have := (D.hP w hw).1; have := D.hEM g hg; omega
      · exact D.K2 w hw g hg (by omega)
    · have := D.hEM f hf; omega
    · rcases hw with hw | hw
      · have := (D.hP w hw).1; have := D.hEM g hg; have := D.hEM f hf; omega
      · exact D.K1 w hw f hf g hg (by omega)
  · intro w hw f hf g hg heq
    have hwV := D.wV hw
    have hwM := (D.hVt w hwV).1
    have hwa : w ≠ a := fun h => D.had (h ▸ (D.hVt w hwV).2)
    simp only [Finset.mem_insert] at hf hg
    rcases hf with rfl | hf <;> rcases hg with rfl | hg
    · omega
    · have := D.hEM g hg; omega
    · have := D.hEM f hf; omega
    · have := D.hEM f hf; have := D.hEM g hg; omega
  · intro w hw w' hw' f hf hfx heq
    have hwV := D.wV hw
    have hw'V := D.wV hw'
    have hwM := (D.hVt w hwV).1
    have hw'M := (D.hVt w' hw'V).1
    simp only [Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · exact absurd rfl hfx
    · have := D.hEM f hf
      rcases hw' with hw' | hw'
      · have := (D.hP w' hw').1
        rcases hw with hw | hw
        · have := (D.hP w hw).1; omega
        · omega
      · rcases hw with hw | hw
        · exact D.K6 w' hw' w hw f hf (by omega)
        · exact D.K4 w hw w' hw' f hf (by omega)
  · intro w hw w' hw' f hf heq
    have hwV := D.wV hw
    have hw'V := D.wV hw'
    rcases hw with hw | hw <;> rcases hw' with hw' | hw'
    · have := (D.hP w hw).1; have := (D.hP w' hw').1; omega
    · exact D.K5 w' hw' w hw f hf (by omega)
    · exact D.K5 w hw w' hw' f hf (by omega)
    · exact D.K3 w hw w' hw' f hf (by omega)

end GrekosTypicalOrder
