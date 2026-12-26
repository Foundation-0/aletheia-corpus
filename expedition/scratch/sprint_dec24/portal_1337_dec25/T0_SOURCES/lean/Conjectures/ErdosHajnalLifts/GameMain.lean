import Conjectures.ErdosHajnalLifts.GamePrefix

/-!
# The strategy: a red induced `H` or a blue clique
-/

namespace EHLifts

open Pos Classical

variable {W : Type}

/-- The images of the prefix neighbors of `h`. -/
noncomputable def Xset (H : SimpleGraph W) (s : Finset W) (φ : W → ℕ) (h : W) : Finset ℕ :=
  (s.filter (fun b => H.Adj h b)).image φ

/-- The images of the prefix non-neighbors of `h`. -/
noncomputable def Yset (H : SimpleGraph W) (s : Finset W) (φ : W → ℕ) (h : W) : Finset ℕ :=
  (s.filter (fun b => ¬ H.Adj h b)).image φ

theorem blue_move_X (q : Pos) (St : Finset ℕ) (x : ℕ) (a : ℕ → Bool) (c : ℕ) (hx : x ∉ q.V)
    {u y : ℕ} (hu : u ∈ q.V) (hy : y ∈ q.V) (hyS : y ∉ St) :
    (q.move St x a c).blue u y ↔ q.blue u y := by
  show (q.blue u y ∧ ¬ (u ∈ St ∧ y ∈ St)) ∨ (u = x ∧ _) ∨ (y = x ∧ _) ↔ _
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h.1
    · exact absurd (h ▸ hu) hx
    · exact absurd (h ▸ hy) hx
  · intro h
    exact Or.inl ⟨h, fun h' => hyS h'.2⟩

theorem mem_rc {q : Pos} {F X : Finset ℕ} {c u : ℕ}
    (h : u ∈ ((subpos q F X).restrictColor c).V) : u ∈ q.V ∧ u ∈ F ∧ chi X q u = c := by
  simp only [subpos, restrictColor, restrict, recolor, colorSet, Finset.mem_inter,
    Finset.mem_filter] at h
  have hu : u ∈ q.V ∧ u ∈ F := h.1
  exact ⟨hu.1, hu.2, by simpa [hu] using h.2.2⟩

theorem Xset_mem {H : SimpleGraph W} {s : Finset W} {φ : W → ℕ} {h : W} {y : ℕ} :
    y ∈ Xset H s φ h ↔ ∃ b ∈ s, H.Adj h b ∧ φ b = y := by
  simp [Xset, and_assoc]

theorem Yset_mem {H : SimpleGraph W} {s : Finset W} {φ : W → ℕ} {h : W} {y : ℕ} :
    y ∈ Yset H s φ h ↔ ∃ b ∈ s, ¬ H.Adj h b ∧ φ b = y := by
  simp [Yset, and_assoc]

theorem stage_key (H : SimpleGraph W) (k : ℕ) (hk : 1 ≤ k) (c0 : ℕ)
    (s : Finset W) (φ : W → ℕ) (h : W) (hh : h ∉ s)
    (hnext : ∀ (φ' : W → ℕ) (q : Pos), PrefixOK H (insert h s) φ' q →
      Wins {c0} (goalHk H (k + 1)) q) :
    ∀ (q : Pos) (F : Finset ℕ), PrefixOK H s φ q → F ⊆ q.V →
      (∀ w ∈ F, w ∉ s.image φ) → (∀ w ∈ F, ∃ y ∈ Xset H s φ h, q.blue w y) →
      Wins (Xset H s φ h) (monoGoal (goalHk H k)) (subpos q F (Xset H s φ h)) →
      Wins {c0} (goalHk H (k + 1)) q := by
  intro q F hq hF hFd hFb hW
  generalize hP : subpos q F (Xset H s φ h) = P at hW
  induction hW generalizing q F with
  | @done P hmono =>
    subst hP
    obtain ⟨c, hc⟩ := hmono
    have hsub := isSub_restrictColor_subpos q F (Xset H s φ h) c
    rcases hc with hc | ⟨C, hCV, hcard, hcl⟩
    · exact Wins.done (Or.inl (RedInd_sub hsub hc))
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      have hwm := mem_rc (hCV hw)
      have hcX : c ∈ Xset H s φ h := by
        rw [← hwm.2.2]
        exact (chi_spec (hFb w hwm.2.1)).1
      have hcV : c ∈ q.V := by
        obtain ⟨b, hb, _, rfl⟩ := Xset_mem.mp hcX
        exact hq.1 b hb
      have hcF : c ∉ F := by
        intro hcF
        obtain ⟨b, hb, _, hbc⟩ := Xset_mem.mp hcX
        exact hFd c hcF (Finset.mem_image.mpr ⟨b, hb, hbc⟩)
      have hcC : c ∉ C := fun hcC => hcF (mem_rc (hCV hcC)).2.1
      refine Wins.done (Or.inr ⟨insert c C, ?_, ?_, ?_⟩)
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hcV
        · exact (mem_rc (hCV hu)).1
      · rw [Finset.card_insert_of_notMem hcC, hcard]
      · have hbl : ∀ u ∈ C, q.blue u c := by
          intro u hu
          have hum := mem_rc (hCV hu)
          have := (chi_spec (hFb u hum.2.1)).2
          rwa [hum.2.2] at this
        intro u hu v hv huv
        have hCb : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → q.blue u v := by
          intro u hu v hv huv
          have hu' := hCV hu
          have hv' := hCV hv
          exact (hsub.2 u hu' v hv' |>.2).mp (hcl u hu v hv huv)
        rcases Finset.mem_insert.mp hu with e1 | hu1 <;> rcases Finset.mem_insert.mp hv with e2 | hv1
        · exact absurd (e1.trans e2.symm) huv
        · rw [e1]; exact q.blue_symm _ _ (hbl v hv1)
        · rw [e2]; exact hbl u hu1
        · exact hCb u hu1 v hv1 huv
  | @step P S' hS' hchild ih =>
    subst hP
    set X := Xset H s φ h with hXdef
    set Y := Yset H s φ h with hYdef
    have hSF : S' ⊆ q.V ∩ F := hS'
    have hYq : ∀ y ∈ Y, y ∈ q.V := by
      intro y hy
      obtain ⟨b, hb, _, rfl⟩ := Yset_mem.mp hy
      exact hq.1 b hb
    have hXq : ∀ y ∈ X, y ∈ q.V := by
      intro y hy
      obtain ⟨b, hb, _, rfl⟩ := Xset_mem.mp hy
      exact hq.1 b hb
    have hYF : ∀ y ∈ Y, y ∉ F := by
      intro y hy hyF
      obtain ⟨b, hb, _, hby⟩ := Yset_mem.mp hy
      exact hFd y hyF (Finset.mem_image.mpr ⟨b, hb, hby⟩)
    have hXF : ∀ y ∈ X, y ∉ F := by
      intro y hy hyF
      obtain ⟨b, hb, _, hby⟩ := Xset_mem.mp hy
      exact hFd y hyF (Finset.mem_image.mpr ⟨b, hb, hby⟩)
    have hXY : ∀ y ∈ X, y ∉ Y := by
      intro y hy hyY
      obtain ⟨b, hb, hba, hby⟩ := Xset_mem.mp hy
      obtain ⟨b', hb', hba', hby'⟩ := Yset_mem.mp hyY
      have : b = b' := hq.2.1 hb hb' (hby.trans hby'.symm)
      exact hba' (this ▸ hba)
    have hXS : ∀ y ∈ X, y ∉ Y ∪ S' := by
      intro y hy hyS
      rcases Finset.mem_union.mp hyS with h1 | h1
      · exact hXY y hy h1
      · exact hXF y hy (Finset.mem_inter.mp (hSF h1)).2
    have hStF : (Y ∪ S') ∩ F = S' := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h2 (hYF u h1)
        · exact h1
      · intro h1
        exact ⟨Or.inr h1, (Finset.mem_inter.mp (hSF h1)).2⟩
    refine Wins.step (Y ∪ S') ?_ ?_
    · intro u hu
      rcases Finset.mem_union.mp hu with h1 | h1
      · exact hYq u h1
      · exact (Finset.mem_inter.mp (hSF h1)).1
    · intro x hxq a c hc
      have hc0 : c = c0 := Finset.mem_singleton.mp hc
      subst hc0
      by_cases hall : ∀ y ∈ X, a y = true
      · exact hnext _ _ (prefix_extend hq h hh (Y ∪ S') x hxq a c
          (fun b hb hn => Finset.mem_union_left _ (Yset_mem.mpr ⟨b, hb, hn, rfl⟩))
          (fun b hb ha => ⟨hXS _ (Xset_mem.mpr ⟨b, hb, ha, rfl⟩),
            hall _ (Xset_mem.mpr ⟨b, hb, ha, rfl⟩)⟩))
      · have hfail : ∃ y ∈ X, a y = false := by
          by_contra hn
          apply hall
          intro y hy
          by_contra hy'
          exact hn ⟨y, hy, by simpa using hy'⟩
        obtain ⟨y0, hy0X, hy0⟩ := hfail
        have hblue_new : (q.move (Y ∪ S') x a c).blue x y0 :=
          Or.inr (Or.inl ⟨rfl, hXq y0 hy0X, hXS y0 hy0X, hy0⟩)
        have hPmem : x ∉ (subpos q F X).V := fun hm => hxq (Finset.mem_inter.mp hm).1
        have hchi : chi X (q.move (Y ∪ S') x a c) x ∈ X := (chi_spec ⟨y0, hy0X, hblue_new⟩).1
        have hf : ∀ u ∈ (q.restrict F).V, chi X (q.move (Y ∪ S') x a c) u = chi X q u := by
          intro u hu
          have hu' := Finset.mem_inter.mp hu
          unfold chi
          apply congrArg sInf
          ext y
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (blue_move_X q _ x a c hxq hu'.1 (hXq y h1) (hXS y h1)).mp h2⟩,
            fun ⟨h1, h2⟩ => ⟨h1, (blue_move_X q _ x a c hxq hu'.1 (hXq y h1) (hXS y h1)).mpr h2⟩⟩
        refine ih x hPmem a _ hchi (q.move (Y ∪ S') x a c) (insert x F)
          (prefix_keep hq _ x hxq a c) ?_ ?_ ?_ ?_
        · intro u hu
          show u ∈ insert x q.V
          rcases Finset.mem_insert.mp hu with e | hu'
          · exact e ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hF hu')
        · intro w hw
          rcases Finset.mem_insert.mp hw with e | hw'
          · intro hm
            obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hm
            exact hxq (e ▸ hbx ▸ hq.1 b hb)
          · exact hFd w hw'
        · intro w hw
          rcases Finset.mem_insert.mp hw with e | hw'
          · exact ⟨y0, hy0X, e ▸ hblue_new⟩
          · obtain ⟨y, hy, hb⟩ := hFb w hw'
            exact ⟨y, hy, (blue_move_X q _ x a c hxq (hF hw') (hXq y hy) (hXS y hy)).mpr hb⟩
        · show ((q.move (Y ∪ S') x a c).restrict (insert x F)).recolor _ = _
          rw [restrict_move_insert q F (Y ∪ S') S' x a c hxq hStF]
          exact Pos.recolor_move _ _ _ _ _ _ _ hf

end EHLifts
