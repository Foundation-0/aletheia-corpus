import Conjectures.GrekosTypicalOrder.GapTransfer

/-!
# Parameters of the realization and the residue classes of the labels
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

variable (O : Finset ℕ) (b c q : ℕ)

/-- `K = |Ysel| + 1`; the multipliers are `λ_a = (46 K + idx a) / (100 K)`. -/
def KK : ℕ := (Ysel O b c q).card + 1
def denF : ℕ := 100 * KK O b c q
def idxU (a : Y) : ℕ := (Ysel O b c q).toList.idxOf a

def numF : Var → ℕ
  | Var.u a => 46 * KK O b c q + idxU O b c q a
  | _ => 0

/-- Residue of `u_a`. -/
def rhoF (a : Y) : ℕ :=
  if h : 7 ≤ q then Classical.choose (rho_exists h b c (rres q b c) (yc a)) else 0

def resF : Var → ℕ
  | Var.s p => p
  | Var.z => 2 * c + (q - rres q b c)
  | Var.t _ => rres q b c
  | Var.n => b + 3 * c
  | Var.u a => rhoF b c q a

/-- Formal residue class of a label. -/
def clsR : RL → ℤ
  | RL.y a => yc a
  | RL.z => 2 * c - rres q b c
  | RL.u a => rhoF b c q a
  | RL.v a => 3 * c - yc a - rhoF b c q a
  | RL.t _ => rres q b c

theorem numF_inj {a a' : Y} (ha : a ∈ Ysel O b c q) (ha' : a' ∈ Ysel O b c q)
    (h : numF O b c q (Var.u a) = numF O b c q (Var.u a')) : a = a' := by
  simp only [numF] at h
  have h1 : idxU O b c q a = idxU O b c q a' := by omega
  unfold idxU at h1
  have hm := Finset.mem_toList.2 ha
  have hm' := Finset.mem_toList.2 ha'
  have e1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hm)
  have e2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hm')
  rw [← e1, ← e2]
  simp only [h1]

/-- Hypothesis: the values of the variables lie in their prescribed classes. -/
def ResOK (xv : Var → ℕ) : Prop :=
  ∀ v ∈ smallsL O b c q ++ Var.n :: usL O b c q, xv v ≡ resF b c q v [MOD q]

theorem ResOK_Y {xv : Var → ℕ} (hR : ResOK O b c q xv) {a : Y} (ha : a ∈ Dy O b) :
    evalV xv a.form ≡ (yc a : ℤ) [ZMOD (q : ℤ)] := by
  unfold Dy at ha
  rcases Finset.mem_union.1 ha with h | h
  · obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 h
    simp [Y.form, yc, evalV_const]
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    have hm : Var.s p ∈ smallsL O b c q ++ Var.n :: usL O b c q := by
      simp only [smallsL, List.mem_append, List.mem_map, List.mem_cons, Finset.mem_toList]
      exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
    have := hR _ hm
    simp only [resF] at this
    simp only [Y.form, yc, evalV_var]
    exact Int.natCast_modEq_iff.2 this

theorem ResOK_R {xv : Var → ℕ} (hqpos : 0 < q) (hR : ResOK O b c q xv) {h : RL} (hh : h ∈ Rset O b c q) :
    evalV xv (h.form b) ≡ clsR b c q h [ZMOD (q : ℤ)] := by
  have hmem : ∀ v, v ∈ smallsL O b c q ++ Var.n :: usL O b c q →
      (xv v : ℤ) ≡ (resF b c q v : ℤ) [ZMOD (q : ℤ)] := fun v hv =>
    Int.natCast_modEq_iff.2 (hR v hv)
  unfold Rset Gset at hh
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hh
  rcases hh with (((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨i, hi, rfl⟩
  · exact ResOK_Y O b c q hR ha
  · have := hmem Var.z (by simp [smallsL])
    simp only [resF] at this
    simp only [RL.form, evalV_var, clsR]
    refine this.trans ?_
    have hq0 : 0 < q := hqpos
    have hle : rres q b c ≤ q := (Nat.mod_lt _ hq0).le
    have e : ((2 * c + (q - rres q b c) : ℕ) : ℤ) = 2 * c - rres q b c + q := by
      push_cast [Nat.cast_sub hle]; ring
    rw [e]
    exact Int.modEq_iff_dvd.2 ⟨-1, by ring⟩
  · have hm : Var.u a ∈ smallsL O b c q ++ Var.n :: usL O b c q := by
      simp only [usL, List.mem_append, List.mem_cons, List.mem_map, Finset.mem_toList]
      exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
    have := hmem _ hm
    simpa only [resF, RL.form, evalV_var, clsR] using this
  · have hm : Var.u a ∈ smallsL O b c q ++ Var.n :: usL O b c q := by
      simp only [usL, List.mem_append, List.mem_cons, List.mem_map, Finset.mem_toList]
      exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
    have h4 := hmem _ hm
    have h1 := hmem Var.n (by simp)
    have haD : a ∈ Dy O b := (Finset.mem_filter.1 ha).1
    have h3 := ResOK_Y O b c q hR haD
    simp only [resF] at h1 h4
    simp only [RL.form, evalV_sub, evalV_var, evalV_const, clsR]
    have := ((h1.sub (Int.ModEq.refl (b : ℤ))).sub h3).sub h4
    have e : (((b + 3 * c : ℕ) : ℤ) - b - yc a - rhoF b c q a) = 3 * c - yc a - rhoF b c q a := by
      push_cast; ring
    rw [e] at this
    exact this
  · have := hmem (Var.t i) (by
      simp only [smallsL, List.mem_append, List.mem_map, List.mem_cons, List.mem_range]
      exact Or.inl (Or.inr (Or.inr ⟨i, Finset.mem_range.1 hi, rfl⟩)))
    simpa only [resF, RL.form, evalV_var, clsR] using this

/-- Order of magnitude (in units of `n / denF`) of a label. -/
def ordO : RL → ℕ
  | RL.u a => numF O b c q (Var.u a)
  | RL.v a => denF O b c q - numF O b c q (Var.u a)
  | _ => 0

/-- The class-`r` predicate on labels. -/
def ClsF (S : Set ℕ) (h : RL) : Prop :=
  clsR b c q h ≡ (rres q b c : ℤ) [ZMOD (q : ℤ)] ∧ Item.valid S (Sum.inl h)

/-- Pairs that receive a label `l_P`. -/
def selP (h1 h2 : RL) : Prop :=
  h1 ∈ Rset O b c q ∧ h2 ∈ Rset O b c q ∧ h1 ≠ RL.y (Sum.inl b) ∧ h2 ≠ RL.y (Sum.inl b) ∧
  clsR b c q h1 + clsR b c q h2 ≡ (b + c : ℤ) [ZMOD (q : ℤ)] ∧
  ordO O b c q h1 + ordO O b c q h2 < denF O b c q

/-- The labels that are actually used. -/
def Isel : Finset FItem :=
  (FIall O b c q).filter (fun e => match e with
    | FItem.l h1 h2 _ _ => selP O b c q h1 h2
    | _ => True)

theorem Isel_sub : Isel O b c q ⊆ FIall O b c q := Finset.filter_subset _ _

theorem Rset_valid {S : Set ℕ} (hOS : (O : Set ℕ) ⊆ S) {h : RL} (hh : h ∈ Rset O b c q) :
    Item.valid S (Sum.inl h) := by
  unfold Rset Gset at hh
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hh
  rcases hh with (((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨i, hi, rfl⟩
  · unfold Dy at ha
    rcases Finset.mem_union.1 ha with h | h
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 h
      exact hOS ho
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 h
      trivial
  · trivial
  · trivial
  · have haD : a ∈ Dy O b := (Finset.mem_filter.1 ha).1
    unfold Dy at haD
    rcases Finset.mem_union.1 haD with h | h
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 h
      exact hOS ho
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 h
      trivial
  · trivial

theorem Rset_Rm {h : RL} (hh : h ∈ Rset O b c q) : Rm (ell O b c q) h := by
  unfold Rset Gset at hh
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hh
  have nt : ∀ h : RL, (∀ i, h ≠ RL.t i) → Rm (ell O b c q) h := fun h hn =>
    Or.inl (fun ⟨i, e⟩ => hn i e)
  rcases hh with (((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨i, hi, rfl⟩
  · exact nt _ (fun i e => by cases e)
  · exact nt _ (fun i e => by cases e)
  · exact nt _ (fun i e => by cases e)
  · exact nt _ (fun i e => by cases e)
  · exact Or.inr ⟨i, Finset.mem_range.1 hi, rfl⟩

theorem selP_SelC {S : Set ℕ} (hOS : (O : Set ℕ) ⊆ S) (hqodd : Odd q) {h1 h2 : RL}
    (hs : selP O b c q h1 h2) : SelC (ell O b c q) (ClsF b c q S) h1 h2 := by
  obtain ⟨m1, m2, _, _, hc, _⟩ := hs
  have hr2 : (2 * (rres q b c : ℤ)) ≡ (b + c : ℤ) [ZMOD (q : ℤ)] := by
    have := Int.natCast_modEq_iff.2 (rres_spec hqodd b c)
    push_cast at this; exact this
  have ht : ∀ i, clsR b c q (RL.t i) = (rres q b c : ℤ) := fun i => rfl
  have hc' := hc.trans hr2.symm
  rw [two_mul] at hc'
  refine ⟨Rset_Rm O b c q m1, Rset_Rm O b c q m2, ?_, ?_⟩
  · rintro ⟨i, rfl⟩ _
    refine ⟨?_, Rset_valid O b c q hOS m2⟩
    rw [ht] at hc'
    exact Int.ModEq.add_left_cancel' (rres q b c : ℤ) hc'
  · rintro ⟨i, rfl⟩ _
    refine ⟨?_, Rset_valid O b c q hOS m1⟩
    rw [ht] at hc'
    exact Int.ModEq.add_right_cancel' (rres q b c : ℤ) hc'

end

end GapForms

end GrekosTypicalOrder
