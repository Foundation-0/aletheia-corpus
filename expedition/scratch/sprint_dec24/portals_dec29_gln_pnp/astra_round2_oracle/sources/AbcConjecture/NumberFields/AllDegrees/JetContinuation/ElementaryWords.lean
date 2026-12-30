import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb)

namespace ElementaryWords

section Elimination

variable {A : Type} [Fintype A] [DecidableEq A] {R : Type*} [CommRing R]

def RowsOff (s : Finset A) (g : Matrix A A R) : Prop := ∀ i ∉ s, ∀ j, g i j = (1 : Matrix A A R) i j

private lemma of_transvection_mul {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma of_mul_transvection {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {a b : A} (hab : a ≠ b) (c : R) {g : Matrix A A R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma rowsOff_transvection_mul {s : Finset A} {g : Matrix A A R} (hg : RowsOff s g) {a : A} (ha : a ∈ s)
    (b : A) (c : R) : RowsOff s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma det_transvection_mul {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma det_mul_transvection {a b : A} (hab : a ≠ b) (c : R) (g : Matrix A A R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]


private lemma diagonal_mul_transvection_mul_diagonal {a b : A} (hab : a ≠ b) {d e : R} (hde : d * e = 1) (y : R) :
    Matrix.diagonal (Function.update 1 a d) * Matrix.transvection a b y * Matrix.diagonal (Function.update 1 a e) =
      Matrix.transvection a b (d * y) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Function.update_apply,
    Pi.one_apply]
  split_ifs <;> grind

private lemma clear_column {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, RowsOff (insert k s) g → g.det = 1 → g k k = u → (∀ i, i ≠ k → g i k = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, RowsOff (insert k s) g → g.det = 1 → g k k = u →
      (∀ i, i ≠ k → i ∉ t → g i k = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk h0 => H g hg hd hk fun i hi => h0 i hi (Finset.notMem_empty i)
  | insert i t hit ih =>
    intro g hg hd hk h0
    by_cases hz : i = k ∨ g i k = 0
    · refine ih g hg hd hk fun j hj hjt => ?_
      by_cases hji : j = i
      · subst hji; exact hz.resolve_left hj
      · exact h0 j hj (by simp [hji, hjt])
    push Not at hz
    have hmem : i ∈ insert k s := by
      by_contra hi
      exact hz.2 (by rw [hg i hi k, Matrix.one_apply_ne hz.1])
    apply of_transvection_mul hT hmul hz.1 (-(g i k * Ring.inverse u))
    refine ih _ (rowsOff_transvection_mul hg hmem _ _) (by rw [det_transvection_mul hz.1, hd]) ?_ ?_
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hz.1), hk]
    · intro j hj hjt
      by_cases hji : j = i
      · subst hji
        rw [Matrix.transvection_mul_apply_same, hk, neg_mul, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one,
          add_neg_cancel]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hji]
        exact h0 j hj (by simp [hji, hjt])

private lemma clear_row {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} {u : R} (hu : IsUnit u)
    (H : ∀ g : Matrix A A R, RowsOff (insert k s) g → g.det = 1 → g k k = u → (∀ i, i ≠ k → g i k = 0) →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset A) : ∀ g : Matrix A A R, RowsOff (insert k s) g → g.det = 1 → g k k = u →
      (∀ i, i ≠ k → g i k = 0) → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty => exact fun g hg hd hk hc h0 => H g hg hd hk hc fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t hjt ih =>
    intro g hg hd hk hc h0
    by_cases hz : j = k
    · refine ih g hg hd hk hc fun l hl hlt => h0 l hl (by simp [hlt, hz ▸ hl])
    apply of_mul_transvection hT hmul (Ne.symm hz) (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    have hrow : ∀ i, i ≠ k → (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i j = g i j := by
      intro i hi
      rw [Matrix.mul_transvection_apply_same, hc i hi, mul_zero, add_zero]
    refine ih _ ?_ (by rw [det_mul_transvection (Ne.symm hz), hd]) (by rw [hcol _ _ (Ne.symm hz), hk])
      (fun i hi => by rw [hcol _ _ (Ne.symm hz), hc i hi]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k s)
      by_cases hb : b = j
      · subst hb; rw [hrow i hik]; exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hk, neg_mul, mul_right_comm, Ring.inverse_mul_cancel _ hu,
          one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

private lemma rowsOff_of_pivot {k : A} {s : Finset A} {u : R} (hs : s.Nonempty → u = 1) (g : Matrix A A R)
    (hg : RowsOff (insert k s) g) (hd : g.det = 1) (hk : g k k = u) (hr : ∀ j, j ≠ k → g k j = 0) :
    RowsOff s g := by
  have hu : u = 1 := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have hdiag : g = Matrix.diagonal (Function.update 1 k u) := by
        ext i j
        by_cases hi : i = k
        · subst hi
          by_cases hj : j = i
          · subst hj; simp [hk]
          · simp [hr j hj, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
        · rw [hg i (by simpa using hi) j]
          by_cases hj : i = j
          · subst hj; simp [hi]
          · simp [Matrix.one_apply_ne hj, Matrix.diagonal_apply_ne _ hj]
      rw [hdiag, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ k)] at hd
      simpa using hd
    · exact hs hne
  intro i hi j
  by_cases hik : i = k
  · subst hik
    by_cases hj : j = i
    · subst hj; rw [hk, hu, Matrix.one_apply_eq]
    · rw [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
  · exact hg i (by simp [hik, hi]) j

private lemma pivot_one {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    {k : A} {s : Finset A} (hks : k ∉ s)
    (H : ∀ g : Matrix A A R, RowsOff (insert k s) g → g.det = 1 → IsUnit (g k k) → (s.Nonempty → g k k = 1) → Q g)
    (g : Matrix A A R) (hg : RowsOff (insert k s) g) (hd : g.det = 1) (hu : IsUnit (g k k)) : Q g := by
  rcases s.eq_empty_or_nonempty with hs | ⟨j, hj⟩
  · exact H g hg hd hu fun h => absurd hs h.ne_empty
  have hjk : j ≠ k := fun h => hks (h ▸ hj)
  have hjm : j ∈ insert k s := Finset.mem_insert_of_mem hj
  apply of_transvection_mul hT hmul hjk ((1 - g j k) * Ring.inverse (g k k))
  set g₁ := Matrix.transvection j k ((1 - g j k) * Ring.inverse (g k k)) * g with hg₁
  have h₁k : g₁ k k = g k k := Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hjk) _ _
  have h₁j : g₁ j k = 1 := by
    rw [hg₁, Matrix.transvection_mul_apply_same, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one,
      add_sub_cancel]
  apply of_transvection_mul hT hmul (Ne.symm hjk) (1 - g₁ k k)
  have h₂ : (Matrix.transvection k j (1 - g₁ k k) * g₁) k k = 1 := by
    rw [Matrix.transvection_mul_apply_same, h₁j, mul_one, add_sub_cancel]
  refine H _ (rowsOff_transvection_mul (rowsOff_transvection_mul hg hjm _ _) (Finset.mem_insert_self k s) _ _)
    (by rw [det_transvection_mul (Ne.symm hjk), det_transvection_mul hjk, hd]) (by rw [h₂]; exact isUnit_one)
    fun _ => h₂

variable {K : Type*} [Field K]

private lemma unit_pivot {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : A} {s : Finset A}
    (H : ∀ g : Matrix A A R, RowsOff (insert k s) g → g.det = 1 → IsUnit (g k k) → Q g)
    (g : Matrix A A R) (hg : RowsOff (insert k s) g) (hd : g.det = 1) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [hd, map_one, Matrix.det_eq_zero_of_column_eq_zero k (fun i => by simpa using h i)] at h1
    exact one_ne_zero h1
  by_cases hkk : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ hkk)
    have hmem : i ∈ insert k s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    apply of_transvection_mul hT hmul (Ne.symm hik) 1
    refine H _ (rowsOff_transvection_mul hg (Finset.mem_insert_self k s) _ _)
      (by rw [det_transvection_mul (Ne.symm hik), hd]) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, hkk, one_mul, zero_add]
    exact hi
  · exact H g hg hd (hφ _ hkk)

theorem of_det_eq_one {Q : Matrix A A R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → Q (Matrix.transvection a b x)) (h1 : Q 1) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) (g : Matrix A A R) (hd : g.det = 1) : Q g := by
  suffices ∀ s : Finset A, ∀ g : Matrix A A R, RowsOff s g → g.det = 1 → Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg _
    have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
    exact this ▸ h1
  | insert k s hks ih =>
    refine unit_pivot hT hmul φ hφ (pivot_one hT hmul hks fun g hg hd hu hs => ?_)
    refine clear_column hT hmul hu (fun g hg hd hk hc => ?_) Finset.univ g hg hd rfl (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    refine clear_row hT hmul hu (fun g hg hd hk hc hr => ?_) Finset.univ g hg hd hk hc (fun _ _ h => absurd
      (Finset.mem_univ _) h)
    exact ih g (rowsOff_of_pivot (fun h => hk ▸ hs h) g hg hd hk hr) hd

end Elimination


section Witt

variable {p : ℕ} [Fact p.Prime]

private lemma exists_teichmuller_add_p_mul (x : Witt p) :
    ∃ z : Witt p, x = WittVector.teichmuller p (x.coeff 0) + (p : Witt p) * z := by
  by_cases h0 : x - WittVector.teichmuller p (x.coeff 0) = 0
  · exact ⟨0, by rw [mul_zero, add_zero]; exact sub_eq_zero.mp h0⟩
  obtain ⟨m, b, hb, hdb⟩ := WittVector.exists_eq_pow_p_mul _ h0
  have hc : (x - WittVector.teichmuller p (x.coeff 0)).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero (x - WittVector.teichmuller p (x.coeff 0)) (WittVector.teichmuller p (x.coeff 0))
    rw [sub_add_cancel, WittVector.teichmuller_coeff_zero] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  rcases m with _ | m
  · rw [hdb, pow_zero, one_mul] at hc
    exact absurd hc hb
  · refine ⟨(p : Witt p) ^ m * b, ?_⟩
    rw [← mul_assoc, ← pow_succ', ← hdb, add_sub_cancel]

variable {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] {Q : Matrix A A (Witt p) → Prop}

theorem transvection_mem (hZ : ∀ a b (c : ℤ), a ≠ b → Q (Matrix.transvection a b (c : Witt p)))
    (hD : ∀ a (t : (Kb p)ˣ), Q (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : Kb p)))))
    (h1 : Q 1) (hmul : ∀ g h, Q g → Q h → Q (g * h))
    (hcong : ∀ g h, (∀ a b, (p : Witt p) ^ n ∣ g a b - h a b) → Q g → Q h) {a b : A} (hab : a ≠ b) (x : Witt p) :
    Q (Matrix.transvection a b x) := by
  have hzero : Q (Matrix.transvection a b 0) := by rw [Matrix.transvection_zero]; exact h1
  have hadd : ∀ x y, Q (Matrix.transvection a b x) → Q (Matrix.transvection a b y) →
      Q (Matrix.transvection a b (x + y)) := fun x y hx hy => by
    rw [← Matrix.transvection_mul_transvection_same _ _ hab]; exact hmul _ _ hx hy
  have hnat : ∀ (k : ℕ) y, Q (Matrix.transvection a b y) → Q (Matrix.transvection a b (k * y)) := by
    intro k y hy
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]; exact hzero
    | succ k ih => rw [Nat.cast_succ, add_one_mul]; exact hadd _ _ ih hy
  have hteich : ∀ (t : Kb p) y, Q (Matrix.transvection a b y) →
      Q (Matrix.transvection a b (WittVector.teichmuller p t * y)) := by
    intro t y hy
    by_cases ht : t = 0
    · rw [ht, WittVector.teichmuller_zero, zero_mul]; exact hzero
    have hinv : WittVector.teichmuller p ((Units.mk0 t ht : (Kb p)ˣ) : Kb p) *
        WittVector.teichmuller p (((Units.mk0 t ht)⁻¹ : (Kb p)ˣ) : Kb p) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have key := diagonal_mul_transvection_mul_diagonal hab hinv y
    simp only [Units.val_mk0] at key
    rw [← key]
    exact hmul _ _ (hmul _ _ (hD a (Units.mk0 t ht)) hy) (hD a _)
  have hone : Q (Matrix.transvection a b 1) := by simpa using hZ a b 1 hab
  have happrox : ∀ (k : ℕ) (x : Witt p), ∃ y, Q (Matrix.transvection a b y) ∧ (p : Witt p) ^ k ∣ x - y := by
    intro k
    induction k with
    | zero => exact fun x => ⟨0, hzero, by rw [pow_zero]; exact one_dvd _⟩
    | succ k ih =>
      intro x
      obtain ⟨z, hz⟩ := exists_teichmuller_add_p_mul x
      obtain ⟨y, hy, hzy⟩ := ih z
      refine ⟨WittVector.teichmuller p (x.coeff 0) * 1 + (p : Witt p) * y, hadd _ _ (hteich _ _ hone) (hnat p y hy), ?_⟩
      have hxy : x - (WittVector.teichmuller p (x.coeff 0) * 1 + (p : Witt p) * y) = (p : Witt p) * (z - y) := by
        rw [mul_one]; nth_rewrite 1 [hz]; ring
      rw [hxy, pow_succ']
      exact mul_dvd_mul_left _ hzy
  obtain ⟨y, hy, hxy⟩ := happrox n x
  refine hcong _ _ (fun i j => ?_) hy
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  split_ifs
  · rw [add_sub_add_left_eq_sub]; exact dvd_sub_comm.mp hxy
  · rw [sub_self]; exact dvd_zero _

end Witt

end ElementaryWords

open ElementaryWords in
theorem elementaryWords : ElementaryWords := by
  intro p _ n A _ _ Q hZ hD h1 hmul hcong
  have hT : ∀ a b (x : Witt p), a ≠ b → Q (Matrix.transvection a b x) :=
    fun a b x hab => transvection_mem hZ hD h1 hmul hcong hab x
  exact ⟨hT, fun g hg => of_det_eq_one hT h1 hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) g hg⟩


end AbcNumberFields.DegreeFree
