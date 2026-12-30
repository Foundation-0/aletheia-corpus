import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.JetTheory (Kb)

section Elimination

variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]

private def RowsOff (s : Finset σ) (g : Matrix σ σ R) : Prop :=
  ∀ i ∉ s, ∀ j, g i j = (1 : Matrix σ σ R) i j

private def RespectsOrder (o : σ → ℕ) (g : Matrix σ σ R) : Prop := ∀ i j, g i j ≠ 0 → o i ≤ o j

private lemma of_transvection_mul {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (hor : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (Matrix.transvection a b c * g)) : Q g := by
  have := hmul _ _ (hT a b (-c) hab hor) h
  rwa [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, neg_add_cancel,
    Matrix.transvection_zero, Matrix.one_mul] at this

private lemma of_mul_transvection {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {a b : σ} (hab : a ≠ b) (hor : o a ≤ o b) (c : R)
    {g : Matrix σ σ R} (h : Q (g * Matrix.transvection a b c)) : Q g := by
  have := hmul _ _ h (hT a b (-c) hab hor)
  rwa [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hab, add_neg_cancel,
    Matrix.transvection_zero, Matrix.mul_one] at this

private lemma rowsOff_transvection_mul {s : Finset σ} {g : Matrix σ σ R} (hg : RowsOff s g) {a : σ}
    (ha : a ∈ s) (b : σ) (c : R) : RowsOff s (Matrix.transvection a b c * g) := by
  intro i hi j
  rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (by rintro rfl; exact hi ha)]
  exact hg i hi j

private lemma respectsOrder_transvection_mul {o : σ → ℕ} {g : Matrix σ σ R} (hg : RespectsOrder o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : RespectsOrder o (Matrix.transvection a b c * g) := by
  intro i j h
  by_cases hi : i = a
  · subst hi
    rw [Matrix.transvection_mul_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact hab.trans (hg b j (right_ne_zero_of_mul h))
    · exact hg i j h0
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi] at h
    exact hg i j h

private lemma respectsOrder_mul_transvection {o : σ → ℕ} {g : Matrix σ σ R} (hg : RespectsOrder o g)
    {a b : σ} (hab : o a ≤ o b) (c : R) : RespectsOrder o (g * Matrix.transvection a b c) := by
  intro i j h
  by_cases hj : j = b
  · subst hj
    rw [Matrix.mul_transvection_apply_same] at h
    by_cases h0 : g i j = 0
    · rw [h0, zero_add] at h
      exact (hg i a (right_ne_zero_of_mul h)).trans hab
    · exact hg i j h0
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hj] at h
    exact hg i j h

private lemma det_transvection_mul {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (Matrix.transvection a b c * g).det = g.det := by
  simp [Matrix.det_mul, hab]

private lemma det_mul_transvection {a b : σ} (hab : a ≠ b) (c : R) (g : Matrix σ σ R) :
    (g * Matrix.transvection a b c).det = g.det := by
  simp [Matrix.det_mul, hab]

variable {K : Type*} [Field K]

private lemma unit_pivot {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x) {k : σ}
    {s : Finset σ} (hk : k ∈ s) (hmin : ∀ i ∈ s, o k ≤ o i)
    (H : ∀ g : Matrix σ σ R, RowsOff s g → IsUnit g.det → RespectsOrder o g → IsUnit (g k k) → Q g)
    (g : Matrix σ σ R) (hg : RowsOff s g) (hd : IsUnit g.det) (ho : RespectsOrder o g) : Q g := by
  obtain ⟨i, hi⟩ : ∃ i, φ (g i k) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := RingHom.map_det φ g
    rw [Matrix.det_eq_zero_of_column_eq_zero (A := φ.mapMatrix g) k fun i => by simpa using h i]
      at h1
    exact (hd.map φ).ne_zero h1
  by_cases hkk : φ (g k k) = 0
  · have hik : i ≠ k := fun h => hi (h ▸ hkk)
    have hmem : i ∈ s := by
      by_contra hn
      exact hi (by rw [hg i hn k, Matrix.one_apply_ne hik, map_zero])
    have hor : o k ≤ o i := hmin i hmem
    apply of_transvection_mul hT hmul (Ne.symm hik) hor 1
    refine H _ (rowsOff_transvection_mul hg hk _ _)
      (by rw [det_transvection_mul (Ne.symm hik)]; exact hd)
      (respectsOrder_transvection_mul ho hor _) (hφ _ ?_)
    rw [Matrix.transvection_mul_apply_same, map_add, hkk, one_mul, zero_add]
    exact hi
  · exact H g hg hd ho (hφ _ hkk)

omit [Field K] in
private lemma clear_row {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ} (hk : k ∈ s) {u : R}
    (hu : IsUnit u)
    (H : ∀ g : Matrix σ σ R, RowsOff s g → IsUnit g.det → RespectsOrder o g → g k k = u →
      (∀ j, j ≠ k → g k j = 0) → Q g)
    (t : Finset σ) : ∀ g : Matrix σ σ R, RowsOff s g → IsUnit g.det → RespectsOrder o g →
      g k k = u → (∀ j, j ≠ k → j ∉ t → g k j = 0) → Q g := by
  induction t using Finset.induction_on with
  | empty =>
    exact fun g hg hd ho hkk h0 => H g hg hd ho hkk fun j hj => h0 j hj (Finset.notMem_empty j)
  | insert j t hjt ih =>
    intro g hg hd ho hkk h0
    by_cases hz : j = k ∨ g k j = 0
    · refine ih g hg hd ho hkk fun l hl hlt => ?_
      by_cases hlj : l = j
      · subst hlj; exact hz.resolve_left hl
      · exact h0 l hl (by simp [hlj, hlt])
    push Not at hz
    have hor : o k ≤ o j := ho k j hz.2
    apply of_mul_transvection hT hmul (Ne.symm hz.1) hor (-(Ring.inverse u * g k j))
    have hcol : ∀ i b, b ≠ j →
        (g * Matrix.transvection k j (-(Ring.inverse u * g k j))) i b = g i b :=
      fun i b hb => Matrix.mul_transvection_apply_of_ne _ _ _ _ hb _ _
    refine ih _ ?_ (by rw [det_mul_transvection (Ne.symm hz.1)]; exact hd)
      (respectsOrder_mul_transvection ho hor _) (by rw [hcol _ _ (Ne.symm hz.1), hkk]) ?_
    · intro i hi b
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      by_cases hb : b = j
      · subst hb
        rw [Matrix.mul_transvection_apply_same, hg i hi k, Matrix.one_apply_ne hik, mul_zero,
          add_zero]
        exact hg i hi _
      · rw [hcol _ _ hb]; exact hg i hi b
    · intro l hl hlt
      by_cases hlj : l = j
      · subst hlj
        rw [Matrix.mul_transvection_apply_same, hkk, neg_mul, mul_right_comm,
          Ring.inverse_mul_cancel _ hu, one_mul, add_neg_cancel]
      · rw [hcol _ _ hlj]; exact h0 l hl (by simp [hlj, hlt])

omit [Field K] in
private lemma scale_pivot {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) {k : σ} {s : Finset σ}
    (H : ∀ g : Matrix σ σ R, RowsOff (s.erase k) g → IsUnit g.det → RespectsOrder o g → Q g)
    (g : Matrix σ σ R) (hg : RowsOff s g) (hd : IsUnit g.det) (ho : RespectsOrder o g)
    (hu : IsUnit (g k k)) (hr : ∀ j, j ≠ k → g k j = 0) : Q g := by
  set d : σ → R := Function.update 1 k (g k k) with hd_def
  set e : σ → R := Function.update 1 k (Ring.inverse (g k k)) with he_def
  have hdU : ∀ i, IsUnit (d i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [d] using hu
    · simp [d, hi]
  have heU : ∀ i, IsUnit (e i) := fun i => by
    by_cases hi : i = k
    · subst hi; simpa [e] using hu.ringInverse
    · simp [e, hi]
  have hde : (fun i => d i * e i) = fun _ => 1 := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [d, e, Ring.mul_inverse_cancel _ hu]
    · simp [d, e, hi]
  have hrows : RowsOff (s.erase k) (Matrix.diagonal e * g) := by
    intro i hi j
    rw [Matrix.diagonal_mul]
    by_cases hik : i = k
    · subst hik
      by_cases hj : j = i
      · subst hj; simp [e, Ring.inverse_mul_cancel _ hu]
      · simp [hr j hj, Matrix.one_apply_ne (Ne.symm hj)]
    · have his : i ∉ s := fun h => hi (Finset.mem_erase.2 ⟨hik, h⟩)
      simp [e, hik, hg i his j]
  have hdet : IsUnit (Matrix.diagonal e * g).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_univ_iff.2 heU).mul hd
  have hresp : RespectsOrder o (Matrix.diagonal e * g) := by
    intro i j h
    rw [Matrix.diagonal_mul] at h
    exact ho i j (right_ne_zero_of_mul h)
  have := hmul _ _ (hD d hdU) (H _ hrows hdet hresp)
  rwa [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hde, Matrix.diagonal_one, Matrix.one_mul]
    at this

private theorem of_respectsOrder {o : σ → ℕ} {Q : Matrix σ σ R → Prop}
    (hT : ∀ a b (x : R), a ≠ b → o a ≤ o b → Q (Matrix.transvection a b x))
    (hD : ∀ d : σ → R, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d))
    (hmul : ∀ g h, Q g → Q h → Q (g * h)) (φ : R →+* K) (hφ : ∀ x, φ x ≠ 0 → IsUnit x)
    (g : Matrix σ σ R) (hd : IsUnit g.det) (ho : RespectsOrder o g) : Q g := by
  suffices ∀ s : Finset σ, ∀ g : Matrix σ σ R, RowsOff s g → IsUnit g.det → RespectsOrder o g →
      Q g from
    this Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hd ho
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro g hg hd ho
    rcases s.eq_empty_or_nonempty with rfl | hne
    · have : g = 1 := Matrix.ext fun i j => hg i (Finset.notMem_empty i) j
      subst this
      simpa using hD 1 fun _ => isUnit_one
    obtain ⟨k, hk, hmin⟩ := s.exists_min_image o hne
    refine unit_pivot hT hmul φ hφ hk hmin (fun g hg hd ho hu => ?_) g hg hd ho
    refine clear_row hT hmul hk hu (fun g hg hd ho hkk hr => ?_) Finset.univ g hg hd ho rfl
      fun _ _ h => absurd (Finset.mem_univ _) h
    exact scale_pivot hD hmul (ih _ (Finset.erase_ssubset hk)) g hg hd ho (hkk ▸ hu) hr

end Elimination

section Witt

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
private lemma isFrame_mul {B σ : Type} [Fintype σ] [DecidableEq σ] {G : Matrix σ σ (Witt p)}
    (hG : IsUnit G.det) {M : Matrix σ B (Witt p)} (hM : IsFrame M) : IsFrame (G * M) := by
  let φ : Witt p →+* Kb p := WittVector.constantCoeff
  have hc : ∀ x : Witt p, x.coeff 0 = φ x := fun _ => rfl
  have hGφ : IsUnit (G.map φ) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG.map φ
  have hMφ : LinearIndependent (Kb p) (M.map φ).row := hM
  have hinj : LinearMap.ker (Matrix.vecMulLinear (M.map φ)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_iff.2 hMφ)
  have h := (Matrix.linearIndependent_rows_of_isUnit hGφ).map' _ hinj
  unfold IsFrame
  convert h using 1
  funext α l
  simp only [hc, Matrix.mul_apply, map_sum, map_mul]
  rfl

private theorem comb_mul {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}
    (hξ : IsFrameRule ζ ξ κ) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ]
    (Z : 𝒜 → NameSampleSpace → ZMod (p ^ n)) (hZ : Unif fun ω α => Z α ω) (a : σ × Fin n → ℝ≥0) (o : σ → ℕ)
    (hlev : ∀ α γ, o α ≤ o γ → ∀ m, lev (fun j => a (α, j)) m ≤ lev (fun j => a (γ, j)) m)
    (G : Matrix σ σ (Witt p)) (hG : IsUnit G.det) (ho : ∀ α β, G α β ≠ 0 → o α ≤ o β)
    (M : Matrix σ 𝒜 (Witt p)) (hM : IsFrame M) : ξ Z (G * M) a = ξ Z M a := by
  let Q : Matrix σ σ (Witt p) → Prop := fun G =>
    IsUnit G.det ∧ ∀ M : Matrix σ 𝒜 (Witt p), IsFrame M → ξ Z (G * M) a = ξ Z M a
  have hT : ∀ b c (x : Witt p), b ≠ c → o b ≤ o c → Q (Matrix.transvection b c x) := by
    intro b c x hbc hor
    refine ⟨by rw [Matrix.det_transvection_of_ne _ _ hbc]; exact isUnit_one, fun M hM => ?_⟩
    have hM' : Matrix.transvection b c x * M =
        M.updateRow b (M b + ((p : Witt p) ^ 0 * x) • M c) := by
      ext i l
      by_cases hi : i = b
      · subst hi; simp [Matrix.transvection_mul_apply_same]
      · simp [Matrix.transvection_mul_apply_of_ne _ _ _ _ hi, hi]
    rw [hM']
    exact hξ.shear Z M a b c 0 x hbc hZ hM fun m => hlev b c hor m
  have hD : ∀ d : σ → Witt p, (∀ i, IsUnit (d i)) → Q (Matrix.diagonal d) := by
    intro d hd
    refine ⟨by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 hd, fun M hM => ?_⟩
    have hM' : Matrix.diagonal d * M = Matrix.of fun α l => d α * M α l := by
      ext i l
      simp [Matrix.diagonal_mul]
    rw [hM']
    exact hξ.unit Z M a d hZ hM hd
  have hmul : ∀ g h, Q g → Q h → Q (g * h) := fun g h hg hh =>
    ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun M hM => by
      rw [Matrix.mul_assoc, hg.2 _ (isFrame_mul hh.1 hM), hh.2 M hM]⟩
  exact (of_respectsOrder hT hD hmul WittVector.constantCoeff
    (fun x hx => WittVector.isUnit_of_coeff_zero_ne_zero x hx) G hG ho).2 M hM

end Witt

theorem adaptAtOf : AdaptAtOf := by
  intro hOF A n S P 𝒜 σ _ _ _ _ w E o g hP hw hE ho hdet hg
  have hmap : (Matrix.of fun α l => P.2 ((g * Matrix.of w) α l)) =
      g.map P.2 * Matrix.of fun α l => P.2 (w α l) := by
    ext α l
    simp [Matrix.mul_apply, map_sum]
  have hG : IsUnit (g.map P.2).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hdet
  have hGo : ∀ α β, g.map P.2 α β ≠ 0 → o α ≤ o β := fun α β h =>
    hg α β fun h0 => h (by simp [h0])
  have hlev : ∀ α γ, o α ≤ o γ → ∀ m,
      lev (fun j : Fin n => orders o (α, j)) m ≤ lev (fun j : Fin n => orders o (γ, j)) m := by
    intro α γ hαγ m
    rw [(hOF S o ho).2.2.1 α m, (hOF S o ho).2.2.1 γ m]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hαγ) h2
    · exact zero_le
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · unfold FrameAt
    rw [hmap]
    exact isFrame_mul hG hw
  · unfold Window.pt
    rw [hmap]
    exact comb_mul (S.cont P hP).jets E hE (orders o) o hlev _ hG hGo _ hw

end AbcNumberFields.DegreeFree.Layer.Bounded
