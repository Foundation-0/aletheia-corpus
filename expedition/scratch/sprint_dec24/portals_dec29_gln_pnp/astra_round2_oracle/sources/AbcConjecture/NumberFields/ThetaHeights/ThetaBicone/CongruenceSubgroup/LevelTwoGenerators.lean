module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorLevelTwo
public import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.CongruenceSubgroup.LevelTwoElementaryMatrices

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix LevelTwo

variable {g : ℕ}

private def Admissible (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  (∀ j ∉ F, a j = 0 ∧ c j = 0) ∧ Primitive (Sum.elim a c) ∧ a p % 2 = 1 ∧
    (∀ i, i ≠ p → a i % 2 = 0) ∧ ∀ i, c i % 2 = 0

private lemma Admissible.mulVec {F : Finset (Fin g)} {p : Fin g} {a c a' c' : Fin g → ℤ}
    (h : Admissible F p a c) {m : symplecticGroup (Fin g) ℤ} (hm : m ∈ levelTwoGenerated g)
    (hmF : FixesOutside F m) (hv : m.1 *ᵥ Sum.elim a c = Sum.elim a' c') :
    Admissible F p a' c' := by
  obtain ⟨hs, hprim, h1, h2, h3⟩ := h
  have hd : ∀ x, (2 : ℤ) ∣ Sum.elim a' c' x - Sum.elim a c x := fun x => by
    rw [← hv]; exact two_dvd_mulVec_sub (levelTwoGenerated_congruentOne hm) _ x
  refine ⟨fun j hj => ?_, by rw [← hv]; exact hprim.mulVec m, ?_, fun i hi => ?_, fun i => ?_⟩
  · have e := hmF.mulVec_apply (Sum.elim a c) hj
    rw [hv] at e
    simp only [Sum.elim_inl, Sum.elim_inr] at e
    exact ⟨e.1.trans (hs j hj).1, e.2.trans (hs j hj).2⟩
  · have e := hd (Sum.inl p)
    simp only [Sum.elim_inl] at e
    omega
  · have e := hd (Sum.inl i)
    simp only [Sum.elim_inl] at e
    have := h2 i hi
    omega
  · have e := hd (Sum.inr i)
    simp only [Sum.elim_inr] at e
    have := h3 i
    omega

private def Reaches (F : Finset (Fin g)) (p : Fin g) (a c : Fin g → ℤ) : Prop :=
  ∃ h : symplecticGroup (Fin g) ℤ, h ∈ levelTwoGenerated g ∧ FixesOutside F h ∧
    h.1 *ᵥ Sum.elim a c = Sum.elim (Pi.single p 1) 0

private def offWeight (p : Fin g) (f : Fin g → ℤ) : ℕ :=
  ∑ i ∈ Finset.univ.erase p, (f i).natAbs

private lemma offWeight_eq {p : Fin g} {f f' : Fin g → ℤ} (h : ∀ i, i ≠ p → f' i = f i) :
    offWeight p f' = offWeight p f :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)]

private lemma offWeight_lt {p i : Fin g} {f f' : Fin g → ℤ} (hip : i ≠ p)
    (h : ∀ x, x ≠ i → x ≠ p → f' x = f x) (hi : (f' i).natAbs < (f i).natAbs) :
    offWeight p f' < offWeight p f := by
  refine Finset.sum_lt_sum (fun x hx => ?_) ⟨i, Finset.mem_erase.2 ⟨hip, Finset.mem_univ _⟩, hi⟩
  by_cases hxi : x = i
  · subst hxi; exact hi.le
  · rw [h x hxi (Finset.ne_of_mem_erase hx)]

private lemma exists_natAbs_add_two_mul_lt (x y : ℤ) (hy : y ≠ 0) (h : y.natAbs < x.natAbs) :
    ∃ k : ℤ, (x + 2 * k * y).natAbs < x.natAbs := by
  refine ⟨if (0 < x) = (0 < y) then -1 else 1, ?_⟩
  split_ifs with hs <;> simp at hs <;> omega

private lemma descent (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) :
    ∀ n₁ n₂ n₃ n₄ : ℕ, ∀ a c : Fin g → ℤ, (a p).natAbs = n₁ → offWeight p c = n₂ →
      (c p).natAbs = n₃ → offWeight p a = n₄ → Admissible F p a c → Reaches F p a c := by
  intro n₁
  induction n₁ using Nat.strong_induction_on with
  | _ n₁ ih₁ =>
  intro n₂
  induction n₂ using Nat.strong_induction_on with
  | _ n₂ ih₂ =>
  intro n₃
  induction n₃ using Nat.strong_induction_on with
  | _ n₃ ih₃ =>
  intro n₄
  induction n₄ using Nat.strong_induction_on with
  | _ n₄ ih₄ =>
  intro a c hn₁ hn₂ hn₃ hn₄ hA
  subst hn₁ hn₂ hn₃ hn₄
  obtain ⟨hs, hprim, hp1, hpa, hpc⟩ := hA
  have memF : ∀ i, (a i ≠ 0 ∨ c i ≠ 0) → i ∈ F := fun i hi => by
    by_contra h
    rcases hi with hi | hi
    · exact hi (hs i h).1
    · exact hi (hs i h).2
  have step : ∀ (m : symplecticGroup (Fin g) ℤ) (a' c' : Fin g → ℤ), m ∈ levelTwoGenerated g →
      FixesOutside F m → m.1 *ᵥ Sum.elim a c = Sum.elim a' c' →
      (Admissible F p a' c' → Reaches F p a' c') → Reaches F p a c := by
    intro m a' c' hm hmF hmv hr
    obtain ⟨h, hh, hhF, hhv⟩ := hr (Admissible.mulVec ⟨hs, hprim, hp1, hpa, hpc⟩ hm hmF hmv)
    exact ⟨h * m, mul_mem hh hm, hhF.mul hmF, by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec, hmv, hhv]⟩
  have hap : a p ≠ 0 := by omega
  by_cases hcp : c p = 0
  swap
  · have hne : (c p).natAbs ≠ (a p).natAbs := by have := hpc p; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_natAbs_add_two_mul_lt (a p) (c p) hcp hlt
      have hlt' : ((a + Pi.single p (2 * k * c p) : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ _ _ (shiftTop_mem p k) (shiftTop_fixes hp k) (shiftTop_mulVec p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := exists_natAbs_add_two_mul_lt (c p) (a p) hap hgt
      have hlt' : ((Pi.single p (2 * k * a p) + c : Fin g → ℤ) p).natAbs < (c p).natAbs := by
        simpa [add_comm] using hk
      exact step _ _ _ (shiftBottom_mem p k) (shiftBottom_fixes hp k)
        (shiftBottom_mulVec p k a c)
        fun h' => ih₃ _ hlt' _ _ _ rfl (offWeight_eq fun i hi => by simp [hi]) rfl rfl h'
  by_cases hC : ∃ i, i ≠ p ∧ c i ≠ 0
  · obtain ⟨i, hip, hci⟩ := hC
    have hiF := memF i (Or.inr hci)
    have hne : (c i).natAbs ≠ (a p).natAbs := by have := hpc i; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_natAbs_add_two_mul_lt (a p) (c i) hci hlt
      have hlt' :
          ((a + Pi.single i (2 * k * c p) + Pi.single p (2 * k * c i) : Fin g → ℤ) p).natAbs <
            (a p).natAbs := by simpa [hcp, hip] using hk
      exact step _ _ _ (crossTop_mem i p k) (crossTop_fixes hiF hp k) (crossTop_mulVec i p k a c)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := exists_natAbs_add_two_mul_lt (c i) (a p) hap hgt
      have hlt' : offWeight p (c + Pi.single i (2 * k * a p) + Pi.single p (2 * k * a i)) <
          offWeight p c := offWeight_lt hip (fun x hxi hxp => by simp [hxi, hxp])
            (by simpa [hip] using hk)
      exact step _ _ _ (crossBottom_mem i p k) (crossBottom_fixes hiF hp k)
        (crossBottom_mulVec i p k a c)
        fun h' => ih₂ _ hlt' _ _ _ _ rfl rfl rfl rfl h'
  push Not at hC
  have hc0 : c = 0 := funext fun i => by
    by_cases hi : i = p
    · subst hi; exact hcp
    · exact hC i hi
  subst hc0
  by_cases hA' : ∃ i, i ≠ p ∧ a i ≠ 0
  · obtain ⟨i, hip, hai⟩ := hA'
    have hiF := memF i (Or.inl hai)
    have hne : (a i).natAbs ≠ (a p).natAbs := by have := hpa i hip; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_natAbs_add_two_mul_lt (a p) (a i) hai hlt
      have hlt' : ((a + Pi.single p (2 * k * a i) : Fin g → ℤ) p).natAbs < (a p).natAbs := by
        simpa using hk
      exact step _ (a + Pi.single p (2 * k * a i)) 0 (shiftAcross_mem p i k (Ne.symm hip))
        (shiftAcross_fixes hp hiF k _) (by rw [shiftAcross_mulVec]; simp)
        fun h' => ih₁ _ hlt' _ _ _ _ _ rfl rfl rfl rfl h'
    · obtain ⟨k, hk⟩ := exists_natAbs_add_two_mul_lt (a i) (a p) hap hgt
      have hlt' : offWeight p (a + Pi.single i (2 * k * a p)) < offWeight p a :=
        offWeight_lt hip (fun x hxi _ => by simp [hxi]) (by simpa using hk)
      exact step _ (a + Pi.single i (2 * k * a p)) 0 (shiftAcross_mem i p k hip)
        (shiftAcross_fixes hiF hp k _) (by rw [shiftAcross_mulVec]; simp)
        fun h' => ih₄ _ hlt' _ _ (by simp [Ne.symm hip]) rfl rfl rfl h'
  push Not at hA'
  obtain ⟨u, ha⟩ : ∃ u, a = Pi.single p u := ⟨a p, funext fun x => by
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx, hA' x hx]⟩
  subst ha
  have hu : IsUnit u := hprim u (fun x => by
    cases x with
    | inl x => by_cases hx : x = p <;> simp [hx]
    | inr x => simp)
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · exact ⟨1, one_mem _, fixesOutside_one F, by rw [OneMemClass.coe_one, one_mulVec]⟩
  · refine ⟨flipSign p, flipSign_mem p, flipSign_fixes hp, ?_⟩
    rw [flipSign_mulVec]
    congr 1
    · funext x; simp [Pi.single_apply]; split_ifs <;> omega
    · simp

private lemma exists_to_inr (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F) (a c : Fin g → ℤ)
    (hs : ∀ j ∉ F, a j = 0 ∧ c j = 0) (hcp : c p = 1) (ha2 : ∀ i, a i % 2 = 0)
    (hc2 : ∀ i, i ≠ p → c i % 2 = 0) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ levelTwoGenerated g ∧ FixesOutside F h ∧
      h.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      h.1 *ᵥ Sum.elim a c = Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set e : Fin g → ℤ := Pi.single p 1 with he
  set S : Matrix (Fin g) (Fin g) ℤ := single p p (a ⬝ᵥ c) - (vecMulVec a e + vecMulVec e a)
    with hSdef
  have hS : Sᵀ = S := by
    rw [hSdef, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e a)]
  set b : Fin g → ℤ := fun i => a i / 2 with hbdef
  have hab : a = 2 • b := funext fun i => by
    simp only [Pi.smul_apply, hbdef, nsmul_eq_mul, Nat.cast_ofNat]
    have := ha2 i
    omega
  set S' : Matrix (Fin g) (Fin g) ℤ := single p p (b ⬝ᵥ c) - (vecMulVec b e + vecMulVec e b)
    with hS'def
  have hS' : S'ᵀ = S' := by
    rw [hS'def, transpose_sub, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
      transpose_single, add_comm (vecMulVec e b)]
  have hS2 : S = 2 • S' := by
    rw [hSdef, hS'def, hab, smul_dotProduct]
    ext x y
    simp [vecMulVec_apply, single_apply]
    split_ifs <;> ring
  set d : Fin g → ℤ := c - e with hddef
  have hd : d p = 0 := by simp [hddef, he, hcp]
  have hdd : vecMulVec e d * vecMulVec e d = 0 := by
    ext x y
    simp only [mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single p (fun z _ hz => by simp [he, hz]) (by simp)]
    simp [hd]
  have hUV : (1 + vecMulVec e d) * (1 - vecMulVec e d) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hdd]; abel
  have hU : CongruentOne 2 (1 + vecMulVec e d) := congruentOne_two_iff.2 fun x y => by
    simp only [add_sub_cancel_left, vecMulVec_apply]
    apply Dvd.dvd.mul_left
    by_cases hy : y = p
    · subst hy; simp [hd]
    · have := hc2 y hy
      simp [hddef, he, hy]
      omega
  have hSc : a + S *ᵥ c = 0 := by
    funext x
    simp [hSdef, sub_mulVec, add_mulVec, vecMulVec_mulVec, single_mulVec, he, hcp,
      Pi.single_apply, Function.update_apply]
  refine ⟨blockDiagonal _ _ hUV * upperTranslation S hS,
    mul_mem (blockDiagonal_mem _ _ _ hU) (upperTranslation_mem _ S' _ hS' hS2), ?_, ?_, ?_⟩
  · intro j hj
    have hjp : p ≠ j := fun h => hj (h ▸ hp)
    have hdj : d j = 0 := by simp [hddef, he, (hs j hj).2, Ne.symm hjp]
    have hScol : S *ᵥ Pi.single j 1 = 0 := by
      funext x
      simp [hSdef, he, hjp, Ne.symm hjp, (hs j hj).1, Pi.single_apply, vecMulVec_apply]
    constructor
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upperTranslation_mulVec, blockDiagonal_mulVec]
      congr 1 <;> funext x <;>
        simp [he, hdj, Pi.single_apply, vecMulVec_apply, one_apply]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upperTranslation_mulVec, hScol,
        blockDiagonal_mulVec]
      congr 1 <;> funext x <;>
        simp [he, Ne.symm hjp, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upperTranslation_mulVec, blockDiagonal_mulVec]
    congr 1 <;> funext x <;>
      simp [he, hd, Pi.single_apply, vecMulVec_apply, one_apply]
  · rw [MulMemClass.coe_mul, ← mulVec_mulVec, upperTranslation_mulVec, hSc, blockDiagonal_mulVec]
    congr 1 <;> funext x <;>
      simp [sub_mulVec, vecMulVec_mulVec, he, hddef, hcp, Pi.single_apply]

private lemma CongruentOne.emod_two {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : CongruentOne 2 M) (x y : ι) : (M x y - if x = y then 1 else 0) % 2 = 0 := by
  have := congruentOne_two_iff.1 hM x y
  simp only [Matrix.sub_apply, one_apply] at this
  omega

private lemma exists_fix_coordinate (F : Finset (Fin g)) (p : Fin g) (hp : p ∈ F)
    (γ : symplecticGroup (Fin g) ℤ) (hγ : FixesOutside F γ) (hγ2 : CongruentOne 2 γ.1) :
    ∃ h : symplecticGroup (Fin g) ℤ, h ∈ levelTwoGenerated g ∧ FixesOutside F h ∧
      (h * γ).1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 ∧
      (h * γ).1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) =
        Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) := by
  set v := γ.1 *ᵥ Sum.elim (Pi.single p 1) 0 with hv
  have hsv : ∀ j ∉ F, (v ∘ Sum.inl) j = 0 ∧ (v ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hv, mulVec_sumElim_single_zero,
      row_inr_of_fixes γ j (hγ j hj).1, row_inl_of_fixes γ j (hγ j hj).2]
    simp [J, one_apply, hpj]
  have hprim : Primitive (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr, hv]
    refine Primitive.mulVec (fun d hd => isUnit_of_dvd_one ?_) γ
    simpa using hd (Sum.inl p)
  have hadm : Admissible F p (v ∘ Sum.inl) (v ∘ Sum.inr) := by
    refine ⟨hsv, hprim, ?_, fun i hi => ?_, fun i => ?_⟩
    · have h0 := hγ2.emod_two (Sum.inl p) (Sum.inl p)
      simp only [↓reduceIte] at h0
      simp only [Function.comp_apply, hv, mulVec_sumElim_single_zero]
      omega
    · have h0 := hγ2.emod_two (Sum.inl i) (Sum.inl p)
      simp only [Sum.inl.injEq, hi, ↓reduceIte] at h0
      simp only [Function.comp_apply, hv, mulVec_sumElim_single_zero]
      omega
    · have h0 := hγ2.emod_two (Sum.inr i) (Sum.inl p)
      simp only [reduceCtorEq, ↓reduceIte] at h0
      simp only [Function.comp_apply, hv, mulVec_sumElim_single_zero]
      omega
  obtain ⟨h₁, hh₁, hF₁, hv₁⟩ := descent F p hp _ _ _ _ _ _ rfl rfl rfl rfl hadm
  rw [Sum.elim_comp_inl_inr] at hv₁
  set δ := h₁ * γ with hδ
  have hδ₁ : δ.1 *ᵥ Sum.elim (Pi.single p 1) 0 = Sum.elim (Pi.single p 1) 0 := by
    rw [hδ, MulMemClass.coe_mul, ← mulVec_mulVec, ← hv, hv₁]
  have hδF : FixesOutside F δ := hF₁.mul hγ
  have hδ2 : CongruentOne 2 δ.1 := by
    rw [hδ, MulMemClass.coe_mul]
    exact congruentOne_two_mul (levelTwoGenerated_congruentOne hh₁) hγ2
  set w := δ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1) with hw
  have hsw : ∀ j ∉ F, (w ∘ Sum.inl) j = 0 ∧ (w ∘ Sum.inr) j = 0 := by
    intro j hj
    have hpj : p ≠ j := fun h => hj (h ▸ hp)
    simp only [Function.comp_apply, hw, mulVec_sumElim_zero_single,
      row_inr_of_fixes δ j (hδF j hj).1, row_inl_of_fixes δ j (hδF j hj).2]
    simp [J, one_apply, hpj]
  have hwp : (w ∘ Sum.inr) p = 1 := by
    simp only [Function.comp_apply, hw, mulVec_sumElim_zero_single, row_inr_of_fixes δ p hδ₁]
    simp [J]
  have hwa : ∀ i, (w ∘ Sum.inl) i % 2 = 0 := fun i => by
    have h0 := hδ2.emod_two (Sum.inl i) (Sum.inr p)
    simp only [reduceCtorEq, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, mulVec_sumElim_zero_single]
    omega
  have hwc : ∀ i, i ≠ p → (w ∘ Sum.inr) i % 2 = 0 := fun i hi => by
    have h0 := hδ2.emod_two (Sum.inr i) (Sum.inr p)
    simp only [Sum.inr.injEq, hi, ↓reduceIte] at h0
    simp only [Function.comp_apply, hw, mulVec_sumElim_zero_single]
    omega
  obtain ⟨h₂, hh₂, hF₂, he₂, hf₂⟩ := exists_to_inr F p hp _ _ hsw hwp hwa hwc
  rw [Sum.elim_comp_inl_inr] at hf₂
  refine ⟨h₂ * h₁, mul_mem hh₂ hh₁, hF₂.mul hF₁, ?_, ?_⟩
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, hδ₁, he₂]
  · rw [mul_assoc, MulMemClass.coe_mul, ← mulVec_mulVec, ← hδ, ← hw, hf₂]

private lemma mem_of_fixesOutside (F : Finset (Fin g)) :
    ∀ γ : symplecticGroup (Fin g) ℤ, FixesOutside F γ → CongruentOne 2 γ.1 →
      γ ∈ levelTwoGenerated g := by
  induction F using Finset.induction_on with
  | empty =>
    intro γ hγ _
    have hγ1 : γ = 1 := by
      apply Subtype.ext
      ext x y
      rw [OneMemClass.coe_one]
      cases y with
      | inl j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).1 x
        rw [mulVec_sumElim_single_zero, sumElim_single_zero] at this
        rw [this]; simp [one_apply, Pi.single_apply]
      | inr j =>
        have := congrFun (hγ j (Finset.notMem_empty j)).2 x
        rw [mulVec_sumElim_zero_single, sumElim_zero_single] at this
        rw [this]; simp [one_apply, Pi.single_apply]
    rw [hγ1]; exact one_mem _
  | insert p F hp ih =>
    intro γ hγ hγ2
    obtain ⟨h, hh, hhF, h₁, h₂⟩ :=
      exists_fix_coordinate _ p (Finset.mem_insert_self p F) γ hγ hγ2
    have hF : FixesOutside F (h * γ) := by
      intro j hj
      by_cases hjp : j = p
      · subst hjp; exact ⟨h₁, h₂⟩
      · exact (hhF.mul hγ) j (by simp [hjp, hj])
    have hc : CongruentOne 2 (h * γ).1 := by
      rw [MulMemClass.coe_mul]
      exact congruentOne_two_mul (levelTwoGenerated_congruentOne hh) hγ2
    have hγ' : γ = h⁻¹ * (h * γ) := by group
    rw [hγ']
    exact mul_mem (inv_mem hh) (ih _ hF hc)

theorem levelTwoGenerators_holds : LevelTwoGenerators := by
  intro g γ hγ h2
  exact mem_closure_of_mem (γ := ⟨γ, hγ⟩)
    (mem_of_fixesOutside Finset.univ ⟨γ, hγ⟩
      (fun j hj => absurd (Finset.mem_univ j) hj) h2)

end AbcNumberFields.ThetaHeights
