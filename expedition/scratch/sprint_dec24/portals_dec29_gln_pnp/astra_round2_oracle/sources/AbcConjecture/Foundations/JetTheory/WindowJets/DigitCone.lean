module

public import AbcConjecture.Foundations.JetTheory.WindowJets.Defs
public import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.WindowJets
open HCone
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def lowDigitProfile (η l : ℝ) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
def complementProfile (η : ℝ) (Λ : Finset ℝ) : ℝ → ℝ≥0 := 1 - ∑ l ∈ Λ, windowIndicator η l

theorem isBoundedBorelProfile_zero : IsBoundedBorelProfile p 0 := IsBoundedBorelProfile.const 0
theorem isBoundedBorelProfile_one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
theorem isBoundedBorelProfile_sum {ι : Type} {s : Finset ι} {γ : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, IsBoundedBorelProfile p (γ i)) :
    IsBoundedBorelProfile p (∑ i ∈ s, γ i) := Finset.sum_induction γ _ (fun _ _ => IsBoundedBorelProfile.add) isBoundedBorelProfile_zero h
theorem isBoundedBorelProfile_low (l : ℝ) (j i : ℕ) : IsBoundedBorelProfile p (lowDigitProfile η l j i) := by
  unfold lowDigitProfile
  split_ifs
  exacts [isBoundedBorelProfile_windowIndicator η l, isBoundedBorelProfile_zero]
theorem isBoundedBorelProfile_rest : IsBoundedBorelProfile p (complementProfile η Λ) :=
  isBoundedBorelProfile_one.sub (isBoundedBorelProfile_sum (p := p) fun l _ => isBoundedBorelProfile_windowIndicator η l).1

theorem windowIndicator_mul_self (l μ : ℝ) : windowIndicator η l μ * windowIndicator η l μ = windowIndicator η l μ := by
  by_cases hμ : μ ∈ win η l <;> simp [windowIndicator, hμ]
theorem windowIndicator_mul_complementProfile {l : ℝ} (hl : l ∈ Λ) (μ : ℝ) : windowIndicator η l μ * complementProfile η Λ μ = 0 := by
  by_cases hμ : μ ∈ win η l
  · have : windowIndicator η l μ ≤ ∑ l ∈ Λ, windowIndicator η l μ :=
      Finset.single_le_sum (f := (windowIndicator η · μ)) (fun _ _ => zero_le) hl
    rw [windowIndicator, Set.indicator_of_mem hμ, Pi.one_apply] at this
    rw [complementProfile, Pi.sub_apply, Finset.sum_apply, Pi.one_apply, tsub_eq_zero_of_le this, mul_zero]
  · rw [windowIndicator, Set.indicator_of_notMem hμ, zero_mul]

section Disjoint
variable (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi η l ≤ lo η l')
include hd
theorem eq_of_mem_window_of_mem_window {l l' μ : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (hμ : μ ∈ win η l) (hμ' : μ ∈ win η l') : l = l' := by
  rcases lt_trichotomy l l' with h | h | h
  exacts [absurd ((hμ.2.trans_le (hd l hl l' hl' h)).trans hμ'.1) (lt_irrefl μ), h,
    absurd ((hμ'.2.trans_le (hd l' hl' l hl h)).trans hμ.1) (lt_irrefl μ)]
theorem windowIndicator_mul_of_ne {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ) (e : l ≠ l') (μ : ℝ) : windowIndicator η l μ * windowIndicator η l' μ = 0 := by
  by_cases hμ : μ ∈ win η l
  · rw [windowIndicator, windowIndicator, Set.indicator_of_notMem fun hμ' => e (eq_of_mem_window_of_mem_window hd hl hl' hμ hμ'), mul_zero]
  · rw [windowIndicator, Set.indicator_of_notMem hμ, zero_mul]
theorem sum_add_rest : ∑ l ∈ Λ, windowIndicator η l + complementProfile η Λ = 1 := by
  funext μ
  rw [complementProfile, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine add_tsub_cancel_of_le ?_
  by_cases hμ : ∃ l ∈ Λ, μ ∈ win η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [Finset.sum_eq_single_of_mem (f := (windowIndicator η · μ)) l hl fun l' hl' e =>
      Set.indicator_of_notMem (fun hμ' => e (eq_of_mem_window_of_mem_window hd hl' hl hμ' hμ)) _]
    exact (Set.indicator_of_mem hμ _).le
  · rw [Finset.sum_eq_zero (f := (windowIndicator η · μ)) fun l hl =>
      Set.indicator_of_notMem (fun hμ' => hμ ⟨l, hl, hμ'⟩) _]
    exact zero_le
end Disjoint

theorem unif_digits {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod (p ^ n)}
    (hE : Unif fun ω α => E α ω) : Unif fun ω (q : σ × Fin n) => dig p q.2 (E q.1 ω) :=
  hE.comp (balanced_equiv ((Equiv.piCongrRight fun _ => Equiv.ofBijective _ (bijective_digits (p := p) n)).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))

variable (D) in
def digitCone (E : NameSampleSpace → ZMod (p ^ n)) : Set W.M.F := {y | ∃ γ, (∀ i, IsBoundedBorelProfile p (γ i)) ∧ y = digitSum D n γ E}

theorem crest_eq : ComplementaryDigitBandSum D n η Λ = digitSum D n fun _ => complementProfile η Λ := rfl
theorem digitSum_congr {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i < n, γ i = γ' i) (E : NameSampleSpace → ZMod (p ^ n)) :
    digitSum D n γ E = digitSum D n γ' E := finsetBoxSum_congr₃ fun i hi => by rw [h i (Finset.mem_range.1 hi)]

variable [W.IsDense] {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E)
include hE
theorem digitSum_smul {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, IsBoundedBorelProfile p (γ i)) (c : ℝ≥0) :
    digitSum D n (c • γ) E = c • digitSum D n γ E := (digitSum_add h h c hE).2.1
theorem digitSum_zero₂ : digitSum D n 0 E = 0 := by
  simpa using digitSum_smul (D := D) hE (γ := 0) (fun _ => isBoundedBorelProfile_zero) 0

theorem flat_digitCone : FlatCone (digitCone D E) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun i : Fin n => dig p i ∘ E)
    (hE.comp (balanced_equiv (Equiv.ofBijective _ (bijective_digits (p := p) n))))
  refine flat.subcone ⟨⟨0, fun _ => isBoundedBorelProfile_zero, (digitSum_zero₂ hE).symm⟩, ?_, ?_⟩ ?_
  · rintro c _ ⟨γ, hγ, rfl⟩
    exact ⟨c • γ, fun i => (hγ i).smul c, (digitSum_smul hE hγ c).symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    exact ⟨γ + γ', fun i => (hγ i).add (hγ' i), (digitSum_add hγ hγ' 1 hE).1.symm⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact flat.finsetBoxSum_mem fun i hi => mem _ ⟨i, Finset.mem_range.1 hi⟩ (hγ i)

theorem finsetBoxSum_digitSum {ι : Type} (s : Finset ι) {γ : ι → ℕ → ℝ → ℝ≥0} (h : ∀ q i, IsBoundedBorelProfile p (γ q i)) :
    finsetBoxSum s (fun q => digitSum D n (γ q) E) = digitSum D n (∑ q ∈ s, γ q) E := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [finsetBoxSum_empty₃, Finset.sum_empty, digitSum_zero₂ hE]
  | insert a s ha ih =>
    rw [finsetBoxSum_insert (flat_digitCone hE) ha fun q _ => ⟨γ q, h q, rfl⟩, ih, Finset.sum_insert ha,
      (digitSum_add (h a) (fun i => Finset.sum_apply i s γ ▸ isBoundedBorelProfile_sum fun q _ => h q i) 1 hE).1]

theorem inner_lowDigitSum {l : ℝ} {j : ℕ} (hj : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) :
    ip (digitSum D n (lowDigitProfile η l j) E) (digitSum D n γ E) =
      ∑ i ∈ Finset.range j, ∫ μ, ((windowIndicator η l μ * γ i μ : ℝ≥0) : ℝ) ∂D.m := by
  rw [(digitSum_add (isBoundedBorelProfile_low l j) hγ 1 hE).2.2, ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by
    simp [lowDigitProfile, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by simp [lowDigitProfile, Finset.mem_range.1 hi]

omit hE in
theorem integral_windowIndicator {l : ℝ} (h : Par p η l) : ∫ μ, (windowIndicator η l μ : ℝ) ∂D.m = wd η := by
  rw [D.m_log (le_trans (by norm_num) h.p7), h.integral_windowIndicator_moments.1]

theorem inner_lowDigitSum_varFiltration {l : ℝ} (h : Par p η l) {j : ℕ} (hj : j ≤ n) :
    ip (digitSum D n (lowDigitProfile η l j) E) (FZ W E) = j * wd η := by
  rw [← digitSum_one (D := D) hE, inner_lowDigitSum hE hj fun _ => isBoundedBorelProfile_one]
  simp [integral_windowIndicator h]
theorem inner_digitSum_lowDigitProfile {l : ℝ} (h : Par p η l) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    ip (digitSum D n (lowDigitProfile η l j) E) (digitSum D n (lowDigitProfile η l j') E) = j * wd η := by
  rw [inner_lowDigitSum hE (hj.trans hj') (isBoundedBorelProfile_low l j'), Finset.sum_congr rfl fun i hi => by
    rw [lowDigitProfile, ite_eq_left ((Finset.mem_range.1 hi).trans_le hj)]]
  simp only [windowIndicator_mul_self, integral_windowIndicator h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem inner_lowDigitSum_complementaryDigitBandSum {l : ℝ} (hl : l ∈ Λ) {j : ℕ} (hj : j ≤ n) :
    ip (digitSum D n (lowDigitProfile η l j) E) (ComplementaryDigitBandSum D n η Λ E) = 0 := by
  rw [crest_eq, inner_lowDigitSum hE hj fun _ => isBoundedBorelProfile_rest]
  simp [windowIndicator_mul_complementProfile hl]
theorem inner_lowDigitSum_lowDigitSum_of_ne (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi η l ≤ lo η l') {l l' : ℝ} (hl : l ∈ Λ) (hl' : l' ∈ Λ)
    (e : l ≠ l') {j : ℕ} (hj : j ≤ n) (j' : ℕ) :
    ip (digitSum D n (lowDigitProfile η l j) E) (digitSum D n (lowDigitProfile η l' j') E) = 0 := by
  rw [inner_lowDigitSum hE hj (isBoundedBorelProfile_low l' j')]
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold lowDigitProfile
  split_ifs <;> simp [windowIndicator_mul_of_ne hd hl hl' e]

theorem low_box_rest (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi η l ≤ lo η l') :
    finsetBoxSum Finset.univ (fun l : Λ => digitSum D n (lowDigitProfile η l n) E) ⊞₂ ComplementaryDigitBandSum D n η Λ E = FZ W E := by
  rw [finsetBoxSum_digitSum hE _ fun (l : Λ) => isBoundedBorelProfile_low l n, crest_eq, ← (digitSum_add (fun i => Finset.sum_apply i _
    (fun l : Λ => lowDigitProfile η l n) ▸ isBoundedBorelProfile_sum fun l _ => isBoundedBorelProfile_low l n i) (fun _ => isBoundedBorelProfile_rest) 1 hE).1,
    ← digitSum_one (D := D) hE]
  refine digitSum_congr (fun i hi => ?_) E
  rw [Pi.add_apply, Finset.sum_apply, ← sum_add_rest hd, ← Finset.sum_coe_sort Λ]
  simp only [lowDigitProfile, ite_eq_left hi]

end AbcFoundations.JetTheory.WindowJets
