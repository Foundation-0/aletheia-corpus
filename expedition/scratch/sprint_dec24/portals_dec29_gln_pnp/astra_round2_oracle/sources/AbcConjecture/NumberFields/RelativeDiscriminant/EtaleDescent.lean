import AbcConjecture.NumberFields.RelativeDiscriminant.Descent
import AbcConjecture.NumberFields.Foundations.UniformReduction
import AbcConjecture.NumberFields.AllDegrees.ElementaryBounds.ThresholdLaws

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (ht normalizedLogRadical)

theorem lt_stepLog (d n L : ℕ) : L < stepLog d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem le_iterate_stepLog (d n : ℕ) : ∀ s L, L ≤ (fun L => stepLog d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := lt_stepLog d n L; omega : L ≤ stepLog d n L + d + 3).trans (le_iterate_stepLog d n s _)

theorem size_cut_le (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem locus_size_mono {σ : Type} {r g g' : ℕ} {𝓛 : Locus σ r} (hg : g ≤ g') (h : 𝓛.Size g) : 𝓛.Size g' :=
  ⟨h.1.trans hg, fun i => bounded_mono hg (h.2.1 i), fun i => bounded_mono hg (h.2.2 i)⟩

def freeLocus (d : ℕ) : Locus (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0

theorem freeLocus_size (d g : ℕ) : (freeLocus d).Size g :=
  ⟨by
    have : IsEmpty (freeLocus d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [freeLocus], by simp [freeLocus]⟩, fun i => i.elim0⟩

theorem freeLocus_isState {k : Type} [Field k] (d : ℕ) (c : (freeLocus d).γ → k) (a : Fin d → k) :
    IsState (freeLocus d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ hv _ => funext fun l => hv l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩

theorem height_freeLocus {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (freeLocus d).γ → k) : height c = 1 := by
  have : IsEmpty (freeLocus d).γ := (inferInstance : IsEmpty Empty)
  simp [height]

theorem ht_nonneg_of {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem two_mul_le_threshold (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem height_cut_le {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (hJ : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have D0 : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ D0]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) T0
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith

theorem descentOf : DescentOf := by
  intro hL hN hZ hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have sl1 : ∀ B : ℕ, 1 ≤ scaleLoss B k := fun B => ((hL k).2 B).1
  have slm : ∀ B B' : ℕ, B ≤ B' → scaleLoss B k ≤ scaleLoss B' k := fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := ht_nonneg_of x₀
  have Y0 : 0 ≤ normalizedLogRadical x₀ + logRootDisc F := add_nonneg (normalizedLogRadical_nonneg x₀) (logRootDisc_nonneg F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (normalizedLogRadical x₀ + logRootDisc F) := mul_nonneg (by positivity) Y0
  have S0 : 0 ≤ (relativeFactor d n : ℝ) * scaleLoss (relativeExp d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [sl1 (relativeExp d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (normalizedLogRadical x₀ + logRootDisc F) +
      relativeFactor d n * scaleLoss (relativeExp d n) k < ht x₀ := by
    simp only [scaleLoss, logRootDisc]; linarith
  have hX : ht x₀ / (n + 2) ≤ excess x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (normalizedLogRadical x₀ + logRootDisc F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [excess, div_le_iff₀ (by positivity)]
    linarith
  have claim : ∀ (s L : ℕ) (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.Size (2 ^ 2 ^ L) → IsState 𝓛 c (charCoeff k d x₀) →
      2 ^ 2 ^ (fun L => stepLog d n L + d + 3)^[s] L ≤ relativeExp d n →
      (factor d n s L : ℝ) * (height c + scaleLoss (relativeExp d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ hsz hst _ hJ
      have z := hZ d k d (2 ^ 2 ^ L) 𝓛 c (charCoeff k d x₀) le_rfl hsz hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ height c := by
        unfold height; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_of (c i); linarith
      have : (level d 3 (2 ^ 2 ^ L) : ℝ) * height c ≤
          (factor d n 0 L : ℝ) * (height c + scaleLoss (relativeExp d n) k) := by
        rw [factor]; exact mul_le_mul_of_nonneg_left (by linarith [sl1 (relativeExp d n)]) (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL hsz hst hE hJ
      have hl := lt_stepLog d n L
      have hit : (fun L => stepLog d n L + d + 3)^[s + 1] L =
          (fun L => stepLog d n L + d + 3)^[s] (stepLog d n L + d + 3) := Function.iterate_succ_apply _ s L
      have hkaE : 2 ^ 2 ^ stepLog d n L ≤ relativeExp d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := le_iterate_stepLog d n s (stepLog d n L + d + 3)
        rw [hit]; omega
      have hc0 : 0 ≤ height c := by
        unfold height; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => ht_nonneg_of (c i); linarith
      have A0 : 0 ≤ height c + scaleLoss (relativeExp d n) k := by linarith [sl1 (relativeExp d n)]
      rw [factor] at hJ
      have J1 : (((2 * (2 ^ 2 ^ stepLog d n L + 1) ^ d * factor d n s (stepLog d n L + d + 3) + 2) ^
          2 ^ 2 ^ stepLog d n L : ℕ) : ℝ) * (height c + scaleLoss (2 ^ 2 ^ stepLog d n L) k) ≤ ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [slm _ _ hkaE]) (Nat.cast_nonneg _)) hJ
      have rel := hS k F d n L (2 * (2 ^ 2 ^ stepLog d n L + 1) ^ d * factor d n s (stepLog d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 hsz hst (by omega) hL hX J1
      have ka2 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ stepLog d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨𝓛', c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ stepLog d n L) 𝓛 c (charCoeff k d x₀) _
        (locus_size_mono ka2 hsz) hst rel
      have T2 := two_mul_le_threshold (factor d n s (stepLog d n L + d + 3)) (2 ^ 2 ^ stepLog d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((factor d n s (stepLog d n L + d + 3) : ℝ) * (height c + scaleLoss (relativeExp d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ A0) hJ
        exact_mod_cast T2
      refine ih (stepLog d n L + d + 3) 𝓛' c' (by omega) (by omega)
        (locus_size_mono (size_cut_le _ _) sz') st' (hit ▸ hE) (height_cut_le H0 hh' hJ2)
  refine claim d (d + n + 2) (freeLocus d) (fun i => Empty.elim i) rfl le_rfl (freeLocus_size _ _) (freeLocus_isState _ _ _)
    le_rfl ?_
  rw [height_freeLocus]
  have hF : (relativeFactor d n : ℝ) = 2 * factor d n d (d + n + 2) := by rw [relativeFactor]; push_cast; ring
  have f0 : (0 : ℝ) ≤ factor d n d (d + n + 2) := Nat.cast_nonneg _
  have := sl1 (relativeExp d n)
  calc (factor d n d (d + n + 2) : ℝ) * (1 + scaleLoss (relativeExp d n) k)
      ≤ factor d n d (d + n + 2) * (2 * scaleLoss (relativeExp d n) k) := mul_le_mul_of_nonneg_left (by linarith) f0
    _ = relativeFactor d n * scaleLoss (relativeExp d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end AbcNumberFields.Relative
