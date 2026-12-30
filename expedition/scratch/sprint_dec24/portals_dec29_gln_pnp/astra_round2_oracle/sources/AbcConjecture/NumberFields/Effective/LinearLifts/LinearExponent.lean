import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.WittJets
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope eventually_adm T_num)
open AbcNumberFields.E.LiftsP (FromLevels exists_jets_fromLevels)

namespace LinearLiftsOf

theorem depth_le {J t : ℝ} {n k : ℕ} (hJ : 1 ≤ J) (hk : k ≤ n) (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg hJ]) hk) (by norm_num)).trans h

theorem sqrt_le {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem error_le {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * unitErr t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * unitErr t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold unitErr; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem height_le {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [sqrt_le ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end LinearLiftsOf

open LinearLiftsOf in
theorem liftsAt_of_jets (sizes : AllSizes) {A : Arith} (d : Degree A) (h : d.HeightLaws 2000) (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), Jets (p := p) (A.res p) n η Λ → Prop}
    (jets : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 → (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : Jets (p := p) (A.res p) n η Λ, (𝒥.CurveNorms ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S : Site (p := p) (A.res p) n l η,
        LiftsP.FromLevels S ∧ ∀ (j : Fin n) E, Unif E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.inc (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t) (hJ : t ^ (linearOrder n * 530) ≤ J)
    (hdep : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : LiftsT.LiftsAt d Q n 10 2 (linearOrder n) (linearOrder n * 530) J t := by
  have hb : 1 ≤ linearOrder n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ linearOrder n - 1 ∧
      mW 2000 n + 4 ≤ linearOrder n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ linearOrder n * 530 := by
    unfold linearOrder; omega
  have m₁ : n ≤ mW 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ mW 2000 n := le_max_right _ _
  have m₃ : 10 ≤ mW 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : LiftLevelAtScale := ⟨mW 2000 n, linearOrder n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : LiftsT.Bd (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : LiftsT.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : LiftsT.Bd (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := eventually_adm.1 ((AbcNumberFields.LiftsT.ev_Del n (C₀ := 10) (by omega)).and (AbcNumberFields.LiftsT.ev_pos.and
    (AbcNumberFields.LiftsT.ev_J 2 1 (T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)))))
  have seven : (7 : ℝ) ≤ t := (T_num (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hJ7 : (7 : ℝ) ≤ J :=
    seven.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hJ)
  have hlog : Real.log J ≤ t := by
    have := depth_le (k := 1) (by linarith) hn hdep
    linarith [sqrt_le (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ linearOrder n / 2 ≤ l → l ≤ t ^ linearOrder n → LiftLevelAtScale.IsScaleAtFixedLevel ⟨J, l⟩ := fun l hl hl' => by
    have hpow : t ^ (linearOrder n - 1) ≤ l :=
      calc t ^ (linearOrder n - 1) = t ^ (linearOrder n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (linearOrder n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ linearOrder n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, hpow, ?_, hlog⟩
    calc l ^ 530 ≤ (t ^ linearOrder n) ^ 530 := pow_le_pow_left₀ (le_trans (by positivity) hpow) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, tt s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have hη' : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    jets p _ Λ hη hη' (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJ7.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hsz => ?_⟩
  have hok := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.Del ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (linearOrder n * 530 : ℕ) := by exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := depth_le (k := (j : ℕ) + 1) (by linarith) hj hdep
  have adm : LiftsP.Admissible n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, hok⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩) (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) hdep ((j : ℕ) + 1) hj z hz₀ hz' L hsz
  have herr := error_le (show 1 ≤ t by linarith) hdj
  obtain ⟨bad, hbad, hgood⟩ := hl.mono (ς' := er ⟨J, l⟩ 5) (e' := er ⟨J, l⟩ 5) herr herr
  refine ⟨y, bad, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hbad, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := height_le (b := linearOrder n) (show 1 ≤ t by linarith) hdj (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [AbcNumberFields.LiftsT.slope, AbcNumberFields.LiftsT.eta, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hdep' : DependsOn (fun ω => E ω ≠ rs _ L ω) (I : Set Name) := fun ω ω' hω => by
      simp only [rs, dependsOn_iff_on.2 hI hω, dependsOn_iff_on.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (prob_eq_probOn hdep').trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [AbcNumberFields.LiftsT.er, e_t]; linarith)

theorem linearLiftsOf : LinearLiftsOf := fun sizes A d h n J t =>
  liftsAt_of_jets @sizes d h n J t fun p η Λ => exists_jets_fromLevels (p := p) (A.res p) n η Λ

end AbcNumberFields.E.LiftsS
