import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone
open AbcFoundations.JetTheory.Double (node)

namespace TrackingOf

section Cone
variable {X : Type*} [MetricSpace X] [HCone X]

theorem nrm_le_add_dist (x y : X) : nrm x ≤ nrm y + dist x y := by
  unfold nrm
  linarith [dist_triangle x y 0]

variable [Hadamard X]

theorem dist_box_sq_le (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * ip h q + W ^ 2 * nrm q ^ 2 + 2 * W * ip q V := by
  have h₁ := coneInner_box_superadditive h (W • q) V
  rw [coneInner_smul_right] at h₁
  have h₂ := nrm_box_sq (W • q) V
  rw [nrm_smul, coneInner_smul_left, mul_pow] at h₂
  rw [dist_sq_eq, dist_sq_eq, h₂]
  linarith

theorem nrm_box_le (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : nrm x = ν) (hy : nrm y = ν) : nrm (x ⊞₂ y) ≤ 2 * ν := by
  have h₁ := nrm_box_sq x y
  have h₂ := (le_abs_self _).trans (abs_coneInner_le x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [nrm_nonneg (x ⊞₂ y)]

end Cone

theorem le_of_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem sizes {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K) (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧ 44 * K ≤ L * u := by
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 7 by norm_num)
  have h10 : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have hL3 : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have h17 : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have hL0 : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, hL3, hL3.trans (mul_le_mul_of_nonneg_left hu3 hL0)⟩

theorem inner_curve_label_lower_bound {u L K ν D μ S Iγ Iq nh : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (hνlo : L * u / 2 ≤ ν) (hνhi : ν ≤ L) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ Iγ) (hq : Iγ - Iq ≤ nh * (3 * u)) (hnh : nh ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ Iq := by
  set M := L * u with hMdef
  set δ := D / (ν - 1) with hδ
  have hν2 : 2 ≤ ν := by nlinarith
  have hνδ : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have hδ0 : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have hδM : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have hBk : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ Iγ := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have e3 : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left hBk (by linarith)
  have e4 : nh * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right hnh (by linarith)
  have e5 : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L := mul_le_mul_of_nonneg_left hνhi (by positivity)
  have e6 : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left hνhi (by positivity)
  have e7 : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have e8 : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [hMdef]; ring
  have e9 : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, hMdef]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← hνδ, hB]; ring
  nlinarith

theorem final_bound {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4)) 
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have hWu : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have hW0 : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine le_of_sq_le (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left hWu (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine le_of_sq_le (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem scale {p n j : ℕ} {t η l : ℝ} (hR : Room p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (halves t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (halves t : ℝ) ∧
    44 * (halves t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (halves t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ lineNorm η l j ∧ lineNorm η l j ≤ lo η l ∧ 0 ≤ lineDegree η l ∧
    lineDegree η l ≤ lo η l ^ 2 * wd η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ lineDegree η l ≤ 2 * (lo η l * t⁻¹) ^ 2 ∧
    wd η ≤ t⁻¹ ^ 2 ∧ halves t + 2 ≤ p := by
  have win : Double.WindowParameterBounds η l := Double.win hR.par.η0 hR.par.η4 (by linarith [hR.par.l2])
  have htpos : (0 : ℝ) < t := by linarith [hR.big]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ htpos.ne'
  have hK7 : t ^ 7 ≤ (halves t : ℝ) := Nat.le_ceil _
  have hK7' : (halves t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLl : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) win.lo_ge
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := sizes hR.big htu hK7 hK7' hLl
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.big]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ wd η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ wd η := win.wd_ge
  have hw1 : wd η ≤ t⁻¹ ^ 2 := by
    calc wd η ≤ η := win.wd_le
      _ = t⁻¹ ^ 2 := hR.width
  have hL0 : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have hs_lo : t⁻¹ / 2 ≤ √((2 * j + 1) * wd η) := Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have hs_hi : √((2 * j + 1) * wd η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hjt : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul hjt hw1 (by linarith) (by linarith)
    nlinarith
  have hνlo : lo η l * t⁻¹ / 2 ≤ lineNorm η l j := by
    have := mul_le_mul_of_nonneg_left hs_lo hL0
    rw [lineNorm]
    linarith
  have hνhi : lineNorm η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left hs_hi hL0
    rw [lineNorm]
    linarith
  have hD0 : 0 ≤ lineDegree η l := by
    have : 0 ≤ hi η l - lo η l := by unfold hi lo; nlinarith [hR.par.η0, hR.par.l2]
    exact mul_nonneg hL0 this
  have hDw : lineDegree η l ≤ lo η l ^ 2 * wd η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left win.len hL0
    have h₂ : η * wd η ≤ t⁻¹ ^ 4 := by
      have e : η * wd η = t⁻¹ ^ 2 * wd η := congrArg (· * wd η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [lineDegree]
    nlinarith
  have hD : lineDegree η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * wd η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have hKp : halves t + 2 ≤ p := by
    have h20 : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.big]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (halves t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, hL0, hνlo, hνhi, hD0, hDw, hD, hw1, hKp⟩

end TrackingOf

open TrackingOf in
theorem trackingOf : TrackingOf := by
  intro hT hH hTwo hLines hPairStatement p _ _ Wb n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, hL0, hνlo, hνhi, hD0, hDw, hD, hw1, hKp⟩ := scale hR hj
  have htpos : (0 : ℝ) < t := by linarith [hR.big]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := lineNorm η l j with hν
  have hν2 : 2 ≤ ν := by nlinarith
  set q := line S.T j E₁ E₂ with hq
  have fam := (hLines S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR hν2 fam
  have h3t : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := nrm_le_add_dist (q σ) (γ σ)
    rw [(fam σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (halves t + 2) → S.W.M.F := fun v => share v • q (node _ v) with ha
  have hmean : ∀ v, (a v).mean = 0 := fun v => by
    simp only [ha]
    rw [Fil.mean_smul, (fam _).2.1, mul_zero]
  have hterm : ∀ v : Fin (halves t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (node _ v)) := by
    intro v
    have hγv := hγ (node _ v)
    have hqv := (fam (node _ v)).1
    simp only [ha, share]
    split_ifs with hv
    · rw [one_smul, dist_comm]
      linarith [hγv.2.1]
    · have hh := hH (γ (node _ v)) (q (node _ v)) (3 / t) ν (by rw [dist_comm]; exact hγv.2.1) (by linarith)
        (by rw [hγv.1]; linarith)
      rw [hqv, hγv.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), h3t]
        nlinarith
      linarith
  have hsum : (2 + (halves t : ℝ) / 2) * ν - ((halves t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (node _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => hterm v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := hTwo a (ν / 2) σ hKp fun v hv => by
    simp only [ha, share, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [nrm_smul, (fam _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, share, node]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with hVdef
  obtain ⟨hPV, hdV⟩ := hPairStatement S σ hR.par hF hj hE
  have hnV : nrm V ≤ 2 * ν := nrm_box_le _ _ (by linarith) (fam 0).1 (fam (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = hZ p (node (halves t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have hnh : nrm h ≤ (2 + (halves t : ℝ) / 2) * ν := by
    have := nrm_le_add_dist h V
    linarith
  have hIq : ip h (γ σ) - ip h (q σ) ≤ nrm h * (3 * t⁻¹) :=
    (product_sub_product_le h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (h3t ▸ (hγ σ).2.1) (nrm_nonneg h))
  have htest := (hγ σ).2.2 a hmean
  rw [← hh] at htest
  have hip := inner_curve_label_lower_bound hu0 hu1 hK hM3 hM hνlo hνhi hD0 hD hμ hsum htest hIq hnh
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (halves t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (halves t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have hTW : total t = W + 2 := by rw [hW, total, add_comm]
  have hA := dist_box_sq_le h (q σ) V W
  rw [(fam σ).1, hPV, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((halves t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (halves t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((halves t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have e3 := mul_le_mul_of_nonneg_left hDw (show 0 ≤ (halves t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [hdV]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have hT0 : (0 : ℝ) < total t := by rw [hTW]; push_cast; positivity
  have hTc : ((total t : ℝ≥0) : ℝ) = 2 + (halves t : ℝ) / 2 := by rw [hTW]; push_cast; rw [hWr]; ring
  have hdist : dist h (total t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [hTW, ← smul_box_smul]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using dist_box (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((total t)⁻¹ • h) (q σ) = ((total t)⁻¹ : ℝ≥0) * dist h (total t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 hT0).ne' (q σ)]
        rw [HCone.dist_smul]
    _ ≤ ((total t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (unitErr t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, hTc, unitErr]
        exact final_bound htpos rfl hKu (by positivity) hL0 hA' hB

end AbcNumberFields.E.LiftsS
