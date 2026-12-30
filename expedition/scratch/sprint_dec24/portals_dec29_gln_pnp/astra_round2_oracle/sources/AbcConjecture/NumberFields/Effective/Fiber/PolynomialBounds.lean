import AbcConjecture.NumberFields.Effective.Fiber.Defs
import AbcConjecture.NumberFields.Effective.ScaleStructure.LevelDefs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Fiber.FiberCurveBound.NumAux2
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Fiber

theorem rpow_twentieth {J : ℝ} (hJ : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJ]; congr 1; ring

theorem isRep_mono {A : Arith} {d : Degree A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (S : Lev d n)
    {Z : σ → IVar} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : IsRep S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : IsRep S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP hPB E hE => (hq P hP hPB E hE).trans he⟩

theorem core {A : Arith} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IVar} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : Degree A} {n : ℕ} (S : Lev d n) (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : Num S b J t) (hB : Big n b C S.c₀ J t) (hX0 : 0 ≤ X) (hXt : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (hk0 : 0 < k) (hkX : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (hts : ht s ≤ J ^ (3 / 2 : ℝ))
    (hmass : mass n S.κ (fun j => a (α, j)) - mass n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.fib s) ≤ F.tot S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      IsRep S (variableShear Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fib s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k + √(2 * (mass n S.κ (fun j => a (α, j)) - mass n S.κ (fun j => a (γ, j))
          + S.eCB k (∑ x, (a x : ℝ))) / k)) (p - π') (m + 4 * (k * ρ) * F.tot S / S.η + 2 * (k + 1) * T)) :
    F.tot S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.fib s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      IsRep S (variableShear Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fib s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5) := by
  have hJ20 : (20 : ℝ) ≤ J := hB.J_ge
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  have ht20 : (20 : ℝ) ≤ t := by
    have h1 := hB.t_ge.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have ht0 : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with hu_def
  have hu0 : 0 ≤ u := Real.rpow_nonneg hJ0 _
  have hpow : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => rpow_twentieth hJ0 j
  have hJu : J = u ^ 20 := by rw [← hpow 20]; norm_num
  have h54 : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← hpow 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← hpow 30]; norm_num
  have h110 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← hpow 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [hJu]; ring
  have hJ5 : J ^ 5 = u ^ 100 := by rw [hJu]; ring
  have hJ10 : J ^ 10 = u ^ 200 := by rw [hJu]; ring
  have norms_le_uniformBound : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← hJu]; exact hB.pow_b
  have htb : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := norms_le_uniformBound
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.b_ge
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1 (by omega)
        _ ≤ u ^ 20 := norms_le_uniformBound
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have htt : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ ht1 hj).trans htu
  have hu20 : (20 : ℝ) ≤ u := by
    have := htt 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have huu : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have hXp : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ hX0 hXt j
  have hk0' : (0 : ℝ) ≤ k := k.cast_nonneg
  have hρ0 : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have hH0 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := hkX.trans ((hXp 9).trans (htt 9 (by norm_num)))
  have hHu : (H : ℝ) ≤ u := hH.trans ((hXp 10).trans (htt 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((hXp 3).trans (htt 3 (by norm_num)))
  have hkρ : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (hkX.trans (hXp 9)) (hρ.trans (hXp (b + 16))) hρ0 (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1 (by omega)
      _ ≤ u ^ 2 := htb
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have hlg0 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) hlg0)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤ u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact htt 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have hkD : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans h54.le) hk0'
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have htot' : F.tot S ≤ u ^ 30 := by
    unfold Datum.tot
    have a1 := huu 26 29 (by norm_num)
    have a2 := huu 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have htot : F.tot S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ htot'
  have hts' : ht s ≤ u ^ 30 := h32 ▸ hts
  have exists_place_above₆ : d.D (F.fib s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 := mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := huu 30 39 (by norm_num)
    have a2 := huu 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hkρ' : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [h110]; push_cast; exact hkρ
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right hu20 hu0
    have h2 := huu 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have hpm : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← hJ10]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨htot, exists_place_above₆, hkρ', isRep_mono S hR ?_ ?_⟩
  ·
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk0
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, hJu, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := huu 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ hkpos]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, hk1]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.kap
    obtain ⟨-, hcb⟩ := hN.eCB k (∑ x, (a x : ℝ)) (hku.trans (by rw [hJu]; simpa using huu 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg) (hau.trans (by rw [hJu]; simpa using huu 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hnL : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg hn0 hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [ht20]
    have hc2 : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hκκ'.trans hκ') hn0
    have hμ : 2 * (mass n S.κ (fun j => a (α, j)) - mass n S.κ (fun j => a (γ, j)) + S.eCB k (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [hmass, hcb, hc1, hc2, hnL]
    have hsq : √(2 * (mass n S.κ (fun j => a (α, j)) - mass n S.κ (fun j => a (γ, j))
          + S.eCB k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [hJ5]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, hJu, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.tot S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.tot S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have hlog : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := huu 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', hlog, hHu]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := huu 72 99 (by norm_num)
    have a2 := huu 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [hu20]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]

end AbcNumberFields.E.Fiber.FiberCurveBound.NumAux2
