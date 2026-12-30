import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact

theorem mass_le_mul_sum {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Heights.mass n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Heights.mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

theorem mass_nonneg {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) : 0 ≤ Heights.mass n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a j).2 (by positivity)) hκ

theorem Ctx.height_nonneg_and_le {A : Arith} {d : Degree A} {n : ℕ} (K : Ctx d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.hgt z a ∧ K.hgt z a ≤ B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.S.κ_nonneg
  unfold Ctx.hgt
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (mass_nonneg hκ _) (hz α).1, ?_⟩
  calc ∑ α, Heights.mass n K.S.κ (fun j => a (α, j)) * z α
      ≤ ∑ α, (n * K.S.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        Finset.sum_le_sum fun α _ => mul_le_mul (mass_le_mul_sum hκ _) (hz α).2 (hz α).1
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ) (Finset.sum_nonneg fun j _ => (a (α, j)).2))
    _ = B * (n * K.S.κ) * ∑ α, ∑ j, (a (α, j) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by rw [Fintype.sum_prod_type]

theorem hasKOfPreOf : HasKOfPreOf := by
  intro kits hPB hNP A d n S b C J t Q hpre
  have hN : (mkCtx S b J t Q).Nums := hNP S b C J t Q hpre
  obtain ⟨hyp494, -, hlt, htb, -⟩ := hPB S b C J t Q hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMono, _⟩ := kits.rep
  obtain ⟨_, hNE⟩ := kits.repNum
  intro σ _ _ Z z a hz hcard hsum
  have hQ : (1 : ℝ) ≤ Q := hN.one_le_Q
  have hQPositive : (0 : ℝ) < Q := hN.Q_pos
  have hpowpos : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hN.pow_pos'
  have hone : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hN.one_le_pow
  have hple : ∀ {i j : ℕ}, i ≤ j → (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.pow_le_pow
  have hmpl : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.mul_pow_le
  have hmdl : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hN.mul_div_le hx hij
  have hpmd : ∀ (x : ℝ) {a i j : ℕ}, j = i + a → (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hN.pow_mul_div x e
  have ht : (Q : ℝ) ^ 200 ≤ t := hpre.t_ge
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hJ1 : (1 : ℝ) ≤ J := hN.one_le_J
  have hJpos : (0 : ℝ) < J := by linarith
  have hL0 : (0 : ℝ) ≤ (S.lam : ℝ) := S.lam.2
  set L : ℝ := (S.lam : ℝ) with hLdef
  set s : ℝ := ∑ x, (a x : ℝ) with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have hsQ : s ≤ (Q : ℝ) ^ 28 := hsum
  have hQt : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hple hi).trans ht
  have hcardR : (Fintype.card σ : ℝ) ≤ (Q : ℝ) ^ 15 := by exact_mod_cast hcard
  have hcn : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := by
    calc (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
          mul_le_mul hcardR hN.n_le' (Nat.cast_nonneg n) (hpowpos 15).le
      _ = (Q : ℝ) ^ 16 := by ring
      _ ≤ t := hQt 16 (by norm_num)
      _ ≤ t ^ 7 := le_self_pow₀ ht1 (by norm_num)
  have hst : s ≤ t ^ 3 := hsQ.trans ((hQt 28 (by norm_num)).trans (le_self_pow₀ ht1 (by norm_num)))
  obtain ⟨y, hFin, hIL, -, hD, hRep⟩ :=
    hNE S b C J t Z z 0 a hpre.num hpre.big hz (Real.rpow_nonneg hJpos.le _) hcn hst
  have herr : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith) htpos (le_self_pow₀ ht1 (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ 2 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith [hone 28]) htpos (le_self_pow₀ ht1 (by norm_num))
    have h3 : 6 * (Q : ℝ) ^ 28 / t ≤ 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (hpowpos 200) ht
    have h4 : 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ (hpowpos 200) (hpowpos 60)]
      calc 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ 100 * (Q : ℝ) ^ 88 := by linarith [hpowpos 88]
        _ ≤ (Q : ℝ) ^ 200 := hmpl (by norm_num)
        _ = 1 * (Q : ℝ) ^ 200 := (one_mul _).symm
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ?_ hL0
          have : 4 * (Q : ℝ) ^ 28 / t + 2 * (Q : ℝ) ^ 28 / t = 6 * (Q : ℝ) ^ 28 / t := by ring
          linarith
      _ = L / (Q : ℝ) ^ 60 := by ring
  have htol : (100 : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      hyp494.trans ((le_self_pow₀ ht1 (by omega : b + 30 ≠ 0)).trans htb)
    have h2 : J ^ (1 / 10 : ℝ) ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hJpos]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hJpos.le _)
  have hzB : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.sizes_nonneg _ (hz α).1, (hpre.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := (mkCtx S b J t Q).height_nonneg_and_le z a hzB
  set X : ℝ := L ^ 2 * J with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hgX : (mkCtx S b J t Q).hgt z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hN.n_mul_kap_le
    calc (mkCtx S b J t Q).hgt z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) hsQ hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by rw [hXdef]; ring
      _ ≤ (Q : ℝ) ^ 29 * X := by linarith [mul_nonneg (hpowpos 29).le hX0]
  have hsqrt : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact ht)
  have hDext : d.D y ≤ (mkCtx S b J t Q).hgt z a + X / (Q : ℝ) ^ 60 := by
    have e1 : 3 / √t * (mkCtx S b J t Q).hgt z a ≤ 3 * (X / (Q : ℝ) ^ 71) := by
      calc 3 / √t * (mkCtx S b J t Q).hgt z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (hpowpos 100) hsqrt) hgX hg0 (by positivity)
        _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
        _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [hpmd X (by norm_num : 100 = 71 + 29)]
    have e2 : L ^ 2 * J / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left hX0 (hpowpos 71) ((hQt 71 (by norm_num)).trans (le_self_pow₀ ht1 (by norm_num)))
    have e3 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 := hmdl hX0 (by norm_num)
    have e4 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg hX0 (hpowpos 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * (mkCtx S b J t Q).hgt z a + L ^ 2 * J / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have hLt : L * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := hlt
    have ht29 : 1 ≤ t ^ 29 := one_le_pow₀ ht1
    have hLJ : L ≤ J ^ (1 / 10 : ℝ) := le_trans (le_mul_of_one_le_right hL0 ht29) hLt
    have h2Q : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := by
      calc 2 * (Q : ℝ) ^ 29 ≤ 100 * (Q : ℝ) ^ 29 := by linarith [hpowpos 29]
        _ ≤ (Q : ℝ) ^ 30 := hmpl (by norm_num)
        _ ≤ t := hQt 30 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ ht1 (by norm_num)
    have hsmall : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X := by
      calc X / (Q : ℝ) ^ 60 ≤ X := div_le_self hX0 (hone 60)
        _ ≤ (Q : ℝ) ^ 29 * X := le_mul_of_one_le_left hX0 (hone 29)
    calc d.D y ≤ (mkCtx S b J t Q).hgt z a + X / (Q : ℝ) ^ 60 := hDext
      _ ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith
      _ = (2 * (Q : ℝ) ^ 29 * L) * L * J := by rw [hXdef]; ring
      _ ≤ (L * t ^ 29) * L * J := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL0) hJpos.le
          nlinarith
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul hLt hLJ hL0 (Real.rpow_nonneg hJpos.le _)) hJpos.le
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add hJpos, ← Real.rpow_add_one hJpos.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have hD2 : d.D y ≤ J ^ 2 := by
    calc d.D y ≤ J ^ (5 / 4 : ℝ) := hD1
      _ ≤ J ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J ^ 2 := Real.rpow_two J
  have hρ : ⌊t ^ (b + 16)⌋₊ ≤ 1 * ⌊J ^ (1 / 10 : ℝ)⌋₊ := by
    rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ ht1 (by omega)).trans htb)
  refine ⟨y, ⟨hIL, hD1⟩, ⟨⟨hFin, hIL.mono hρ, ?_⟩, ?_⟩, ?_⟩
  · show d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul]
    exact hD2
  · have herr' : L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact herr
    refine hMono S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ hRep herr' ?_ ?_
    · show ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast htol
    · show J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · show d.D y ≤ (mkCtx S b J t Q).hgt z a + L / (Q : ℝ) ^ 60 * L * J
    have : L / (Q : ℝ) ^ 60 * L * J = X / (Q : ℝ) ^ 60 := by rw [hXdef]; ring
    rw [this]
    exact hDext

end AbcNumberFields.E.Scale
