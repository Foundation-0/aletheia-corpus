import AbcConjecture.NumberFields.Effective.Scale.FibresAtNodes

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact

theorem hasStepOfPreOf : HasStepOfPreOf := by
  intro kits preBounds numsOfPre A d n S b C J t Q pre
  have exD : Fiber.ExistsDatum := by
    have h := kits.fib; unfold Fiber.FiberLemmas at h; casesm* _ ∧ _; assumption
  have fibFin : Fiber.FibFin := by
    have h := kits.fib; unfold Fiber.FiberLemmas at h; casesm* _ ∧ _; assumption
  have stepFib : Fiber.StepFib := by
    have h := kits.fib; unfold Fiber.FiberLemmas at h; casesm* _ ∧ _; assumption
  have trkMono : TrackingMono := by
    have h := kits.rep; unfold RepresentativeLaws at h; casesm* _ ∧ _; assumption
  have repSmul : RepSmul := by
    have h := kits.rep; unfold RepresentativeLaws at h; casesm* _ ∧ _; assumption
  have mostMono : MostMono := by
    have h := kits.world; unfold SetupLemmas at h; casesm* _ ∧ _; assumption
  have mostOfSum : MostOfSum := by
    have h := kits.world; unfold SetupLemmas at h; casesm* _ ∧ _; assumption
  have numFib : Fiber.NumFib := kits.fibNum
  have hpb := preBounds S b C J t Q pre
  have hnums := numsOfPre S b C J t Q pre
  intro σ _ _ Z z α γ a y hc
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.Q_ge
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have ht4 : 4000 ≤ t := hpb.1
  have ht1 : 1 ≤ t := by linarith
  have hJ1 : 1 ≤ J := by linarith [pre.big.J_ge]
  have hlam : t ^ b ≤ (S.lam : ℝ) := by rw [pre.num.lam]; exact Nat.le_ceil _
  have h8P : 8 * (Q : ℝ) ^ 60 ≤ t :=
    calc 8 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 61 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ hQ1 (by norm_num)
      _ ≤ t := pre.t_ge
  have htb : t ≤ t ^ b := le_self_pow₀ ht1 (by have := pre.big.b_ge; omega)
  have hkt : ((Q ^ 122 : ℕ) : ℝ) ≤ t := by
    push_cast
    exact (pow_le_pow_right₀ hQ1 (by norm_num)).trans pre.t_ge
  have hk1 : (1 : ℝ) ≤ ((Q ^ 122 : ℕ) : ℝ) := by push_cast; exact one_le_pow₀ hQ1
  have hρ : ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have her : (mkCtx S b J t Q).er 60 = (S.lam : ℝ) / (Q : ℝ) ^ 60 := rfl
  have hkey : 2 + √(12 * ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) + 8) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 :=
    two_add_sqrt_le_div pre.big.b_ge (one_le_pow₀ hQ1) h8P hlam hρ (Nat.cast_nonneg _)
  have hrepErr : 1 + (S.lam : ℝ) * √((n : ℝ) / ((Q ^ 122 : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
    refine one_add_mul_sqrt_le_div (by positivity) (by linarith) (Nat.cast_nonneg _) ?_ (by linarith)
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast pre.n_le
    have e1 : (((Q : ℝ) ^ 60) ^ 2) = (Q : ℝ) ^ 120 := by rw [← pow_mul]
    have e2 : ((Q ^ 122 : ℕ) : ℝ) = (Q : ℝ) ^ 120 * (Q * Q) := by push_cast; ring
    rw [e1, e2]
    have h0 : 0 ≤ (Q : ℝ) ^ 120 := by positivity
    generalize (Q : ℝ) ^ 120 = X at h0 ⊢
    have : (n : ℝ) * 4 ≤ Q * Q := by nlinarith
    nlinarith

  have hy : A.Fin' y := hc.rp.1.1
  let N : Fin (Q ^ 122) → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hNneg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hNinj : Function.Injective N := fun v w hvw => by
    simp only [N] at hvw; exact Fin.ext (by omega)
  have hNle : ∀ v, |N v| ≤ ((Q ^ 122 : ℕ) : ℤ) := fun v => by
    have := v.isLt
    simp only [N]; rw [abs_le]; constructor <;> omega
  have hH1 : 1 ≤ Q ^ 122 := Nat.one_le_pow _ _ (by have := pre.Q_ge; omega)
  obtain ⟨F⟩ := exD Z z α γ y ⌊t ^ (b + 16)⌋₊ (Q ^ 122) (Q ^ 122) N 0 hc.conf hc.ne hNinj hNle hH1 hy hc.slim.1
  have hok : ∀ u : ℕ, F.IsAdmissibleFiberPoint ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by have := hNneg v; simp only [mul_one]; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    hc.sum.trans (((pow_le_pow_right₀ hQ1 (by norm_num : 28 ≤ 200)).trans pre.t_ge).trans
      (le_self_pow₀ ht1 (by norm_num)))
  have hk9 : 0 < Q ^ 122 ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 9 := ⟨hH1, hkt.trans (le_self_pow₀ ht1 (by norm_num))⟩
  have hH10 : ((Q ^ 122 : ℕ) : ℝ) ≤ t ^ 10 := hkt.trans (le_self_pow₀ ht1 (by norm_num))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    numFib F S b C J t a _ _ _ ((u : ℤ), 1) pre.num pre.big pre.n_pos hc.ne hc.conf.1 hy hc.rp.2 hsum hc.il hk9
      hH10 hρ hc.slim.2 (hok u) (ht_natCast_one_le hJ1 hu)
  have hπ' : 2 * 0 + 2 * ((Q ^ 122 : ℕ) : ℝ) * Real.exp (z γ - z α) ≤ 2 * J ^ (-1 / 2 : ℝ) := by
    have hx : z γ - z α ≤ -t ^ 2 := by
      have := hc.gap; change z γ + t ^ 2 ≤ z α at this; linarith
    have := mul_exp_le_rpow ht4 hJ1 hpb.2.2.2.2 hkt hx
    linarith
  refine ⟨fun u => F.fib ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  ·
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have hff := fibFin F S ((u : ℤ), 1) hy (hok u)
    refine ⟨⟨hff.1, HarderNarasimhan.IsIntegerLabel.mono hff.2.1 (le_trans hnums.nodes.2.1 (Nat.le_mul_of_pos_left _ (by norm_num))), ?_⟩, ?_⟩
    · change d.D _ ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast; nlinarith [sq_nonneg J]
    · have h1 := repSmul S _ a _ _ _ _ ((Q ^ 122 : ℕ) : ℝ≥0) hrep
      rw [smul_inv_smul₀ (by positivity)] at h1
      refine trkMono S _ _ _ _ _ _ _ _ _ h1 ?_ ?_ ?_
      · rw [NNReal.coe_natCast, her]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      · change ((98 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) - _
        simp only [Nat.cast_ofNat]; linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        have : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        push_cast; linarith

  ·
    obtain ⟨τ₀, hτ0, hτsum, hτstep⟩ := stepFib F S hy
      (le_trans (by have := pre.Q_ge; omega) (Nat.le_self_pow (by norm_num) Q)) hNneg
    have htot : F.tot S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simp [Real.exp_nonneg])).1
    have hmost := mostOfSum S τ₀ (J ^ (3 / 2 : ℝ)) 1 hτ0 one_pos fun s => (hτsum s).trans htot
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ J ^ 6 := by
      rw [div_one]
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 := le_trans (by linarith [pre.big.J_ge]) (le_self_pow₀ hJ1 (by norm_num))
      have e : J ^ 6 = J ^ 2 * J ^ 4 := by ring
      nlinarith [sq_nonneg J]
    have hX : nrm (F.fib (0, 1)).ctr ≤ ((Q ^ 122 * ⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) :=
      AbcPoint.norm_centering_le (fibFin F S (0, 1) hy (hok 0)).2.1
    rw [Nat.cast_mul] at hX
    have hXk : nrm (F.fib (0, 1)).ctr / ((Q ^ 122 : ℕ) : ℝ) ≤ ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith [mul_comm ((Q ^ 122 : ℕ) : ℝ) ((⌊t ^ (b + 16)⌋₊ : ℕ) : ℝ)]
    refine mostMono S _ _ _ _ hmost hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [HCone.zero_smul']
    · have hv : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        haveI := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := hτstep q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [hv, NNReal.coe_natCast] at hs
      refine hs.trans ?_
      rw [her]
      exact two_mul_add_sqrt_le (Nat.one_le_cast.2 hm) hk1 hXk (Nat.cast_nonneg _) (hτ0 q) hq hkey

end AbcNumberFields.E.Scale
