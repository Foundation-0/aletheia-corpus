import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂)

variable {A : Host} {n : ℕ}

private theorem isRep_of_le (hMostTorsionFarFromZeros : PairCountingLaws) (hMove : RepresentativeMoveLaws) (S : Window A n) {𝒜 σ : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → IVar} {w : σ → 𝒜 → A.O}
    {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e p m e' p' m' : ℝ} (h : S.IsRep Z w a y e p m)
    (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') : S.IsRep Z w a y e' p' m' := by
  classical
  exact (hMostTorsionFarFromZeros S).mono h hm fun P hP hR =>
    (hMove S P Z w a y e p hP hR).near y e' p' (by simpa using he) hp

private theorem obj_of_le {R : ℕ} {D D' : ℝ} {y : A.M.F} (h : A.Obj R D y) (hD : D ≤ D') :
    A.Obj R D' y :=
  ⟨h.1, h.2.1, h.2.2.trans hD⟩

private theorem steps_err_le {q u l c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hl : 0 ≤ l)
    (hc : c ≤ u) : c * (l / u ^ 5) ≤ l / q ^ 90 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hu0 : 0 < u := one_pos.trans_le hu1
  have hqu : q ^ 90 ≤ u ^ 4 :=
    ((pow_le_pow_right₀ hq (by norm_num)).trans hu).trans (le_self_pow₀ hu1 (by norm_num))
  calc c * (l / u ^ 5) ≤ u * (l / u ^ 5) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = l / u ^ 4 := by field_simp
    _ ≤ l / q ^ 90 := div_le_div_of_nonneg_left hl (by positivity) hqu

private theorem steps_lost_le {q u J c : ℝ} (hq : 1 ≤ q) (hu : q ^ 100 ≤ u) (hJ : u ^ 36 ≤ J)
    (hc : c ≤ u) : c * J ^ (11 / 2 : ℝ) ≤ J ^ 6 / q ^ 20 := by
  have hu1 : 1 ≤ u := (one_le_pow₀ hq).trans hu
  have hJ0 : 0 < J := (one_le_pow₀ hu1).trans_lt' one_pos |>.trans_le hJ
  have hs : u * q ^ 20 ≤ J ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc u * q ^ 20 ≤ u * u :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq (by norm_num)).trans hu) (by linarith)
      _ ≤ √J := by
          refine Real.le_sqrt_of_sq_le ?_
          calc (u * u) ^ 2 = u ^ 4 := by ring
            _ ≤ u ^ 36 := pow_le_pow_right₀ hu1 (by norm_num)
            _ ≤ J := hJ
  rw [le_div_iff₀ (by positivity)]
  calc c * J ^ (11 / 2 : ℝ) * q ^ 20 ≤ u * J ^ (11 / 2 : ℝ) * q ^ 20 := by gcongr
    _ = u * q ^ 20 * J ^ (11 / 2 : ℝ) := by ring
    _ ≤ J ^ (1 / 2 : ℝ) * J ^ (11 / 2 : ℝ) := by gcongr
    _ = J ^ 6 := by
      rw [← Real.rpow_add hJ0, show (1 / 2 : ℝ) + 11 / 2 = ((6 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]

private theorem pow_le_of_chain {u t l J : ℝ} (hu : 1 ≤ u) (ht : u ^ 60 ≤ t) (hl : t ^ 20 ≤ l)
    (hJ : l * t ^ 29 ≤ J ^ (1 / 10 : ℝ)) (hJ0 : 0 ≤ J) : t ^ 49 ≤ J := by
  have ht1 : 1 ≤ t := (one_le_pow₀ hu).trans ht
  have h49 : t ^ 49 ≤ J ^ (1 / 10 : ℝ) :=
    calc t ^ 49 = t ^ 20 * t ^ 29 := by ring
      _ ≤ l * t ^ 29 := by gcongr
      _ ≤ J ^ (1 / 10 : ℝ) := hJ
  have hJ1 : 1 ≤ J := by
    by_contra hlt
    have : J ^ (1 / 10 : ℝ) < 1 := Real.rpow_lt_one hJ0 (not_le.1 hlt) (by norm_num)
    linarith [one_le_pow₀ (n := 49) ht1]
  calc t ^ 49 ≤ J ^ (1 / 10 : ℝ) := h49
    _ ≤ J ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    _ = J := Real.rpow_one J

private theorem steps_count_le {Q V U n p r j : ℕ} (hq : 100 ≤ Q) (hj : j + 1 ≤ n) (hn : n ≤ Q)
    (hU : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U) :
    (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95 ≤ U := by
  have hP1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hn1 : 1 ≤ n := by omega
  have h7 : 6 * n * (p + 1) ^ n + 1 ≤ 7 * n * (p + 1) ^ n := by
    nlinarith [Nat.mul_le_mul hn1 hP1]
  have hQ : 210 * Q ^ 3 * Q ^ 95 ≤ Q ^ 100 :=
    calc 210 * Q ^ 3 * Q ^ 95 = 210 * Q ^ 98 := by ring
      _ ≤ Q ^ 2 * Q ^ 98 := by gcongr; nlinarith
      _ = Q ^ 100 := by ring
  calc (j + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (r + 1) ^ n) * V * Q ^ 95
      ≤ n * (30 * n * (7 * n * (p + 1) ^ n) * (r + 1) ^ n) * V * Q ^ 95 := by gcongr
    _ = 210 * n ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by ring
    _ ≤ 210 * Q ^ 3 * Q ^ 95 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ ≤ Q ^ 100 * (V * ((p + 1) ^ n * (r + 1) ^ n)) := by gcongr
    _ = Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := by ring
    _ ≤ U := hU

private theorem descent_height_le {q u v l J κ c X a z : ℝ} (hq : 100 ≤ q) (hu : 1 ≤ u)
    (hc : c * v * q ^ 95 ≤ u) (hc0 : 0 ≤ c) (hv : 0 ≤ v) (hJ : 0 ≤ J) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ 2 / 5 * l ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ q) (hX : X * q ^ 95 ≤ 3 * J) :
    κ * (a * (z + X)) + c * (l ^ 2 * (v * J) / u) + c * (l ^ 2 * (v * J) / u ^ 3) ≤
      a * κ * z + l / q ^ 90 * l * J := by
  have hq0 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have hXb : X ≤ 3 * J / q ^ 95 := by rw [le_div_iff₀ (by positivity)]; exact hX
  have h1 : κ * (a * X) ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) :=
    calc κ * (a * X) ≤ κ * (a * (3 * J / q ^ 95)) := by gcongr
      _ ≤ 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) := by gcongr
  have h3 : c * (l ^ 2 * (v * J) / u ^ 3) ≤ c * (l ^ 2 * (v * J) / u) := by
    gcongr
    exact le_self_pow₀ hu (by norm_num)
  have h2 : c * (l ^ 2 * (v * J) / u) ≤ l ^ 2 * J / q ^ 95 := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 (by positivity)]
    calc c * (l ^ 2 * (v * J)) * q ^ 95 = c * v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hc hw
      _ = l ^ 2 * J * u := by ring
  have hq5 : 6 / 5 * q + 2 ≤ q ^ 5 := by
    have : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have e1 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) =
      l ^ 2 * J * (6 / 5 * q + 2) / q ^ 95 := by field_simp; ring
  have e2 : l / q ^ 90 * l * J = l ^ 2 * J * q ^ 5 / q ^ 95 := by field_simp
  have h4 : 2 / 5 * l ^ 2 * (q * (3 * J / q ^ 95)) + 2 * (l ^ 2 * J / q ^ 95) ≤
      l / q ^ 90 * l * J := by
    rw [e1, e2]; gcongr
  nlinarith

private theorem one_step_le {q u v l J a : ℝ} (hq : 1 ≤ q) (hu : 1 ≤ u) (hv : v * q ^ 95 ≤ u)
    (hv0 : 0 ≤ v) (hJ : 0 ≤ J) (ha : 0 ≤ a) :
    0 + ((1 : ℕ) : ℝ) * (l ^ 2 * (v * J) / u ^ 3) ≤ a + l / q ^ 90 * l * J := by
  have hq0 : 0 < q := by linarith
  have hu0 : 0 < u := by linarith
  have hw : 0 ≤ l ^ 2 * J := by positivity
  have h1 : l ^ 2 * (v * J) / u ^ 3 ≤ l ^ 2 * (v * J) / u :=
    div_le_div_of_nonneg_left (by positivity) hu0 (le_self_pow₀ hu (by norm_num))
  have h2 : l ^ 2 * (v * J) / u ≤ l ^ 2 * J / q ^ 95 := by
    rw [div_le_div_iff₀ hu0 (by positivity)]
    calc l ^ 2 * (v * J) * q ^ 95 = v * q ^ 95 * (l ^ 2 * J) := by ring
      _ ≤ u * (l ^ 2 * J) := mul_le_mul_of_nonneg_right hv hw
      _ = l ^ 2 * J * u := by ring
  have h3 : l ^ 2 * J / q ^ 95 ≤ l / q ^ 90 * l * J := by
    rw [show l / q ^ 90 * l * J = l ^ 2 * J / q ^ 90 by ring]
    exact div_le_div_of_nonneg_left hw (by positivity) (pow_le_pow_right₀ hq (by norm_num))
  simp only [Nat.cast_one, one_mul, zero_add]
  linarith

private theorem orders_succ (j : Fin n) :
    (orders (n := n) (fun _ : Unit => (j : ℕ) + 1) : Unit × Fin n → ℝ≥0) =
      Pi.single ((), j) 1 := by
  funext q
  obtain ⟨⟨⟩, i⟩ := q
  simp [orders, Pi.single_apply, Fin.ext_iff]

theorem ctxLiftsOf : ContextLiftsOf := by
  intro hMostTorsionFarFromZeros hHouse hMove hBasic hDesc hPB hUnits hBase hFits A n _ S _ _ Q V U p j₀ J t G Ω hP
  classical
  have hL := hUnits hP
  have hB := hBase hP
  have hF := hFits hP
  have hpb := hPB hP
  have hQleQpow : 100 ≤ Q := hP.par.Q_ge.1
  have hnQ : n ≤ Q := hP.par.Q_ge.2.2.1
  have hV8 : 8 ≤ V := hP.par.Q_ge.2.2.2.1
  have hQV : Q ^ 100 * V ≤ U := hpb.2.2.2.1.1
  have hGr : G.r + 1 ≤ U := hpb.2.2.2.1.2.1
  have hΩr : Ω.r ≤ U := hpb.2.2.2.1.2.2
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hQleQpow
  have hq1 : (1 : ℝ) ≤ Q := by linarith
  have hV : (8 : ℝ) ≤ V := by exact_mod_cast hV8
  have hU : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hQV
    exact_mod_cast this
  have hU1 : (1 : ℝ) ≤ U := (one_le_pow₀ hq1).trans hU
  have hVU : (V : ℝ) * (Q : ℝ) ^ 95 ≤ U := by
    have : V * Q ^ 95 ≤ U := le_trans (by
      calc V * Q ^ 95 ≤ V * Q ^ 100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
            (by norm_num))
        _ = Q ^ 100 * V := by ring) hQV
    exact_mod_cast this
  have hdS : 0 ≤ differentSize A.F := hP.par.size.2.1
  have hfL : 0 ≤ fieldLoss A.F := (hHouse (F := A.F) 0 0).2.2.2.2.2.2.2.1
  have hfg : 0 ≤ flagLoss A.F n := by unfold flagLoss; positivity
  have hsum : (Q : ℝ) ^ 100 * (differentSize A.F + fieldLoss A.F + flagLoss A.F n) ≤ J :=
    hP.par.size.2.2.2
  have hJ0 : 0 ≤ J := le_trans (mul_nonneg (by positivity) (by linarith)) hsum
  have ht49 : t ^ 49 ≤ J :=
    pow_le_of_chain hU1 hP.par.Q_ge.2.2.2.2 hpb.1 hpb.2.1 hJ0
  have ht100 : (100 : ℝ) ≤ t :=
    (hq.trans ((le_self_pow₀ hq1 (by norm_num)).trans hU)).trans
      ((le_self_pow₀ hU1 (by norm_num)).trans hP.par.Q_ge.2.2.2.2)
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hJ36 : (U : ℝ) ^ 36 ≤ J :=
    calc (U : ℝ) ^ 36 ≤ (U : ℝ) ^ 60 := pow_le_pow_right₀ hU1 (by norm_num)
      _ ≤ t := hP.par.Q_ge.2.2.2.2
      _ ≤ t ^ 49 := le_self_pow₀ ht1 (by norm_num)
      _ ≤ J := ht49
  have ht2 : 100 * t ^ 2 ≤ J :=
    calc 100 * t ^ 2 ≤ t * t ^ 2 := by gcongr
      _ = t ^ 3 := by ring
      _ ≤ t ^ 49 := pow_le_pow_right₀ ht1 (by norm_num)
      _ ≤ J := ht49
  have hfLJ : fieldLoss A.F ≤ J / (Q : ℝ) ^ 13 := by
    rw [le_div_iff₀ (by positivity)]
    calc fieldLoss A.F * (Q : ℝ) ^ 13 ≤ (differentSize A.F + fieldLoss A.F + flagLoss A.F n) *
          (Q : ℝ) ^ 100 :=
          mul_le_mul (by linarith) (pow_le_pow_right₀ hq1 (by norm_num)) (by positivity)
            (by linarith)
      _ ≤ J := by linarith
  have hκ0 : 0 ≤ S.κ := le_trans (by positivity) hL.lam.2.1
  refine ⟨fun b z j W hsize hconf => ?_, fun Λ _ z hΛ => ?_⟩
  · have hoff : (fun I : Finset (Fin Ω.r) => z + offset (mkCtx S Q V U j₀ J t Ω).x I) =
        fun _ => z := by
      funext I
      simp [offset, mkCtx]
    have hconf' : IsConfiguration₂ W (fun _ : Finset (Fin Ω.r) => z) 0 := hoff ▸ hconf
    have hj : (j : ℕ) + 1 ≤ n := j.isLt
    have ha0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
    have haQ : ((j : ℕ) : ℝ) + 1 ≤ Q := by exact_mod_cast hj.trans hnQ
    cases b with
    | false =>
      obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ Q ^ 13 + 1 ∧
          z = J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := hsize
      have hi' : (i : ℝ) ≤ (Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
      have hJ12 : J / (Q : ℝ) ^ 12 ≤ J / 100 :=
        div_le_div_of_nonneg_left hJ0 (by norm_num) (hq.trans (le_self_pow₀ hq1 (by norm_num)))
      have hJ13 : J / (Q : ℝ) ^ 13 ≤ J / 100 :=
        div_le_div_of_nonneg_left hJ0 (by norm_num) (hq.trans (le_self_pow₀ hq1 (by norm_num)))
      have hiJ : (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ J + J / (Q : ℝ) ^ 13 :=
        calc (i : ℝ) * (J / (Q : ℝ) ^ 13) ≤ ((Q : ℝ) ^ 13 + 1) * (J / (Q : ℝ) ^ 13) := by gcongr
          _ = J + J / (Q : ℝ) ^ 13 := by field_simp
      have hi0 : 0 ≤ (i : ℝ) * (J / (Q : ℝ) ^ 13) := by positivity
      have hxz : (mkLift S V U J t).x ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13) := by
        show t ^ 2 ≤ _
        have : 0 ≤ J / (Q : ℝ) ^ 12 := by positivity
        nlinarith [sq_nonneg t]
      have h4z : 4 * (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ≤
          (mkLift S V U J t).J := by
        show _ ≤ (V : ℝ) * J
        nlinarith
      have hcard : 2 ^ G.r + Fintype.card (Finset (Fin Ω.r)) + 2 ≤ (mkLift S V U J t).N := by
        show _ ≤ 2 ^ (U + 2)
        have h1 : 2 ^ G.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ Ω.r ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hΩr
        have h3 : 2 ≤ 2 ^ U :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ U))
        rw [Fintype.card_finset, Fintype.card_fin, pow_add]
        omega
      set c : ℕ := ((j : ℕ) + 1) * (30 * n * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n) with hcdef
      have hS := hDesc (mkLift S V U J t) hL G _ hF (fun I => (Ω.mon I : A.O))
        (J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13)) ⟨∅, Ω.one⟩ (fun I => Ω.le I) hcard
        hxz h4z ((j : ℕ) + 1) hj
      unfold LiftScale.Sharp at hS
      rw [orders_succ] at hS
      obtain ⟨y, hy1, hy2⟩ := hS W hconf'
      have hcN : c * V * Q ^ 95 ≤ U :=
        steps_count_le hQleQpow hj hnQ (hP.par.count G.r G.r_le)
      have hcR : (c : ℝ) * V * (Q : ℝ) ^ 95 ≤ U := by exact_mod_cast hcN
      have hcU : (c : ℝ) ≤ U := by
        have h1 : (1 : ℝ) ≤ V * (Q : ℝ) ^ 95 :=
          one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hq1)
        have : (c : ℝ) ≤ c * V * (Q : ℝ) ^ 95 := by
          rw [mul_assoc]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        linarith
      have hn5 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast hnQ) 5
      have hQ5 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ hq1
      have hX1 : (n : ℝ) ^ 5 * differentSize A.F + fieldLoss A.F + 2 * flagLoss A.F n ≤
          3 * (Q : ℝ) ^ 5 * (differentSize A.F + fieldLoss A.F + flagLoss A.F n) := by
        have h1 := mul_le_mul_of_nonneg_right hn5 hdS
        have h2 := le_mul_of_one_le_left hfL hQ5
        have h3 := le_mul_of_one_le_left hfg hQ5
        have h4 : 0 ≤ (Q : ℝ) ^ 5 * differentSize A.F := by positivity
        rw [show 3 * (Q : ℝ) ^ 5 * (differentSize A.F + fieldLoss A.F + flagLoss A.F n) =
          3 * ((Q : ℝ) ^ 5 * differentSize A.F) + 3 * ((Q : ℝ) ^ 5 * fieldLoss A.F) +
            3 * ((Q : ℝ) ^ 5 * flagLoss A.F n) by ring]
        linarith
      have hX : ((n : ℝ) ^ 5 * differentSize A.F + fieldLoss A.F + 2 * flagLoss A.F n) *
          (Q : ℝ) ^ 95 ≤ 3 * J :=
        calc ((n : ℝ) ^ 5 * differentSize A.F + fieldLoss A.F + 2 * flagLoss A.F n) * (Q : ℝ) ^ 95
            ≤ 3 * (Q : ℝ) ^ 5 * (differentSize A.F + fieldLoss A.F + flagLoss A.F n) *
              (Q : ℝ) ^ 95 := by gcongr
          _ = 3 * ((Q : ℝ) ^ 100 * (differentSize A.F + fieldLoss A.F + flagLoss A.F n)) := by
              ring
          _ ≤ 3 * J := by linarith
      refine ⟨y, obj_of_le hy1 ?_, ?_⟩
      · have key := descent_height_le (q := Q) (u := U) (v := V) (l := (S.lam : ℝ)) (J := J)
          (κ := S.κ) (c := c) (a := ((j : ℕ) : ℝ) + 1)
          (z := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + i * (J / (Q : ℝ) ^ 13))
          (X := (n : ℝ) ^ 5 * differentSize A.F + fieldLoss A.F + 2 * flagLoss A.F n)
          hq hU1 hcR (Nat.cast_nonneg _) (Nat.cast_nonneg _) hJ0 hκ0 hL.lam.2.2 ha0 haQ hX
        rw [Nat.cast_succ]
        exact key
      · exact isRep_of_le hMostTorsionFarFromZeros hMove S hy2 (steps_err_le hq1 hU (NNReal.coe_nonneg _) hcU)
          le_rfl (steps_lost_le hq1 hU hJ36 hcU)
    | true =>
      have hz : z = t ^ 2 := hsize
      subst hz
      have hb := (hBasic _ hL).1 (t ^ 2) le_rfl (hB _ (Finset.mem_insert_self _ _)) j
      have hc := (((hBasic _ hL).2 (fun _ : Unit => t ^ 2) (fun _ _ : Unit => (1 : A.O))).2 _ _ _
        hb).2.2 (fun _ : Unit => (∅ : Finset (Fin Ω.r))) (fun _ => t ^ 2)
        (fun _ : Unit => (mkCtx S Q V U j₀ J t Ω).row true) (fun _ _ _ => rfl) rfl (fun _ v => by
          simp only [form, Ctx.row]
          change (∑ x : Finset (Fin Ω.r), (if x = ∅ then (1 : A.O) else 0) * (v x : A.O)) = _
          simp)
      obtain ⟨y, hy1, hy2⟩ := hc W hconf'
      refine ⟨y, obj_of_le hy1 ?_, isRep_of_le hMostTorsionFarFromZeros hMove S hy2 ?_ le_rfl ?_⟩
      · exact one_step_le hq1 hU1 hVU (by linarith) hJ0
          (mul_nonneg (mul_nonneg ha0 hκ0) (sq_nonneg t))
      · exact steps_err_le hq1 hU (NNReal.coe_nonneg _)
          (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using hU1)
      · exact steps_lost_le hq1 hU hJ36 (show ((1 : ℕ) : ℝ) ≤ (U : ℝ) by simpa using hU1)
  · refine ⟨1, fun l => (Ω.express (z l)).choose, one_ne_zero, ?_, fun l => ?_⟩
    · have := (hHouse (F := A.F) 0 0).2.2.2.2.2.2.1 1 J hJ0 (by simpa using Real.one_le_exp hJ0)
      simp only [Int.cast_one] at this
      exact this
    · obtain ⟨h1, h2, h3⟩ := (Ω.express (z l)).choose_spec
      refine ⟨by rw [one_mul]; exact h1, h2, fun I => (h3 I).trans ?_⟩
      gcongr
      exact hfLJ

end AbcNumberFields.DegreeFree.Layer.Bounded
