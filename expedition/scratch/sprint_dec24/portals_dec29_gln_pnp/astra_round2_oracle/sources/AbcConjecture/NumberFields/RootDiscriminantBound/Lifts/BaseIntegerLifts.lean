import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.Effective.Representatives.Main
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField

private theorem mass_le_mul_sum {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Heights.mass n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Heights.mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem card_filter_fst_mem_le (hPairStatement : PairCount) {A : Host} (W : Finset A.FieldPair)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.FieldPair) : Set A.FieldPair).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.FieldPair) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (hPairStatement A.F).1 q _
  unfold Host.dim
  exact_mod_cast key

private theorem tolerance_le {t J : ℝ} (hJ : 100 ≤ J) (hexp : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have hJpos : 0 < J := by linarith
  have hJi0 : 0 ≤ J⁻¹ := inv_nonneg.2 hJpos.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hJ
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le hexp 10
  have e3 : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have e4 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem pow_five_le {J : ℝ} (hJ : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have hJpos : 0 < J := by linarith
  have hsJ : 2 ≤ √J := (Real.le_sqrt (by norm_num) hJpos.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hJpos]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos hJpos 5]

private theorem error_le {t U n : ℝ} (hU : 100 ≤ U) (h10n : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have hUpos : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have ht1 : 1 ≤ t := (one_le_pow₀ hU1).trans hUt
  have htpos : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨hUpos.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ hU1 (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) htpos (le_self_pow₀ ht1 (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) htpos (le_self_pow₀ ht1 (by norm_num))
  have e3 : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ hUpos.le hsq htpos (le_self_pow₀ ht1 (by norm_num))
  have hU54 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ hU1 (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos hUpos 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right hU54 (by positivity)
      _ = U ^ 60 := by ring
  have e4 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ htpos (by positivity)]
    linarith
  have e5 : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem height_le {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (h10n : 10 * n ≤ U) (hUt : U ≤ t)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (hJ : 0 ≤ J) (hV : 1 ≤ V) (hz0 : 0 ≤ z)
    (hzU : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have hUpos : 0 < U := by linarith
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hVJ : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have hJ : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ X / U ^ 3 := by positivity
  have hsqrt : 3 ≤ √t := (Real.le_sqrt (by norm_num) htpos.le).2 (by linarith)
  have hfac0 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 hsqrt
    linarith
  have hterm1 : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ hκ0 (by positivity)) hzU hz0 (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have h50 : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ hUpos.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ ht1 (by norm_num)
  have hterm2 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left hX0 (by positivity) h50
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans hterm1) hfac0
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem baseLiftsOf : BaseLiftsOf := by
  classical
  intro hPairStatement hSizes hPre A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z hZ
  dsimp only [mkLift, LiftScale.h, LiftScale.ε]
  obtain ⟨-, -, hexp, ⟨hQVU, -, -⟩, -, -, -, -, -, -, -, -⟩ := hPre hpre
  obtain ⟨hzt, -, hzU⟩ := (hSizes A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨hQleQpow, -, hnQ, hV8, hUt⟩ := hpre.par.Q_ge
  have hQU : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hQVU
  have h10n : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hnQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := hQU
  have hQle : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have hUlarge : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have h10nR : 10 * (n : ℝ) ≤ U := by exact_mod_cast h10n
  have hUt' : (U : ℝ) ≤ t := (le_self_pow₀ hU1 (by norm_num)).trans hUt
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hKW : E.LiftsS.linearOrder n * 530 ≠ 0 := by unfold E.LiftsS.linearOrder; omega
  have htJ : t ≤ J := (le_self_pow₀ ht1 hKW).trans hpre.par.level.2.1
  have hJ100 : (100 : ℝ) ≤ J := by linarith
  have hJpos : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have hcn : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ ht1 (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ ht1
  have hzS₀ : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, hFin, hIL, -, hD, hRep⟩ := E.Rep.repNum.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.big (fun _ => ⟨hzS₀, E.varTop.2.1 Z _ 0 hZ ()⟩) (Real.rpow_nonneg hJpos.le _) hcn hst
  obtain ⟨hFin', hIL', hD'⟩ := S.laws.box.ext y₀ _ hFin hIL
  have hlam : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.extendFiltration y₀, _, ⟨hFin', hIL', hD'.trans ?_⟩, ?_⟩
  · rw [hlam]
    have hz0 : 0 ≤ z := (sq_nonneg t).trans hzt
    have hmass : ∑ α : Unit, Heights.mass n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := mass_le_mul_sum S₀.κ_nonneg (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 hz0
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (height_le hUlarge h10nR hUt' S₀.κ_nonneg
      (hpre.num.kap.2.1.trans hpre.num.kap.2.2.2) hJpos.le hV1 hz0 hzU hmass)
  · obtain ⟨B, hBcard, hB⟩ := hRep
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP hPB => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            card_filter_fst_mem_le hPairStatement S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right hBcard hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (pow_five_le (by linarith)) hdim
    · unfold FrameAt IsFrame
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have hPB' : P.1 ∉ B := fun h => hPB (Finset.mem_filter.2 ⟨hP, h⟩)
      have htolH : E.HatAt ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (tolerance_le hJ100 hexp)⟩
      have h1 : dist (A.A₀.reduceFiltration P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ hPB' H htolH
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.eX * ∑ x, (a x : ℝ) :=
        S₀.near P.1 hP₀ H a hH.1
      have hpt : S.pt (fun _ _ => (1 : A.O)) a P H = S₀.ζ' P.1 H a := by
        have hmat : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.O)) = 1 := by
          ext
          simp
        rw [Window.pt, hmat, (S.cont P hP).jets.base H a hH.1, hpre.above.zeta]
      rw [Host.reduceFiltration_extendFiltration, hpt, hlam]
      have h1' : dist (A.A₀.reduceFiltration P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.eX ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.eX.2
      have hL0 : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (error_le hUlarge h10nR hUt) hL0
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.reduceFiltration P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h1', h2, hX, key, e, e', h3]

end AbcNumberFields.DegreeFree.Layer.Bounded
