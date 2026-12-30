module

public import AbcConjecture.Foundations.Tiling.JointTypes.TopTypes

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.JointTypes
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset Bit} {E : Finset ℝ} {s : Sys Bit ρ κ}

theorem IsTop.le_partVal [Nonempty ρ] {φ : IntegralFunctional (TileParty E)} {j n : ℕ} {L K : ℝ} {τ : TileParty E → κ ⊕ ρ → ℕ}
    (h : IsTop φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ tileVal φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ partVal φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exists_jointType h.ne
  have h1 := (hπ.isJoint h.pos h.ne).col_mean_le s.β
  simp only [hπ.sum_col_frequency] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (partVal φ s I j L n τ + ∑ i, colCount τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem exists_partVal_le (hs : s.Valid (Local I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → tilePart s I E j n τ ≠ 0 → IsJointType s.v τ π →
    partVal (toIntegralFunctional F.toPFun (tilePlace E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - rowEnt (jointTypeLaw π n)) := by
  classical
  obtain ⟨K, hK⟩ := tilePart_le hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [partVal, hπ.rowEntropy_frequency, sub_le_iff_le_add, div_le_iff₀' hn', zfun_val_eq_val_at]
  linarith [hK F j n L τ hj hL hn h0]

theorem exists_share [Nonempty ρ] (F : Flat) (hs : s.Valid (Local I E)) (Φ : ℕ × ℕ → IntegralFunctional (TileParty E))
    (hΦ : ∀ p {X : TileParty E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (at' T (tilePlace E p.2 p.1)))
    (J : SysFun Bit)
    (hJ : ∀ β, Tendsto (fun p => tileVal (Φ p) (s.withβ β) I p.2 p.1) stageU (𝓝 (J (s.withβ β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → TileParty E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in stageU, IsTop (Φ p) s I p.2 p.1 (n p) (τ p) ∧ IsJointType s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, IsCouplingForMatrix s.v (fun i => ∑ r, w r i) w ∧ IsShare J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (couplingLogRatioSumCost s.v (jointTypeLaw (π p) (n p)) - rowEnt (jointTypeLaw (π p) (n p)))) stageU
        (𝓝 (couplingLogRatioSumCost s.v w)) := by
  obtain ⟨K, hK⟩ := exists_partVal_le hs
  have hJs : Tendsto (fun p => tileVal (Φ p) s I p.2 p.1) stageU (𝓝 (J s)) := hJ s.β
  obtain ⟨w, hw, hcol, hcost⟩ := exists_limit_coupling (v := s.v) stageU (π := fun p => jointTypeLaw (π p) (n p))
    (tendsto_height.mono_left stageU_le) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, stageU_le (eventually_stage (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hlow
      refine ⟨hπ.isJoint ht.pos ht.ne, ?_⟩
      have h1 := ht.le_partVal (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : partVal (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          partVal (toIntegralFunctional F.toPFun (tilePlace E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (integral_part _ (tile_integral s p.2) (n p) (τ p)) ht.ne
        simp only [partVal, zfun_val_eq_val_at]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, hcost⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((tendsto_div_height 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (hJ β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := partVal_le (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.sum_col_frequency, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem exists_deficit [Nonempty ρ] (C : LiouvilleClass) (hs : s.Valid (Local I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ tileVal (toIntegralFunctional C.F.toPFun (tilePlace E j L)) s I j L →
      ∃ n τ π, IsTop (toIntegralFunctional C.F.toPFun (tilePlace E j L)) s I j L n τ ∧ IsJointType s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → IntegralFunctional (TileParty E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (TileParty E → Fin n → TLetter ρ κ I j) → ℚ,
            (ψ ℓ).val T = decompositionValueHat C.F.toPFun ℓ (Flat.V1 (tilePlace E j L)) T (tilePlace E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (tileVal (toIntegralFunctional C.F.toPFun (tilePlace E j L)) s I j L - tileVal (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (couplingLogRatioSumCost s.v (jointTypeLaw π n) - rowEnt (jointTypeLaw π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := tilePart_deficit C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL hlow => ?_⟩
  have hL0 : 0 < L := by linarith
  obtain ⟨n, τ, ht, hlog⟩ := exists_isTop (toIntegralFunctional C.F.toPFun (tilePlace E j L)) hs hj hL0 K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have hpart := ht.le_partVal (by linarith) hlow
  rw [partVal, le_sub_iff_add_le, le_div_iff₀' hn, zfun_val_eq_val_at] at hpart
  obtain ⟨π, h1, h2, h3, hdef⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : IsJointType s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := tilePart s I E j n τ
  have hone (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      tileVal (toIntegralFunctional C.F.toPFun (tilePlace E j L)) s I j L - tileVal (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (at' x (tilePlace E j L)) -
          decompositionValueHat C.F.toPFun ℓ (Flat.V1 (tilePlace E j L)) x (tilePlace E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ tileVal (ψ ℓ) s I j L := partVal_le (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [partVal, zfun_val_eq_val_at, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((hdef P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right hlog _) _)
    (c := n * (couplingLogRatioSumCost s.v (jointTypeLaw π n) - rowEnt (jointTypeLaw π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.rowEntropy_frequency]
      simp only [couplingLogRatioSumCost, jointTypeLaw]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (hone ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end AbcFoundations.Tiling.JointTypes
