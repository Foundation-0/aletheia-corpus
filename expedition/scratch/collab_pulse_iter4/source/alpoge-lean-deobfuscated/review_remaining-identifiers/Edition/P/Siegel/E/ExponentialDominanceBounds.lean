/- Reading edition
Collects elementary exponential estimates such as x ≤ eˣ and 2ᵏ ≤ eᵏ, finds a power c
making polynomial times exponential terms dominated by exp(Yᶜ), and assembles a larger
effective bound.
-/

import P.Siegel.K.KroneckerAdjointActionAndEntryBounds
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.IntegerRelationBound
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open Siegel2.uniformHeightOrSubspace.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem le_exp_self (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) k

theorem exists_exp_power_dominance (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ, ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have hWNonneg : 0 ≤ W := by positivity
  obtain ⟨c, hc⟩ := exists_pow_bound_const_mul (W + 2 * M + 1) 1
  refine ⟨c, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have hOneLeZ : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ hOneLeZ (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ hOneLeZ (Nat.succ_ne_zero _)
  have hPolyBound : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (hPolyBound.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]

theorem effective_bound_assembly : ReductionToMain := by
  intro hSum hRoutingCost hElevenStep hCoordEqOne ch hAdSumZero prop hPropAux hPropStep hPropFinal g c₀
  obtain ⟨C, hC, hE⟩ := hCoordEqOne g
  obtain ⟨C₃, -, hT⟩ := hAdSumZero g
  obtain ⟨cF, hF⟩ := hPropAux g
  obtain ⟨c₁, h₁⟩ := hPropStep g c₀
  obtain ⟨c₂, h₂⟩ := hPropFinal g
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := exists_exp_power_dominance ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, ?_⟩
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨hYLarge, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, hVBound, hImportedBound⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb hYLarge
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, hTauSpec, 𝔥, N, hNSpec, hpr, hN⟩ := hImportedBound t₁ ht₁
  have F := D.weightedColumnBlocks
  obtain ⟨baseElem, hc0, -, hTauZeroMem, h0⟩ := D.base
  rw [← hc0] at h0
  have hBaseMem := F.mem τ₀ hTauZeroMem false
  have hS := F.mem τ hτ false
  have hImplies : ∀ (t : CoordinateFamily g) (𝔩 : Lie g), IsSubalgebraAdmissible 𝔩 t → TorsionMatrixCompatibility 𝔩 t := fun t 𝔩 h => ((hElevenStep g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, hNSpec, ⟨hpr.1, fun X => ⟨map_mem2 v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have hKLe : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have hPowLeExp : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (two_pow_le_exp k').trans (Real.exp_le_exp.2 hKLe)
  have hOneLePow : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have hPowNonneg : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have hTwoLeU : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have hTwoLeB : 2 ≤ B := hTwoLeU.trans (le_exp_self U)
  have hOneLeExpY : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have hCExpLeB : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact le_exp_self C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have hThreeLeB : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact le_exp_self 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have hBoundB : Control B v := bound_mono8 hVBound (Real.exp_le_exp.2 (by nlinarith))
  have hBoundAll : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ siegelProof g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → Control B (hcLe2 t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine bound_mono8 ((((hE _ hBaseMem).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ hThreeLeB)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 hPowLeExp (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, hFSpec⟩ := hF (toReal2 v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen hTwoLeB (fun γ hγ => by
      have h := (((hE _ hBaseMem).2.2.2 _ (F.mem _ (F.diagonal_equalizer_stable γ τ₀ hTauZeroMem) false)).2 _ hOneLeExpY (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨bound_mono8 h.1 hCExpLeB, bound_mono8 h.2 hCExpLeB⟩) hBoundB τ hτ
    (hBoundAll 0 (Nat.zero_le _) _ hS (by
      rw [hTauSpec]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ baseElem (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (hImplies _ _ hNSpec) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a baseElem).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : act2 (ρ false γ).1 (τ false) ∈ siegelProof g := F.mem _ (F.diagonal_equalizer_stable γ τ hτ) false
      have hw : sym (act5 (ρ false γ) (a.β t₁)) = act2 (ρ false γ).1 (τ false) := by
        rw [act5, ← hTauSpec, (hSum g).1 _ hS']
      have hw' : act5 (ρ false γ) (a.β t₁) ∈ heightSubmodule g := by
        change sym _ ∈ siegelProof g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P baseElem (hΦ p q) hst
        (fun w hw he => ((hFSpec w hw).2 B B hTwoLeB (hBoundAll k' le_rfl _ hw he)).1 (entryBound_intCast_iff.2 hBoundB) p q)
        (fun z hz => by
          obtain ⟨hTraceBounds, t, ht, topGram, 𝔩, N', hRatioBound, hTermSpec, -⟩ := hImportedBound z hz
          have h1 := (hT 𝔩 _ N' v (hImplies _ _ hRatioBound) hTermSpec).1
          have h2 := F.mem t ht false
          rw [topGram] at h1 h2
          exact ⟨hTraceBounds, by rw [(hFSpec _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((hFSpec _ hw').2 B _ hTwoLeB (hBoundAll k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, hNSpec.1.2.1,
    ((hRoutingCost g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (hImplies _ _ hNSpec) hpr).2.2.2.1 _ (key τ' hτ'))⟩

end Siegel2.uniformHeightOrSubspace.IntegerRelationBound
