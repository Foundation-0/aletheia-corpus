import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Rationality
import ZilberPink.ModularCurves.GaloisOrbits.OrbitBoundConditional
import ZilberPink.ModularCurves.GaloisOrbits.LogLiouvilleInequality
import ZilberPink.ModularCurves.GaloisOrbits.Stabiliser
import ZilberPink.ModularCurves.JInvariant.Surjectivity
import ZilberPink.ModularCurves.JInvariant.Lemmas
import AbelianVarieties.IsogenyEstimate.MainTheorems.CyclicSubgroupBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

open WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

theorem lat_of (τ : ℂ) (hτ : τ ∈ UpperHalfPlaneSet₅) (l : ℂ) (hl0 : l ≠ 0) (hl1 : l ≠ 1)
    (hjl : (IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ = modularJComplex₂ τ) :
    ∃ (s : ℂ) (hs : s ≠ 0), IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic (scalePair (PeriodPairOneTau τ hτ) s hs) (IsogenyEstimate.a2 l) = IsogenyEstimate.f l := by
  obtain ⟨L0, -, hcub0⟩ := IsogenyEstimate.TranscendenceArgument.legendreUniformisation_holds l hl0 hl1
  obtain ⟨hJ1, hJ2, hJ3⟩ := ZilberPinkModularCurves.J.J3_holds.2.1
  have hjLt : ZilberPinkModularCurves.P.latticeJInvariant (PeriodPairOneTau τ hτ) = ZilberPinkModularCurves.P.latticeJInvariant L0 := by
    rw [hJ2 L0 l hcub0, hjl, hJ1 (PeriodPairOneTau τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show modularJComplex₂ (τ / 1) = modularJComplex₂ τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := hJ3 _ _ hjLt
  refine ⟨s, hs, ?_⟩
  have hLL0 : (scalePair (PeriodPairOneTau τ hτ) s hs).lattice = L0.lattice := by
    ext z
    rw [mem_scalePair]
    constructor
    · intro h
      have : z ∈ (L0.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (L0.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (PeriodPairOneTau τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  obtain ⟨e2, e3⟩ := g_congr _ L0 hLL0
  unfold IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic
  rw [e2, e3]
  exact hcub0

theorem curve_part (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : IsogenyEstimate.AbcPoly A B)
    (F0 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ F0) (τ0 : ℂ) (b c : ℤ) (hτ0 : τ0 ∈ UpperHalfPlaneSet₅)
    (hq : τ0 ^ 2 + (b : ℂ) * τ0 + (c : ℂ) = 0) (hj0 : modularJComplex₂ τ0 ∈ F0) (r : ℂ) (hrF0 : r ∈ F0)
    (hr2 : r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ∃ d1 N : ℕ, d1 ≤ 6 * Module.finrank ℚ F0 ∧ 1 ≤ N ∧ (N : ℤ) ≤ |b ^ 2 - 4 * c| ∧
      |b ^ 2 - 4 * c| ≤ 4 * (N : ℤ) ∧
      (N ≤ IsogenyEstimate.IsogenyBoundConstant A B d1 ^ IsogenyEstimate.k1 ∨
        Real.log ‖modularJComplex₂ τ0‖ ≤ (d1 : ℝ) * ((IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 * Real.log (6 * N))) := by
  have hτF0 : τ0 ∈ F0 := by
    have hr2' : r ^ 2 = (b : ℂ) ^ 2 - 4 * c := by rw [hr2]; push_cast; ring
    have e : (2 * τ0 + b - r) * (2 * τ0 + b + r) = 0 := by linear_combination 4 * hq - hr2'
    have h2 : ((2 : ℤ) : ℂ)⁻¹ ∈ F0 := inv_mem (intCast_mem F0 2)
    rcases mul_eq_zero.mp e with e | e
    · have e' : τ0 = (r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem hrF0 (intCast_mem F0 b)) h2
    · have e' : τ0 = (-r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem (neg_mem hrF0) (intCast_mem F0 b)) h2
  obtain ⟨l, hl0, hl1, hjl, F1, hF01, hlF1, hF1, hdeg1⟩ := legendreParameterDegree_holds F0 hF0 (modularJComplex₂ τ0) hj0
  obtain ⟨s, hs, hcub⟩ := lat_of τ0 hτ0 l hl0 hl1 hjl
  set L := scalePair (PeriodPairOneTau τ0 hτ0) s hs with hL
  set κ : ℤ := (3 - b) / 2 with hκdef
  have hκ : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  have hq1 : ((1 : ℤ) : ℂ) * τ0 ^ 2 + (b : ℂ) * τ0 + (c : ℂ) = 0 := by
    push_cast
    linear_combination hq
  have hp1 : ∀ e : ℤ, e ∣ 1 → e ∣ b → e ∣ c → IsUnit e := fun e h _ _ => isUnit_of_dvd_one h
  obtain ⟨-, -, hlo, hhi⟩ := ZilberPinkModularCurves.J.J5_holds.2.2.2.1 τ0 1 b c κ hτ0 one_ne_zero hq1 hp1 hκ
  rw [ZilberPinkModularCurves.J.det_cmMat] at hlo hhi
  set β : ℂ := τ0 + ((κ + b : ℤ) : ℂ) with hβ
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![κ + b, 1; -c, κ] with hg
  have hgdet : g.det = κ * (κ + b) + 1 * c := by
    rw [hg, Matrix.det_fin_two_of]
    ring
  have h2det : (2 : ℝ) ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := le_trans (le_max_left _ _) hlo
  have hgpos : 0 < g.det := by
    rw [hgdet]
    have : (0 : ℝ) < ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have hgP : ZilberPinkModularCurves.J.Prim g := fun d hd => isUnit_of_dvd_one (by simpa [hg] using hd 0 1)
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (τ0 + ((κ + b : ℤ) : ℂ)) * (s * 1) = ((κ + b : ℤ) : ℂ) * (s * 1) + ((1 : ℤ) : ℂ) * (s * τ0)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (τ0 + ((κ + b : ℤ) : ℂ)) * (s * τ0) = ((-c : ℤ) : ℂ) * (s * 1) + (κ : ℂ) * (s * τ0)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := CycGenP_holds L β g hgP hgpos hb1 hb2
  have hβF1 : β ∈ F1 := add_mem (hF01 hτF0) (intCast_mem F1 _)
  have hlF1' : l ∈ F1 := hlF1
  have hβ0 : β ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hβ] at this
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.zero_im] at this
    exact absurd this (ne_of_gt (show 0 < τ0.im from hτ0))
  have hβL : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have hβw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := cmCyclicSubgroupStable_of_invariantsTransport invariantsTransport_holds F1 l β hlF1' hβF1 hβ0 L hcub hβL w hw
  set L' := scalePair L β⁻¹ (inv_ne_zero hβ0) with hL'
  have hL'mem : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L.lattice := fun z => by rw [mem_scalePair, inv_inv]
  have himg : IsogenyEstimate.TranscendenceArgument.U.latticeImageSubgroup L L' (IsogenyEstimate.a2 l) (IsogenyEstimate.Leg l) = AddSubgroup.zmultiples (psiL L l w) := by
    obtain ⟨hadd, hker, -⟩ := psi_facts l L hcub
    apply le_antisymm
    · rw [IsogenyEstimate.TranscendenceArgument.U.latticeImageSubgroup, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hw z).1 ((hL'mem z).1 hz)
      have e : z = (k : ℂ) * w + (z - (k : ℂ) * w) := by ring
      show psiL L l z ∈ AddSubgroup.zmultiples (psiL L l w)
      rw [e, hadd, psi_zsmul l L hcub, (hker _).2 hk, add_zero]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    · rw [AddSubgroup.zmultiples_le]
      apply AddSubgroup.subset_closure
      exact ⟨w, (hL'mem w).2 hβw, rfl⟩
  have hω1 : L.ω₁ = (g 0 0 : ℂ) * L'.ω₁ + (g 0 1 : ℂ) * L'.ω₂ := by
    show L.ω₁ = (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₁) by
      rw [hb1]; ring, inv_mul_cancel_left₀ hβ0]
  have hω2 : L.ω₂ = (g 1 0 : ℂ) * L'.ω₁ + (g 1 1 : ℂ) * L'.ω₂ := by
    show L.ω₂ = (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₂) by
      rw [hb2]; ring, inv_mul_cancel_left₀ hβ0]
  have hord := IsogenyEstimate.TranscendenceArgument.U3d_holds l L L' g hcub hω1 hω2
  rw [himg] at hord
  have hao : addOrderOf (psiL L l w) = g.det.natAbs := by
    rw [← hord]
    unfold IsogenyEstimate.ord
    rw [Nat.card_zmultiples]
  set N := g.det.natAbs with hN
  have hN1 : 1 ≤ N := Int.natAbs_pos.mpr hgpos.ne'
  have hNdet : (N : ℤ) = g.det := Int.natAbs_of_nonneg hgpos.le
  set lF : F1 := ⟨l, hlF1⟩ with hlF
  have hst : IsogenyEstimate.StableCyclic (IsogenyEstimate.Leg lF) N :=
    ZilberPinkModularCurves.G.G2_holds F1 hF1 lF hl0 hl1 (psiL L l w) N hN1 hao (fun σ hσ => hcyc σ hσ)
  have : NumberField F1 := {}
  have hΔ : (IsogenyEstimate.Leg lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F1 ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, ZilberPinkModularCurves.G.LegendreParameterAndFactorials.leg_map, (ZilberPinkModularCurves.G.LegendreParameterAndFactorials.legendre_c4_discriminant _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 hl1
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hl0)) (pow_ne_zero _ this) e
  have : (IsogenyEstimate.Leg lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := IsogenyEstimate.MainTheorems₂.cyclicSubgroupBoundOfAbc_holds A B hA hU F1 (IsogenyEstimate.Leg lF) N hst
  have hD4 : b ^ 2 - 4 * 1 * c = b ^ 2 - 4 * c := by ring
  rw [hD4] at hlo hhi
  refine ⟨Module.finrank ℚ F1, N, hdeg1, hN1, ?_, ?_, ?_⟩
  · rw [hNdet, hgdet]
    exact hhi
  · rw [hNdet, hgdet]
    have h1 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) / 4 ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) :=
      le_trans (le_max_right _ _) hlo
    have h2 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤ 4 * ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast h2
  · rcases htop with h | h
    · exact Or.inl h
    · right
      have hWj : (IsogenyEstimate.Leg lF).j = (IsogenyEstimate.Leg lF).c₄ ^ 3 / (IsogenyEstimate.Leg lF).Δ := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', inv_mul_eq_div]
      have hjj : (((IsogenyEstimate.Leg lF).j : F1) : ℂ) = modularJComplex₂ τ0 := by
        rw [hWj, ← hjl]
        exact (ZilberPinkModularCurves.G.LegendreParameterAndFactorials.legendre_j_map (algebraMap F1 ℂ) lF).symm
      have hli := liouvilleHeightBound_holds F1 hF1 (IsogenyEstimate.Leg lF).j
      rw [hjj] at hli
      refine le_trans hli ?_
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem log_branch (X y C1 P Z C : ℝ) (hy : 0 < y) (hXy : X = 4 * y ^ 2) (hX1 : 1 ≤ X)
    (hP : 0 ≤ P) (hPZ : 8 * P + C ≤ Z) (hC : C1 + 1 ≤ C) (hC1 : 1 ≤ C)
    (hlog : 2 * Real.pi * y - C1 ≤ 8 * P * X ^ ((1 : ℝ) / 4)) : X ≤ Z ^ 4 := by
  set t : ℝ := X ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht4 : t ^ 4 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have ht2 : t ^ 2 = 2 * y := by
    have e : (t ^ 2 - 2 * y) * (t ^ 2 + 2 * y) = 0 := by
      linear_combination ht4 + hXy
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith [sq_nonneg t]
  have hmain : Real.pi * t ^ 2 - C1 ≤ 8 * P * t := by
    rw [ht2]
    linarith
  have htZ : t ≤ Z := by
    by_contra h
    push Not at h
    have ht1 : 1 ≤ t := by linarith
    have hpi := Real.pi_gt_three
    have e1 : t * Z < t * t := mul_lt_mul_of_pos_left h (by linarith)
    have e2 : (8 * P + C) * t ≤ Z * t := mul_le_mul_of_nonneg_right hPZ ht0
    have e3 : C ≤ C * t := le_mul_of_one_le_right (by linarith) ht1
    have e4 : t * t ≤ Real.pi * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg t)]
    linarith
  rw [← ht4]
  exact pow_le_pow_left₀ ht0 htZ 4

theorem quadraticPointHeightBound_main : QuadraticPointHeightBound := by
  obtain ⟨-, -, -, -, -, Y0, C1, hJ⟩ := ZilberPinkModularCurves.J.J1_holds
  refine ⟨1 + 2 * |Y0| + |C1|, by positivity, ?_⟩
  intro A B hA hU F0 hF0 τ0 b c hτ0 hq hj0 hsq
  obtain ⟨r, hrF0, hr2⟩ := hsq
  have hd0 : 1 ≤ Module.finrank ℚ F0 := Module.finrank_pos
  have hKc : 1024 ≤ IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F0) := IsogenyEstimate.le_isogenyBoundConstant hA B (by omega)
  have hK'1 : (1 : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F0) : ℝ) ^ IsogenyEstimate.k1 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F0) by omega))
  set K' : ℝ := (IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F0) : ℝ) ^ IsogenyEstimate.k1 with hK'
  set d0 : ℝ := (Module.finrank ℚ F0 : ℝ) with hd0r
  have hd0' : (1 : ℝ) ≤ d0 := by rw [hd0r]; exact_mod_cast hd0
  set C := 1 + 2 * |Y0| + |C1| with hC
  have hC1 : 1 + |C1| ≤ C := by linarith [abs_nonneg Y0]
  have hCY : 1 + 2 * |Y0| ≤ C := by linarith [abs_nonneg C1]
  set Z : ℝ := 8 * (6 * d0) * K' + C with hZ
  have hZC : C ≤ Z := by nlinarith
  have hy : 0 < τ0.im := hτ0
  have hXy : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * τ0.im ^ 2 := by
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
    have hb : (b : ℝ) = -2 * τ0.re := by
      have e : ((b : ℝ) + 2 * τ0.re) * τ0.im = 0 := by linear_combination him
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * τ0.im ^ 2 := by
      push_cast
      rw [hb] at hre ⊢
      linear_combination (-4) * hre
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : Y0 ≤ τ0.im
  · have hlog := (hJ τ0 hY).2
    obtain ⟨d1, N, hd1, hN1, hNX, hXN, hcase⟩ :=
      curve_part A B hA hU F0 hF0 τ0 b c hτ0 hq hj0 r hrF0 hr2
    have hNXr : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have hXNr : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast hXN
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans hN1r hNXr
    have hKK : (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Kc_mono_degree (by linarith) B hd1) _
    have hK0 : (0 : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 := pow_nonneg (Nat.cast_nonneg _) _
    rcases hcase with hc1 | hc2
    · have h1 : (N : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 := by exact_mod_cast hc1
      have hZ1 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ hZ1 (by norm_num)
    · have hlogN : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := LogQuarterP_holds X hX1
      have hd1K : 0 ≤ (d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 := mul_nonneg (Nat.cast_nonneg _) hK0
      have hdd : (d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [hd0r]; exact_mod_cast hd1) hKK hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans hlogN hq4) hd1K
      have hlog' : 2 * Real.pi * τ0.im - C1 ≤
          8 * ((d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans hlog hc2) h2
        linarith
      have hPZ : 8 * ((d1 : ℝ) * (IsogenyEstimate.IsogenyBoundConstant A B d1 : ℝ) ^ IsogenyEstimate.k1) + C ≤ Z := by
        rw [hZ]
        linarith
      exact log_branch X τ0.im C1 _ Z C hy hXy hX1 hd1K hPZ (by linarith [le_abs_self C1])
        (by linarith [abs_nonneg C1]) hlog'
  · push Not at hY
    have h1 : X ≤ C ^ 4 := by
      rw [hXy]
      have : τ0.im ≤ |Y0| := le_trans hY.le (le_abs_self _)
      have h2 : 2 * τ0.im ≤ C := by linarith
      have h3 : 4 * τ0.im ^ 2 ≤ C ^ 2 := by nlinarith
      have h4 : C ^ 2 ≤ C ^ 4 := by
        have hC1' : 1 ≤ C := by linarith [abs_nonneg C1, abs_nonneg Y0]
        have h5 : C ^ 2 ≤ (C ^ 2) ^ 2 := le_self_pow₀ (one_le_pow₀ hC1') (by norm_num)
        have e : (C ^ 2) ^ 2 = C ^ 4 := by ring
        linarith
      linarith
    calc X ≤ C ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by linarith) hZC 4

end

end ZilberPinkModularCurves.G.PolynomialNormAndLatticeGenerators

namespace ZilberPinkModularCurves.G

theorem quadraticPointHeightBound_holds : QuadraticPointHeightBound := PolynomialNormAndLatticeGenerators.quadraticPointHeightBound_main

theorem cmOrbitBound_holds : G4 := G4_of_G4rat_quadraticPointHeightBound quadraticPointRationality_holds quadraticPointHeightBound_holds

end ZilberPinkModularCurves.G
