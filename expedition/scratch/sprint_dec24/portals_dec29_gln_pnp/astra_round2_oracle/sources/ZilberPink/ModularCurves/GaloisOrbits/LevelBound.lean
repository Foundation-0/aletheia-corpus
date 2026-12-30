import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import ZilberPink.ModularCurves.GaloisOrbits.ModularRelationTransport
import ZilberPink.ModularCurves.GaloisOrbits.Stabiliser
import ZilberPink.ModularCurves.GaloisOrbits.NonComplexMultiplication
import ZilberPink.ModularCurves.GaloisOrbits.StableCyclicSubgroup
import ZilberPink.ModularCurves.GaloisOrbits.LegendreParameter
import ZilberPink.ModularCurves.GaloisOrbits.IsogenyEstimateLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.LegendreParameterAndFactorials

noncomputable section

theorem Kc_cast_mono {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    (IsogenyEstimate.IsogenyBoundConstant A B m : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B n : ℝ) := by
  unfold IsogenyEstimate.IsogenyBoundConstant
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem levelBound_aux : ZilberPinkModularCurves.G.G3 := by
  intro A B hA hU F hF x y N hx hy hncm hR
  obtain ⟨τ, τ', hτ', rfl, rfl⟩ := hR
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨l, hl0, hl1, hlj, F', hFF', hlF', hF'fin, hF'deg⟩ := ZilberPinkModularCurves.G.legendreParameterDegree_holds F hF (modularJ τ) hx
  obtain ⟨L, -, hc⟩ := IsogenyEstimate.TranscendenceArgument.legendreUniformisation_holds l hl0 hl1
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : ZilberPinkModularCurves.P.latticeJInvariant (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ) = modularJ τ := by
    rw [ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.latticeJ_mkPair, div_one, ZilberPinkModularCurves.jC_coe_eq_jF]
  have hjL : ZilberPinkModularCurves.P.latticeJInvariant L = modularJ τ := (ZilberPinkModularCurves.J.latticeJInvariant_holds.2.1 L l hc).trans hlj
  obtain ⟨s, hs, hLs⟩ := ZilberPinkModularCurves.J.latticeJInvariant_holds.2.2 _ L (hj0.trans hjL.symm)
  have memL : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair 1 τ hτ).lattice : Set ℂ) := by
      rw [hLs]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s hNc
  have hNw : (N : ℂ) * (s / N) ∈ L.lattice := (memL _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have hmin : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk hkw
    obtain ⟨m, n, e⟩ := (memL _).1 hkw
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have e3 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := ZilberPinkModularCurves.J.InvariantsDetermineLattice.int_indep τ e3
    have hk' : (k : ℤ) = N * m := by linarith
    have hNz : (0 : ℤ) < N := by exact_mod_cast hN
    have hkz : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := IsogenyEstimate.TranscendenceArgument.LegendreLatticeField.latOver L (s / N) N hN hNw
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have hQL : (IsogenyEstimate.TranscendenceArgument.LegendreUniformisation.mkPair (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (memL _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (memL _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have hjL' : ZilberPinkModularCurves.P.latticeJInvariant L' = modularJ τ' := by
    rw [← ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.latticeJInvariant_eq_of_lattice_eq _ _ hQL, ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.latticeJ_mkPair, hq, ZilberPinkModularCurves.jC_coe_eq_jF]
  have hnocm : ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra hne
    have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
      rintro ⟨n, rfl⟩; exact hne ⟨n, rfl⟩
    exact hncm (hjL ▸ (ZilberPinkModularCurves.J.isCMIffLatticeEndomorphism_holds _).2 ⟨L, rfl, β, hβ', hβ⟩)
  have hstab := ZilberPinkModularCurves.G.LegendreParameterAndFactorials.stab_of ZilberPinkModularCurves.G.invariantsTransport_holds F' l hlF' L hc hnocm (s / N) N hN hNw L' hL'
    (by rw [hjL']; exact hFF' hy)
  have hao : addOrderOf (psiL L l (s / N)) = N := by
    refine (addOrderOf_eq_iff hN).2 ⟨(ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.psi_nsmul l L hc _ N).1 hNw,
      fun m hm hm0 h => ?_⟩
    exact absurd (hmin m hm0 ((ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation.psi_nsmul l L hc _ m).2 h)) (not_le.2 hm)
  set lF : F' := ⟨l, hlF'⟩
  have hst : IsogenyEstimate.StableCyclic (IsogenyEstimate.Leg lF) N :=
    ZilberPinkModularCurves.G.G2_holds F' hF'fin lF hl0 hl1 (psiL L l (s / N)) N hN hao (fun σ hσ => hstab σ hσ)
  have hjx : (IsogenyEstimate.Leg (lF : ℂ)).c₄ ^ 3 / (IsogenyEstimate.Leg (lF : ℂ)).Δ = modularJ τ := hlj
  have hno : NoCMLat (IsogenyEstimate.Leg lF) := ZilberPinkModularCurves.G.legendreNoCM_holds F' hF'fin lF (by rw [hjx]; exact hncm)
  have : NumberField F' := {}
  have hΔ : (IsogenyEstimate.Leg lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F' ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, ZilberPinkModularCurves.G.LegendreParameterAndFactorials.leg_map, (legendre_c4_discriminant _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 hl1
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hl0)) (pow_ne_zero _ this) e
  have : (IsogenyEstimate.Leg lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := ZilberPinkModularCurves.G.G3top_holds A B hA hU F' (IsogenyEstimate.Leg lF) N hno hst
  refine htop.trans ?_
  unfold X1
  have hk := Kc_cast_mono (by linarith : (0 : ℝ) ≤ A) B hF'deg
  have h0 : (0 : ℝ) ≤ (IsogenyEstimate.IsogenyBoundConstant A B (Module.finrank ℚ F') : ℝ) := Nat.cast_nonneg _
  have hkIE : (0 : ℝ) ≤ IsogenyEstimate.kIE := by unfold IsogenyEstimate.kIE; norm_num
  have h1 := pow_le_pow_left₀ h0 hk (IsogenyEstimate.k1 + 2)
  have h2 : 2 * IsogenyEstimate.kIE * (IsogenyEstimate.IsogenyBoundConstant A B (Module.finrank ℚ F') : ℝ) ^ (IsogenyEstimate.k1 + 2) ≤
      2 * IsogenyEstimate.kIE * (IsogenyEstimate.IsogenyBoundConstant A B (6 * Module.finrank ℚ F) : ℝ) ^ (IsogenyEstimate.k1 + 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 := Real.rpow_le_rpow (mul_nonneg (by linarith) (pow_nonneg h0 _)) h2
    (by linarith : (0 : ℝ) ≤ 2 * IsogenyEstimate.kIE)
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (sq_nonneg _))

end

end ZilberPinkModularCurves.G.LegendreParameterAndFactorials

namespace ZilberPinkModularCurves.G

theorem levelBound_holds : G3 := LegendreParameterAndFactorials.levelBound_aux

end ZilberPinkModularCurves.G
