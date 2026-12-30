import Mathlib
import ZilberPink.ModularCurves.GaloisOrbits.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01
import AbelianVarieties.IsogenyEstimate.Assembly.VeluMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem cub_coeff_one_and_coeff_zero (L : PeriodPair) (c : ℂ) :
    (IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L c).coeff 1 = c ^ 2 / 3 - L.g₂ / 4 ∧
      (IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L c).coeff 0 = c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 := by
  have e : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L c = X ^ 3 + C (3 * (c / 3)) * X ^ 2 +
      C (3 * (c / 3) ^ 2 - L.g₂ / 4) * X +
      C ((c / 3) ^ 3 - (c / 3) * (L.g₂ / 4) - L.g₃ / 4) := by
    simp only [IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have k : ∀ a b d : ℂ, (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 1 = b ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 0 = d := fun a b d => by
    constructor <;> simp [coeff_X, coeff_C, coeff_X_pow]
  rw [e, (k _ _ _).1, (k _ _ _).2]
  constructor <;> ring

theorem invariants_map_of_cubic_eq (σ : ℂ →+* ℂ) (L L' : PeriodPair) (c : ℂ)
    (h : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L' (σ c) = (IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L c).map σ) :
    L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp only [coeff_map, (cub_coeff_one_and_coeff_zero L c).1, (cub_coeff_one_and_coeff_zero L c).2, (cub_coeff_one_and_coeff_zero L' (σ c)).1,
    (cub_coeff_one_and_coeff_zero L' (σ c)).2, map_sub, map_div₀, map_pow, map_mul, map_ofNat] at h1 h0
  have e2 : L'.g₂ = σ L.g₂ := by linear_combination (-4) * h1
  refine ⟨e2, ?_⟩
  rw [e2] at h0
  linear_combination (-4) * h0

theorem image_adjoin_eq_zmultiples (l : ℂ) (L L' : PeriodPair) (hc : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) (w : ℂ)
    (hL' : IsLatticeAdjoin L L' w) :
    IsogenyEstimate.TranscendenceArgument.U.latticeImageSubgroup L L' (IsogenyEstimate.a2 l) (IsogenyEstimate.Leg l) = AddSubgroup.zmultiples (psiL L l w) := by
  obtain ⟨hadd, hker, -⟩ := IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg l L hc
  have hk : ∀ k : ℤ, psiL L l ((k : ℂ) * w) = k • psiL L l w := by
    intro k
    have := map_zsmul (IsogenyEstimate.TranscendenceArgument.UniformisationDescent.psiHom l L hadd) k w
    rw [zsmul_eq_mul] at this
    exact this
  rw [IsogenyEstimate.TranscendenceArgument.UniformisationDescent.latticeImage_eq_map l L L' hadd]
  ext T
  rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk'⟩ := (hL' z).1 hz
    refine ⟨k, ?_⟩
    have e : z = (z - (k : ℂ) * w) + (k : ℂ) * w := by ring
    change k • psiL L l w = IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L (IsogenyEstimate.a2 l) (IsogenyEstimate.Leg l) z
    rw [e, hadd, (hker _).2 hk', zero_add]
    exact (hk k).symm
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℂ) * w, (hL' _).2 ⟨k, by simp⟩, ?_⟩
    exact hk k

theorem fin_psi (l : ℂ) (L : PeriodPair) (hc : IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l) (w : ℂ)
    (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) : IsOfFinAddOrder (psiL L l w) := by
  obtain ⟨hadd, hker, -⟩ := IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg l L hc
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, ?_⟩
  have := map_nsmul (IsogenyEstimate.TranscendenceArgument.UniformisationDescent.psiHom l L hadd) N w
  rw [nsmul_eq_mul] at this
  change N • IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L (IsogenyEstimate.a2 l) (IsogenyEstimate.Leg l) w = 0
  rw [← (hker _).2 hw]
  exact this.symm

theorem invariantsTransport_aux : ZilberPinkModularCurves.G.G1a := by
  intro σ l L Ls hc hs w N hN hw L' hL' w'' hw'' L'' hL''
  have hLL' : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have hLs : Ls.lattice ≤ L''.lattice := fun z hz => (hL'' z).2 ⟨0, by simpa using hz⟩
  have h1 := IsogenyEstimate.TranscendenceArgument.U3c_holds l L L' hc hLL'
  have h2 := IsogenyEstimate.TranscendenceArgument.U3c_holds (σ l) Ls L'' hs hLs
  rw [image_adjoin_eq_zmultiples l L L' hc w hL'] at h1
  rw [image_adjoin_eq_zmultiples (σ l) Ls L'' hs w'' hL'', hw'', ← AddMonoidHom.map_zmultiples] at h2
  have : Finite (AddSubgroup.zmultiples (psiL L l w)) :=
    (fin_psi l L hc w N hN hw).finite_zmultiples
  have hv := (IsogenyEstimate.F.veluDataCommutesFieldMap_holds ℂ ℂ σ l (legendrePointMap₃ σ l) (legendrePointMap_some₂ σ l)
    (AddSubgroup.zmultiples (psiL L l w))).2.2.2.2
  have ha : IsogenyEstimate.a2 (σ l) = σ (IsogenyEstimate.a2 l) := by simp [IsogenyEstimate.a2]
  refine invariants_map_of_cubic_eq σ L' L'' (IsogenyEstimate.a2 l) ?_
  rw [← ha, h2, h1]
  convert hv using 2

end

end ZilberPinkModularCurves.G.EtaleDerivationAndModularRelation

namespace ZilberPinkModularCurves.G

theorem invariantsTransport_holds : G1a := EtaleDerivationAndModularRelation.invariantsTransport_aux

end ZilberPinkModularCurves.G
