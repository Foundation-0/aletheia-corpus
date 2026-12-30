import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Existence
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Lattice
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassHomomorphism

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.LegendreLatticeField

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

def divPair (L : PeriodPair) (N : ℕ) (hN : 0 < N) : PeriodPair where
  ω₁ := L.ω₁ / N
  ω₂ := L.ω₂ / N
  indep := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    rw [Complex.real_smul, Complex.real_smul] at hst ⊢
    have h2 := congrArg (· * (N : ℂ)) hst
    simp only [zero_mul, add_mul] at h2
    rw [← h2]
    field_simp

theorem latOver (L : PeriodPair) (w : ℂ) (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Submodule ℤ ℂ := L.lattice ⊔ Submodule.span ℤ {w} with hSdef
  have hmemS : ∀ z, z ∈ S ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
    intro z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, v, hv, rfl⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact ⟨k, by simpa [zsmul_eq_mul] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨z - k * w, hk, k * w, Submodule.mem_span_singleton.mpr ⟨k, by simp [zsmul_eq_mul]⟩,
        by ring⟩
  set LN := divPair L N hN
  have hLS : L.lattice ≤ S := le_sup_left
  have hSLN : S ≤ LN.lattice := by
    apply sup_le
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m * N, n * N, ?_⟩
      simp only [LN, divPair]
      push_cast
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hw
      refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
      simp only [LN, divPair]
      field_simp
      linear_combination h
  let bb := Submodule.basisOfPidOfLE hSLN LN.latticeBasis
  have hfS : Module.finrank ℤ S = bb.1 := by
    rw [Module.finrank_eq_card_basis bb.2, Fintype.card_fin]
  have : Module.Finite ℤ S := Module.Finite.of_basis bb.2
  have hle2 : Module.finrank ℤ S ≤ 2 := by
    have := Submodule.finrank_mono hSLN
    rwa [PeriodPair.finrank_lattice] at this
  have hge2 : 2 ≤ Module.finrank ℤ S := by
    have := Submodule.finrank_mono hLS
    rwa [PeriodPair.finrank_lattice] at this
  have hn2 : bb.1 = 2 := by omega
  let b2 : Module.Basis (Fin 2) ℤ S := bb.2.reindex (finCongr hn2)
  have hsum : ∀ s : S, (s : ℂ) = ((b2.repr s 0 : ℤ) : ℂ) * (b2 0 : ℂ) + ((b2.repr s 1 : ℤ) : ℂ) * (b2 1 : ℂ) := by
    intro s
    have e := b2.sum_repr s
    rw [Fin.sum_univ_two] at e
    have e2 := congrArg (fun x : S => (x : ℂ)) e
    simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul] at e2
    exact e2.symm
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![(b2 0 : ℂ), (b2 1 : ℂ)]) := by
    have key : ∀ s ∈ S, s ∈ Submodule.span ℝ (Set.range ![(b2 0 : ℂ), (b2 1 : ℂ)]) := by
      intro s hs
      rw [show s = _ from hsum ⟨s, hs⟩]
      refine add_mem ?_ ?_
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)
    intro z _
    rw [← L.basis.sum_repr z, Fin.sum_univ_two]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [PeriodPair.basis_zero]; exact key _ (hLS L.ω₁_mem_lattice)
    · rw [PeriodPair.basis_one]; exact key _ (hLS L.ω₂_mem_lattice)
  have hind : LinearIndependent ℝ ![(b2 0 : ℂ), (b2 1 : ℂ)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp)
  refine ⟨⟨(b2 0 : ℂ), (b2 1 : ℂ), hind⟩, fun z => ?_⟩
  rw [← hmemS]
  constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (S.smul_mem m (b2 0).2) (S.smul_mem n (b2 1).2)
  · intro hz
    refine PeriodPair.mem_lattice.mpr ⟨b2.repr ⟨z, hz⟩ 0, b2.repr ⟨z, hz⟩ 1, ?_⟩
    exact (hsum ⟨z, hz⟩).symm


theorem latOfPoint (l : ℂ) (hl0 : l ≠ 0) (hl1 : l ≠ 1) (T : (Leg l).toAffine.Point) (N : ℕ)
    (hN : 1 ≤ N) (hT : addOrderOf T = N) :
    ∃ Λ : Lat l, Λ.N = N ∧ Λ.fc 2 = g l (AddSubgroup.zmultiples T) := by
  obtain ⟨L1, hred1, hcub1⟩ := IsogenyEstimate.TranscendenceArgument.legendreUniformisation_holds l hl0 hl1
  obtain ⟨hadd, hker, hsurj⟩ := IsogenyEstimate.TranscendenceArgument.UniformisationDescent.u2_leg l L1 hcub1
  obtain ⟨z0, hz0⟩ := hsurj T
  have hmulk : ∀ k : ℤ, weierstrassParametrisation L1 (a2 l) (Leg l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := map_zsmul (IsogenyEstimate.TranscendenceArgument.UniformisationDescent.psiHom l L1 hadd) k z0
    rw [zsmul_eq_mul] at this
    rw [← hz0]
    exact this
  have hmuln : ∀ k : ℕ, weierstrassParametrisation L1 (a2 l) (Leg l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := hmulk k
    rwa [Int.cast_natCast, natCast_zsmul] at this
  have hNz : (N : ℂ) * z0 ∈ L1.lattice := by
    rw [← hker, hmuln, ← hT, addOrderOf_nsmul_eq_zero]
  have hord : ∀ k : ℕ, 0 < k → (k : ℂ) * z0 ∈ L1.lattice → N ≤ k := by
    intro k hk hkz
    rw [← hker, hmuln] at hkz
    rw [← hT]
    exact Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero hkz)
  obtain ⟨L', hL'⟩ := latOver L1 z0 N (by omega) hNz
  obtain ⟨L2, hL2eq, hred2⟩ := IsogenyEstimate.TranscendenceArgument.existsReducedLatticeBasis_holds L'
  have hL2 : ∀ z, z ∈ L2.lattice ↔ ∃ k : ℤ, z - k * z0 ∈ L1.lattice := by
    intro z; rw [hL2eq]; exact hL' z
  have hle : L1.lattice ≤ L2.lattice := fun z hz => (hL2 z).2 ⟨0, by simpa using hz⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂ := by simp [M, hab]
  have h1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂ := by simp [M, hce]
  have himg : latticeImageSubgroup L1 L2 (a2 l) (Leg l) = AddSubgroup.zmultiples T := by
    rw [IsogenyEstimate.TranscendenceArgument.UniformisationDescent.latticeImage_eq_map l L1 L2 hadd]
    ext P
    rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hL2 z).1 hz
      refine ⟨k, ?_⟩
      have e1 : z = (z - k * z0) + k * z0 := by ring
      show k • T = weierstrassParametrisation L1 (a2 l) (Leg l) z
      rw [e1, hadd, (hker _).2 hk, zero_add, hmulk]
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℂ) * z0, (hL2 _).2 ⟨k, by simp⟩, hmulk k⟩
  obtain ⟨_, _, hU3c, hU3d, hU3e⟩ := IsogenyEstimate.TranscendenceArgument.U3_holds
  have hdet : M.det.natAbs = N := by
    rw [← hU3d l L1 L2 M hcub1 h0 h1, himg, ord, Nat.card_zmultiples, hT]
  have hprim := hU3e L1 L2 M h0 h1
    ⟨z0, (hL2 z0).2 ⟨1, by simp⟩, fun k hk hkz => hdet ▸ hord k hk hkz⟩
  refine ⟨⟨L1, L2, M, hred1, hred2, h0, h1, hprim, hcub1⟩, hdet, ?_⟩
  show shiftedWeierstrassCubic (if ((2 : Fin 4) : ℕ) < 2 then L1 else L2) (a2 l) = _
  rw [if_neg (by decide), hU3c l L1 L2 hcub1 hle, himg]

end

end IsogenyEstimate.TranscendenceArgument.LegendreLatticeField
