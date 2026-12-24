/- Reading edition
Relates rational and real lattice membership, lifts lattice-preserving real linear maps to
rational ones, and proves theta invariance under a torsion congruence hypothesis.
-/

import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.C.ComplexThetaAdditionIdentity
import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.A.AlgebraicityOfThetaTorsionValues

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Torsion5 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}

theorem mem_lattice_iff_eq_integral_shift {x : V (Fin g)} : x ∈ standardLattice2 g ↔ ∃ l, x = localShiftPoint l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [localShiftPoint]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [localShiftPoint]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [localShiftPoint]⟩

def rationalToRealAddHom (g : ℕ) : RatCharSpace (Fin g) →+ V (Fin g) := AddMonoidHom.mk' withTensor fun a b => by ext <;> simp [withTensor]

theorem nsmul_cast_mem_lattice_iff {n : ℕ} {a : RatCharSpace (Fin g)} : n • withTensor a ∈ standardLattice2 g ↔ n • a ∈ intLattice _ := by
  rw [RationalLattice.mem_lattice_iff_eq_shift_point, ← mem_lattice_iff_eq_integral_shift]
  exact iff_of_eq (congrArg _ (map_nsmul (rationalToRealAddHom g) n a).symm)

theorem cast_mem_lattice_iff {a : RatCharSpace (Fin g)} : withTensor a ∈ standardLattice2 g ↔ a ∈ intLattice _ := by simpa using nsmul_cast_mem_lattice_iff (n := 1)

theorem exists_rational_of_nsmul_mem_lattice {n : ℕ} (hn : n ≠ 0) {x : V (Fin g)} (h : n • x ∈ standardLattice2 g) : ∃ a, withTensor a = x := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_eq_integral_shift.1 h
  exact RationalLattice.exists_rational_preimage ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem exists_rational_lattice_map {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l ∈ standardLattice2 g, U l ∈ standardLattice2 g) :
    ∃ U' : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g), (∀ a, withTensor (U' a) = U (withTensor a)) ∧ ∀ l ∈ intLattice _, U' l ∈ intLattice _ := by
  choose f hf using fun a : RatCharSpace (Fin g) => show ∃ b, rationalToRealAddHom g b = U (rationalToRealAddHom g a) by
    obtain ⟨m, m0, hm⟩ := RationalLattice.exists_int_matrix_multiple a
    exact exists_rational_of_nsmul_mem_lattice m0 (map_nsmul U m _ ▸ h _ (nsmul_cast_mem_lattice_iff.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => RationalLattice.rational_to_real_injective (show rationalToRealAddHom g _ = rationalToRealAddHom g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => cast_mem_lattice_iff.1 ?_⟩
  exact (congrArg (· ∈ standardLattice2 g) (hf l)).mpr (h _ (cast_mem_lattice_iff.2 hl))

open RationalLattice in
theorem theta_eq_of_torsion_congruence (h : CellAssignment Ω) {n : ℕ} (hn : n ≠ 0) {U : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ intLattice _ → U a - a ∈ intLattice _) {a : RatCharSpace (Fin g)} (ha : n • a ∈ intLattice _) :
    thetaChar Ω (withTensor (U a)) = thetaChar Ω (withTensor a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := lattice_pairing_and_dot_integral ha hμ
  have := (complex_theta_system h one_ne_zero).remaining_condition ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + hyPolar a ((2 * n) • l) = 2 * (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [hyPolar, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, PiIExponential.ex_eq_of_sub_even (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), PiIExponential.ex_zero, one_mul]

end ThetaArithmetic.T
