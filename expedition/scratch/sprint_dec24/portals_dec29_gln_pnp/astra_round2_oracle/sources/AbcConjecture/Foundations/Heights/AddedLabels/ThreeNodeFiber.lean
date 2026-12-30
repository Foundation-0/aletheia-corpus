module

public import AbcConjecture.Foundations.Heights.Transfer.CharacteristicTwoBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

variable {A : Arith}
abbrev threeNodeFiber (A : Arith) (y : Fin 3 → A.M.F) : A.M.F := hI A.mass (N3 ℚ) y (0, 1)
abbrev triP (A : Arith) (P : Nat.Primes) (w : Fin 3 → (A.res P).M.F) : (A.res P).M.F :=
  hS (K := AlgebraicClosure (ZMod P)) P (N3 _) w (0 : AlgebraicClosure (ZMod P))
def threeNodeHeightBound (d : Degree A) (C : ℝ) (y : Fin 3 → A.M.F) (ρ : ℕ) : ℝ :=
  C * (3 * ρ + 1) ^ 2 * (∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)))

theorem threeNodeFiber_bounds {d : Degree A} {C : ℝ} (hA : d.HeightLaws C) {y : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, A.Fin' (y v))
    (hρ : ∀ v, HarderNarasimhan.IsIntegerLabel (y v) ρ) :
    A.Fin' (threeNodeFiber A y) ∧ HarderNarasimhan.IsIntegerLabel (threeNodeFiber A y) (3 * ρ) ∧ d.D (threeNodeFiber A y) ≤ threeNodeHeightBound d C y ρ ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ threeNodeHeightBound d C y ρ) ∧
      ∀ P, dist (A.reduceFiltration P (threeNodeFiber A y)) (triP A P fun v => A.reduceFiltration P (y v)) ^ 2 ≤ 12 * ρ * err P := by
  obtain ⟨D, hg, rfl, hR⟩ := exists_data (M := A.M) N3_injective (ρ := fun _ => ρ) hρ
  let E : Arith.IntegerNodeData A 3 := ⟨D, gz3, fun v => (hg v).trans (nodeMat_eq_cast_integerNodeMatrix ℚ v), det_integerNodeMatrix, hf, 1, supNorm_integerNodeMatrix_le_one⟩
  have RR : D.RR = 3 * ρ := by simp [HarderNarasimhan.Data.RR, hR]
  have e : threeNodeFiber A D.z = (D.h A.mass).fib (qq (0, 1)) := by
    rw [show qq (0, 1) = (0, 1) by simp [qq]]
    exact hI_eq_fib _ D hg (zero_one_ne_zero ℚ)
  have eβ : d.nodeBound C E (0, 1) = threeNodeHeightBound d C D.z ρ := by
    simp [Degree.nodeBound, threeNodeHeightBound, E, RR, ht]
  obtain ⟨fin, hD, err, h0, hs, hd⟩ := hA.node E (0, 1) isCoprime_one_right
  rw [eβ] at hD hs
  refine ⟨e ▸ fin, ?_, e ▸ hD, err, h0, hs, fun P => ?_⟩
  · rw [threeNodeFiber, hI_eq_fib _ D hg (zero_one_ne_zero ℚ), ← RR]
    exact D.intLab_fib (zero_one_ne_zero ℚ)
  · obtain ⟨D', hg', hz', hR'⟩ := exists_data (M := (A.res P).M) N3_injective (ρ := fun _ => ρ)
      fun v => Arith.isIntegerLabel_reduceFil P (hρ v)
    have h := hd P D' ⟨fun v => (hg' v).trans (nodeMat_eq_cast_integerNodeMatrix _ v), fun v => congrFun hz' v, hR'.trans hR.symm⟩
    have e' : (triP A P fun v => A.reduceFiltration P (D.z v)) =
        (D'.h (A.res P).mass).fib (((0 : ℤ) : Kbar P), ((1 : ℤ) : Kbar P)) := by
      rw [Int.cast_zero, Int.cast_one, ← hI_eq_fib _ D' hg' (zero_one_ne_zero _), hz']
      exact hS_eq_hI (A.res P).mass P N3_injective (fun v => ⟨ρ, Arith.isIntegerLabel_reduceFil P (hρ v)⟩) _
    rw [e, e']
    refine h.trans_eq ?_
    change 4 * (D.RR : ℝ) * _ = _
    rw [RR]
    push_cast
    ring

theorem threeNodeFiber_box {y f : Fin 3 → A.M.F} {ρ : ℕ} (hy : ∀ v, HarderNarasimhan.IsIntegerLabel (y v) ρ) (hf : ∀ v, HarderNarasimhan.IsIntegerLabel (f v) ρ)
    {I I' : Finset Name} (hI' : Disjoint I I')
    (wy : ∀ v a, PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) Unit ((y v).step a))
    (wf : ∀ v a, PP.Word (stepsOn LeveledPartitionParty.Plus A.F I') Unit ((f v).step a)) :
    threeNodeFiber A (fun v => y v ⊞₂ f v) = threeNodeFiber A y ⊞₂ threeNodeFiber A f := by
  obtain ⟨D'', hg'', hz'', -⟩ := exists_data (M := A.M) N3_injective fun v => (hy v).box (hf v)
  obtain ⟨D, hg, rfl, -⟩ := exists_data (M := A.M) N3_injective (ρ := fun _ => ρ) hy
  obtain ⟨D', hg', rfl, -⟩ := exists_data (M := A.M) N3_injective (ρ := fun _ => ρ) hf
  rw [← hz'', threeNodeFiber, threeNodeFiber, threeNodeFiber, hI_eq_fib _ D hg (zero_one_ne_zero ℚ), hI_eq_fib _ D' hg' (zero_one_ne_zero ℚ),
    hI_eq_fib _ D'' hg'' (zero_one_ne_zero ℚ)]
  exact A.fib_eq_box_fib_of_disjoint D D' D'' I I' hI' wy wf ⟨funext fun v => (hg' v).trans (hg v).symm,
    funext fun v => (hg'' v).trans (hg v).symm⟩ (congrFun hz'') _ (zero_one_ne_zero ℚ)

theorem sum_inner_le_inner_threeNodeFiber {f : Fin 3 → A.M.F} {ρ : ℕ} (hf : ∀ v, HarderNarasimhan.IsIntegerLabel (f v) ρ) (u : A.M.F) :
    ∑ v, HCone.ip (f v) u ≤ HCone.ip (threeNodeFiber A f) u := by
  obtain ⟨D, hg, rfl, -⟩ := exists_data (M := A.M) N3_injective (ρ := fun _ => ρ) hf
  rw [threeNodeFiber, hI_eq_fib _ D hg (zero_one_ne_zero ℚ)]
  exact HarderNarasimhan.pos D _ (zero_one_ne_zero ℚ) u

end AbcFoundations.Heights
