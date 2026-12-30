module

public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
public import AbcConjecture.Foundations.Places
import AbcConjecture.Foundations.Places.Words
import AbcConjecture.Foundations.JetTheory.PartyGradings.VariableFiltrations

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

theorem hI_eq_fib {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} (hM : M.mass = 1) {k : ℕ} (D : HarderNarasimhan.Data M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = HarderNarasimhan.nodeMat (N v)) {s : K × K} (hs : s ≠ 0) :
    hI hM N D.z s = (D.h hM).fib s :=
  hI_eq hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def gz3 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem nodeMat_eq_cast_integerNodeMatrix (K : Type) [Field K] (v : Fin 3) : HarderNarasimhan.nodeMat (N3 K v) = intCastMatrix₂ K (gz3 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [N3, HarderNarasimhan.nodeMat, gz3, intCastMatrix₂]
theorem det_integerNodeMatrix (v : Fin 3) : (gz3 v).det = 1 := by
  fin_cases v <;> simp [gz3]
theorem supNorm_integerNodeMatrix_le_one (v : Fin 3) : supNorm (gz3 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [gz3]
theorem zero_one_ne_zero (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : Arith} {Γ : Type} {Z : NameSampleSpace → Γ} {I : Finset Name} {l : ℝ≥0} {ρ : ℕ}
theorem redF_label_eq_label_res (P : Nat.Primes) (h : Loc Z) : A.reduceFiltration P (lab A.toLeveledPartitionPartyModel l Z) = lab (A.res P) l Z := by
  rw [lab, Arith.reduceFil_smul, Arith.redF_F_eq_res_F P (JetTheory.plus_F h), lab]
theorem reduction_roundClip (P : Nat.Primes) (y : A.M.F) : A.reduceFiltration P (rc ρ y) = rc ρ (A.reduceFiltration P y) := by
  rw [rc, rc, Arith.reduceFil_clip, Arith.reduceFil_round]

theorem roundedClippedLabel_step_finite {d : Degree A} {C : ℝ} (hA : d.HeightLaws C) (hl : l ≠ 0) (h : DependsOn Z (I : Set Name)) :
    A.Fin' (rc ρ (lab A.toLeveledPartitionPartyModel l Z)) ∧
    d.D (rc ρ (lab A.toLeveledPartitionPartyModel l Z)) ≤ C * (HCone.nrm (lab A.toLeveledPartitionPartyModel l Z) + 1) ∧
    ∀ a, PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) Unit ((rc ρ (lab A.toLeveledPartitionPartyModel l Z)).step a) := by
  have on := LeveledPartitionParty.isOn_F (JetTheory.dependsOn_iff_on.1 h)
  have on' := on.scale (ξ := l) (by positivity)
  rw [lab, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.partitionHeightBound _ 1 0 one_pos ρ ⟨I, on'⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [rc, Fil.step_clip_eq_ite]
  split_ifs
  exacts [PP.Word.top _, .gen ⟨_, _, ⟨I, on'⟩, on', rfl⟩, .bot _]

theorem finite_roundedClippedLabel {d : Degree A} {C : ℝ} (hA : d.HeightLaws C) (h : Loc Z) : A.Fin' (rc ρ (lab A.toLeveledPartitionPartyModel l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [lab, HCone.zero_smul]
    exact (Arith.Fin'.zero.round 0 one_pos).clip ρ
  · exact (roundedClippedLabel_step_finite hA hl h.choose_spec).1

theorem nrm_hI_le_hS {d : Degree A} {C : ℝ} (hA : d.HeightLaws C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.Fin' (y v))
    (hρ : ∀ v, HarderNarasimhan.IsIntegerLabel (y v) ρ) (P : Nat.Primes) : HCone.nrm (hI A.mass (N3 ℚ) y (0, 1)) ≤
      HCone.nrm (hS (K := AlgebraicClosure (ZMod P)) P (N3 _) (fun v => A.reduceFiltration P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := exists_data (M := A.M) N3_injective (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := exists_data (M := (A.res P).M) N3_injective (ρ := fun _ => ρ)
    fun v => Arith.isIntegerLabel_reduceFil P (hρ v)
  let E : Arith.IntegerNodeData A 3 := ⟨D, gz3, fun v => (hg v).trans (nodeMat_eq_cast_integerNodeMatrix ℚ v), det_integerNodeMatrix, hf, 1, supNorm_integerNodeMatrix_le_one⟩
  obtain ⟨exc, h0, -, hP⟩ := hA.goodReduction E
  have gap := (hP P D' ⟨fun v => (hg' v).trans (nodeMat_eq_cast_integerNodeMatrix _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (zero_one_ne_zero ℚ) (zero_one_ne_zero _)
  rw [← hI_eq_fib _ D' hg' (zero_one_ne_zero _), ← hI_eq_fib _ D hg (zero_one_ne_zero ℚ), hz'] at gap
  rw [hS_eq_hI (A.res P).mass P N3_injective fun v => ⟨ρ, Arith.isIntegerLabel_reduceFil P (hρ v)⟩]
  exact le_of_sq_le_sq (gap.ge.trans' (by linarith [h0 P])) (nrm_nonneg _)

end AbcFoundations.Heights
