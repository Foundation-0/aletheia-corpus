module

public import AbcConjecture.Foundations.JetTheory.Lifts.Shadow
public import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Exchange

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Step
open HCone LeaveOne

section Field
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k m : ℕ}

def integralNodeMatrix (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem nodeMat_succNode (i : Fin (m + 1)) : HarderNarasimhan.nodeMat (succNode K i : OnePoint K) = intCastMatrix₂ K (integralNodeMatrix i) := by
  rw [nodeMat_coe]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [integralNodeMatrix, succNode]

theorem supNorm_integralNodeMatrix_le (i : Fin (m + 1)) : supNorm (integralNodeMatrix i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [integralNodeMatrix]
  omega

theorem off_indData {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (indData c h U).Off (x, 1) :=
  ⟨pt_ne_zero x, fun v => by simpa [HarderNarasimhan.Data.lin, indData, nodeMat_coe, ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem loFib_off [Infinite K] (hM : M.mass = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    loFib hM ν ϑ r z σ x = (ϑ • (indData _ h (lab ϑ r z σ)).fib (x, 1)).addConst (-(r * ϑ)) := by
  rw [loFib_good hM h, ← HarderNarasimhan.Data.hnCurve_fiber_of_off _ (off_indData h _ hx)]

theorem g_ind {W : LeveledPartitionPartyModel K} (g : Ren) (z : W.M.F) (a : ℝ) :
    Fil.ind ((g • z).step a) = g • (Fil.ind (z.step a) : W.M.F) :=
  (Fil.mapVal_ind _ (W.act_length g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : Arith} {d : Degree A} {C : ℝ} {k m : ℕ}

theorem exists_zData {σ : Fin k → Fin (m + 1)} (h : Function.Injective (succNode ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.Fin' (Fil.ind (U v))) :
    ∃ E : Arith.IntegerNodeData A k, E.toData = indData _ h U ∧ E.H = m + 1 ∧ ∀ v, E.gz v = integralNodeMatrix (σ v) :=
  ⟨{ toData := indData _ h U
     gz := fun v => integralNodeMatrix (σ v)
     cast := fun v => nodeMat_succNode (σ v)
     one := fun v => by simp [integralNodeMatrix]
     fin := hU
     H := m + 1
     bound := fun v => supNorm_integralNodeMatrix_le (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → Ren) {σ : Fin (2 * r) → Fin (m + 1)}

theorem height_labels (hA : HeightLaws d C) (hϑ : 0 < ϑ) (fin : A.Fin' z₀) (mesh : OnMesh z₀ ϑ (r * ϑ)) :
    (∀ v, A.Fin' (Fil.ind (lab ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (Fil.ind (lab ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := D_mesh hA fin (show (0 : ℝ) < ϑ from hϑ) mesh
  simp only [lab, loStep, g_ind]
  exact ⟨fun v => (h₁ _).mv _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.D_mv _ (h₁ _)⟩

theorem height_loFib (hA : HeightLaws d C) (hϑ : 0 < ϑ) (fin : A.Fin' z₀) (mesh : OnMesh z₀ ϑ (r * ϑ))
    (h : Function.Injective (succNode ℚ ∘ σ)) :
    A.Fin' (loFib A.mass (succNode ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (loFib A.mass (succNode ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := height_labels g (σ := σ) hA hϑ fin mesh
  obtain ⟨E, hE, hH, -⟩ := exists_zData h h₁
  have off : ∀ v, (0 : ℚ) ≠ succNode ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : qq (0, 1) = (0, 1) := by simp [qq]
  have RR : E.RR = 2 * r := by simp [hE, HarderNarasimhan.Data.RR, indData]
  have f0 := hA.fiberHeight E (0, 1) isCoprime_one_right (by rw [point, hE]; exact off_indData h _ off)
  rw [loFib_off A.mass h off, d.D_smul]
  refine ⟨((Arith.fin_fib _ h₁ _).smul _).addConst _, ?_⟩
  rw [point, RR, hH, hE] at f0
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (f0.trans_eq ?_) ϑ.2
  simp [ht, indData]

theorem dist_red_loFib (P : Nat.Primes) (h : Function.Injective (succNode ℚ ∘ σ))
    (h' : Function.Injective (succNode (Kbar P) ∘ σ)) {E : Arith.IntegerNodeData A (2 * r)}
    (hE : E.toData = indData _ h (lab ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.gz v = integralNodeMatrix (σ v)) {δ : ℝ}
    (hδ : ∀ E' : HarderNarasimhan.Data (A.res P).M (2 * r), E.IsRed P E' → ∀ x : ℤ × ℤ, E'.Off (x.1, x.2) →
      dist (A.reduceFiltration P (E.fib (qq x))) (E'.fib (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v, (x : Kbar P) ≠ succNode _ (σ v)) :
    dist (A.reduceFiltration P (loFib A.mass (succNode ℚ) ϑ r (fun i => g i • z₀) σ x))
      (loFib (A.res P).mass (succNode _) ϑ r (fun i => g i • A.reduceFiltration P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ succNode ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.IsRed P (indData _ h' (lab ϑ r (fun i => g i • A.reduceFiltration P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ nodeMat_succNode (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [indData, lab, loStep, Arith.reduceFil_ind, ← reduction_smul, Arith.reduceFil_step]
  have key := hδ _ red (x, 1) (by simpa using off_indData h' _ hx)
  rw [loFib_off _ h off, loFib_off _ h' hx, Arith.reduceFil_addConst, Arith.reduceFil_smul, Fil.dist_addConst,
    HCone.dist_smul]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [qq, hE] using key

end AbcFoundations.JetTheory.Step
