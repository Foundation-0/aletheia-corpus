/- Reading edition
Evaluates the value pairing on shifted coordinates as a linear expression and shows curve
relations give roots at points, combining these into the uniform presentation family step.
-/

import P.GeometricBounds.P.PresentationStepStatements
import P.GeometricBounds.S.ShiftedPlanePresentationsAndSeparability

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open Genus2 (SaturatedFiltration)
open LaurentBasics (residualTerm IsPlaneModel2 shift)

private theorem value_shift_eq (pl : PointEvaluationProperties2) {R : Type} [CommRing R] {g : ℕ} {C : SaturatedFiltration R g} (hC : C.IsStandard)
    {p : ℕ → R} (hp : IsPoint2 C p) (k : ℕ) (a : Fin k → R) :
    nonpositiveCoeffPairing p (shift C k a) = p k + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C k a = ((⟨C.f k, mem k⟩ + ∑ j, a j • ⟨C.f j, mem j⟩ : C.ring) : R⸨X⸩) := by
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
    simp only [LaurentBasics.coe_smul4, shift]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hχ, hf]

private theorem isRoot_of_relation {A : Type} [CommRing A] [Algebra ℂ A] {k d : ℕ} (u : WeightedPlaneAndMonicCoefficients k d) (φ f : A)
    (χ : A →ₐ[ℂ] ℂ) (h : residualTerm u.1 φ f = 0) : (u.F (χ φ)).IsRoot (χ f) := by
  have h' := congrArg χ h
  simp only [residualTerm, map_add, map_sub, map_sum, map_smul, map_mul, map_pow, map_zero, smul_eq_mul] at h'
  simp only [WeightedPlaneAndMonicCoefficients.F, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc]
  exact h'

theorem uniform_family_step_holds : UniformFamilyStep := by
  intro e hEnv g n k d P S G M a a' hk hg hd hM hMemS ha ha'
  classical
  let C : P → SaturatedFiltration ℂ g := fun p => (M p).toSaturatedFiltration
  obtain ⟨w, hw₁, hw₂, hwSpec, hw⟩ := e.familySpan g k d P S G C a a' hk hg hd (fun p => ⟨(hM p).1.1, (hM p).2⟩)
    (fun j l => hMemS (Sum.inl (j, l))) ha ha'
  let T : Fin n → P → ℂ := fun i p => nonpositiveCoeffPairing ((M p).val i) (shift (C p) k (a p))
  let Y : Fin n → P → ℂ := fun i p => nonpositiveCoeffPairing ((M p).val i) (shift (C p) (k + 1) (a' p))
  have hEntryMem : ∀ i l, (fun p => (M p).val i l) ∈ S := fun i l => hMemS (Sum.inr (i, l))
  have hT : ∀ i, T i ∈ S := fun i => by
    have : T i = fun p => (M p).val i k + ∑ j, a p j * (M p).val i j := funext fun p =>
      value_shift_eq e.points (hM p).1.1 ((hM p).1.2 i) k (a p)
    rw [this]
    have hs : (∑ j : Fin k, (fun p => a p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha j) (hEntryMem i j)
    convert S.add_mem (hEntryMem i k) hs using 1
    funext p
    simp [Finset.sum_apply]
  have hY : ∀ i, Y i ∈ S := fun i => by
    have : Y i = fun p => (M p).val i (k + 1) + ∑ j, a' p j * (M p).val i j := funext fun p =>
      value_shift_eq e.points (hM p).1.1 ((hM p).1.2 i) (k + 1) (a' p)
    rw [this]
    have hs : (∑ j : Fin (k + 1), (fun p => a' p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha' j) (hEntryMem i j)
    convert S.add_mem (hEntryMem i (k + 1)) hs using 1
    funext p
    simp [Finset.sum_apply]
  let u : P → MarkedPlanePresentation k d n := fun p => (w p, fun i => (T i p, Y i p))
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ : P => ℂ) p).comp S.val.toRingHom
  obtain ⟨Θ, hΘ⟩ := hEnv k hk
  let τ : Fin n → S := fun i => MvPolynomial.aeval
    (fun o : Option (BelowDiagonalPairs k) => o.elim (⟨T i, hT i⟩ : S) fun q => (⟨fun p => (w p).1 q, hw₁ q⟩ : S)) Θ
  have hτ : ∀ i p, (τ i).1 p = MvPolynomial.aeval (fun o : Option (BelowDiagonalPairs k) => o.elim (T i p) (w p).1) Θ := by
    intro i p
    change ev p (τ i) = _
    dsimp only [τ]
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext o
    cases o <;> rfl
  let θ : S := ⟨_, hwSpec⟩ * ((∏ i, τ i) * ∏ q ∈ Finset.univ.offDiag, ((⟨T q.1, hT q.1⟩ : S) - ⟨T q.2, hT q.2⟩))
  have hθ : ∀ p, θ.1 p = (monicPolyOfCoeffs (w p).2).discr * ((∏ i, (τ i).1 p) * ∏ q ∈ Finset.univ.offDiag, (T q.1 p - T q.2 p)) := by
    intro p
    change ev p θ = _
    simp only [θ, map_mul, map_prod, map_sub]
    rfl
  refine ⟨u, θ, τ, hw₁, hw₂, fun i => ⟨hT i, hY i⟩, fun p => ?_⟩
  have hStd : (C p).IsStandard := (hM p).1.1
  obtain ⟨φ, hφ, -⟩ := e.coordinateData3.exists_shift_weighted_dist_le hStd hg (a p)
  obtain ⟨f, hf, -⟩ := e.coordinateData3.exists_shift_weighted_dist_le hStd (hg.trans k.le_succ) (a' p)
  have hRel : IsPlaneModel2 φ f (w p) := (hw p φ f hφ hf (w p)).2 rfl
  have hIsRoot : ∀ i, ((w p).F (T i p)).IsRoot (Y i p) := fun i => by
    obtain ⟨⟨χ, hχ⟩, -⟩ := (e.points ℂ g (C p) hStd).2 _ ((hM p).1.2 i)
    have h := isRoot_of_relation (w p) φ f χ hRel.2.2.1
    rwa [hχ, hχ, hφ, hf] at h
  have hSepIff : (w p).Good ↔ (monicPolyOfCoeffs (w p).2).Separable :=
    ⟨fun h => h.2, (e.coordinateRelations (C p).ring g k d φ f (w p) (e.coordinates3.1 g (C p) hStd) hk hRel).2.1⟩
  have hsep : ∀ i, (τ i).1 p ≠ 0 ↔ ((w p).F (T i p)).Separable := fun i => by
    rw [hτ]
    exact hΘ d (w p) (T i p)
  refine ⟨fun v => ⟨fun hWitness => ?_, fun hWitness => ?_⟩, ?_, fun i => ⟨hIsRoot i, hsep i⟩⟩
  · obtain ⟨hv₁, hv₂⟩ := hWitness
    refine Prod.ext ((hw p φ f hφ hf v.1).1 (hv₁ φ f hφ hf)) (funext fun i => ?_)
    exact hv₂ i
  · subst hWitness
    exact ⟨fun φ' f' hφ' hf' => (hw p φ' f' hφ' hf' (w p)).2 rfl, fun i => rfl⟩
  · rw [hθ, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
      ← LaurentBasics.monicPolynomial_separable_iff, ← hSepIff]
    simp only [MarkedPlanePresentation.Good, u, WeightedPlaneAndMonicCoefficients.separableRootLocus, Set.mem_univ, true_and, Finset.mem_univ, forall_const,
      Finset.mem_offDiag, sub_ne_zero, hsep]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => ⟨h₂ i, hIsRoot i⟩, fun i j hij => by_contra fun h => h₃ (i, j) h hij⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => (h₂ i).1, fun q hq h => hq (h₃ h)⟩

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
