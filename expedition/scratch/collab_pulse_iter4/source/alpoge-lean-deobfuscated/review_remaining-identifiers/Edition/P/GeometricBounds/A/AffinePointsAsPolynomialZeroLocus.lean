/- Reading edition
Proves that evaluation on algebra generators embeds complex points as the closed locus cut
out by all polynomial relations among the generators.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Set

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

private lemma val_eq_apply_of_mem3 [Algebra k ℂ] {A : Subalgebra k K} (φ : ComplexPoint A) {s : K} (hs : s ∈ A) :
    φ.val s = (show A →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [ComplexPoint.val, hs]

private lemma val_zero_of_not_mem [Algebra k ℂ] {A : Subalgebra k K} (φ : ComplexPoint A) {s : K} (hs : s ∉ A) :
    φ.val s = 0 := by
  simp [ComplexPoint.val, hs]

private def aevalToAdjoin (x : ι → K) : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) :=
  MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private lemma coe_eval_at_generators (x : ι → K) (h : MvPolynomial ι k) :
    (aevalToAdjoin x h : K) = MvPolynomial.aeval x h := by
  rw [aevalToAdjoin, ← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
  rfl

private lemma eval_at_generators_surjective (x : ι → K) : Function.Surjective (aevalToAdjoin (k := k) x) := by
  intro y
  have hy : (y : K) ∈ (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact y.2
  obtain ⟨h, hh⟩ := hy
  exact ⟨h, Subtype.ext ((coe_eval_at_generators x h).trans hh)⟩

private lemma val_aeval_adjoin [Algebra k ℂ] (x : ι → K) (φ : ComplexPoint (Algebra.adjoin k (range x))) (h : MvPolynomial ι k) :
    φ.val (MvPolynomial.aeval x h) = MvPolynomial.aeval (ComplexPoint.evalFamily x φ) h := by
  have hm : MvPolynomial.aeval x h ∈ Algebra.adjoin k (range x) := by
    rw [← coe_eval_at_generators]; exact (aevalToAdjoin x h).2
  rw [val_eq_apply_of_mem3 φ hm]
  have : (⟨MvPolynomial.aeval x h, hm⟩ : Algebra.adjoin k (range x)) = aevalToAdjoin x h :=
    Subtype.ext (coe_eval_at_generators x h).symm
  rw [this, aevalToAdjoin, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f => MvPolynomial.aeval f h) (funext fun i => (val_eq_apply_of_mem3 φ _).symm)

private lemma continuous_aeval_complex [Algebra k ℂ] (h : MvPolynomial ι k) :
    Continuous fun v : ι → ℂ => MvPolynomial.aeval v h := by
  have : (fun v : ι → ℂ => MvPolynomial.aeval v h) =
      fun v => MvPolynomial.eval v (MvPolynomial.map (algebraMap k ℂ) h) := by
    funext v; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rw [this]; exact MvPolynomial.continuous_eval _

theorem closed_embedding_and_range_of_adjoin : CharacterSpaceClosedEmbedding := by
  intro k K ι _ _ _ _ A x hA
  subst hA
  classical
  let pre : K → MvPolynomial ι k := fun s =>
    if hs : s ∈ Algebra.adjoin k (range x) then (eval_at_generators_surjective (k := k) x ⟨s, hs⟩).choose else 0
  let G : (ι → ℂ) → K → ℂ := fun v s =>
    if s ∈ Algebra.adjoin k (range x) then MvPolynomial.aeval v (pre s) else 0
  have hG : Continuous G := by
    refine continuous_pi fun s => ?_
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]; exact continuous_aeval_complex _
    · simp only [G, hs, ite_false]; exact continuous_const
  have hChartEval : ∀ φ : ComplexPoint (Algebra.adjoin k (range x)), G (ComplexPoint.evalFamily x φ) = fun s => φ.val s := by
    intro φ; funext s
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]
      rw [← val_aeval_adjoin]
      congr 1
      have := (eval_at_generators_surjective (k := k) x ⟨s, hs⟩).choose_spec
      simp only [pre, hs, ↓reduceDIte]
      rw [← coe_eval_at_generators, this]
    · simp only [G, hs, ite_false]; exact (val_zero_of_not_mem φ hs).symm
  have hind : Topology.IsInducing (fun φ : ComplexPoint (Algebra.adjoin k (range x)) => fun s => φ.val s) :=
    ⟨rfl⟩
  have hcont : Continuous (ComplexPoint.evalFamily x : ComplexPoint (Algebra.adjoin k (range x)) → ι → ℂ) :=
    continuous_pi fun i => (continuous_apply (x i)).comp hind.continuous
  have hinj : Function.Injective (ComplexPoint.evalFamily x : ComplexPoint (Algebra.adjoin k (range x)) → ι → ℂ) := by
    intro φ ψ e
    have hWitness := congrArg G e
    rw [hChartEval, hChartEval] at hWitness
    refine AlgHom.ext fun y => ?_
    have := congrFun hWitness y
    rwa [val_eq_apply_of_mem3 φ y.2, val_eq_apply_of_mem3 ψ y.2] at this
  have hrange : range (ComplexPoint.evalFamily x : ComplexPoint (Algebra.adjoin k (range x)) → ι → ℂ) =
      {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} := by
    ext v
    constructor
    · rintro ⟨φ, rfl⟩ h hh
      rw [← val_aeval_adjoin, hh, val_eq_apply_of_mem3 φ (Subalgebra.zero_mem _)]
      exact map_zero (show Algebra.adjoin k (range x) →ₐ[k] ℂ from φ)
    · intro hWitness
      have hKerEval : ∀ h ∈ RingHom.ker (aevalToAdjoin (k := k) x), MvPolynomial.aeval v h = 0 := by
        intro h hh
        apply hWitness
        rw [← coe_eval_at_generators, RingHom.mem_ker.mp hh]; rfl
      let φ : ComplexPoint (Algebra.adjoin k (range x)) :=
        (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) hKerEval).comp
          (Ideal.quotientKerAlgEquivOfSurjective (eval_at_generators_surjective (k := k) x)).symm.toAlgHom
      refine ⟨φ, funext fun i => ?_⟩
      have hx : (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range x)) =
          aevalToAdjoin x (MvPolynomial.X i) := by
        rw [aevalToAdjoin, MvPolynomial.aeval_X]
      simp only [ComplexPoint.evalFamily]
      rw [val_eq_apply_of_mem3 φ (Algebra.subset_adjoin ⟨i, rfl⟩), hx]
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.Quotient.liftₐ_apply]
      exact MvPolynomial.aeval_X v i
  have hclosed : IsClosed (range (ComplexPoint.evalFamily x : ComplexPoint (Algebra.adjoin k (range x)) → ι → ℂ)) := by
    rw [hrange]
    have : {v : ι → ℂ | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} =
        ⋂ h : MvPolynomial ι k, ⋂ _ : MvPolynomial.aeval x h = 0, {v | MvPolynomial.aeval v h = 0} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_eq (continuous_aeval_complex h) continuous_const
  have hEvalInducing : Topology.IsInducing (ComplexPoint.evalFamily x : ComplexPoint (Algebra.adjoin k (range x)) → ι → ℂ) :=
    Topology.IsInducing.of_comp hcont hG (by
      have : G ∘ ComplexPoint.evalFamily x = fun φ : ComplexPoint (Algebra.adjoin k (range x)) => fun s => φ.val s :=
        funext hChartEval
      rw [this]; exact hind)
  exact ⟨⟨⟨hEvalInducing, hinj⟩, hclosed⟩, hrange⟩

end ArithmeticCore.MilnorWood2.ArithmeticModel
