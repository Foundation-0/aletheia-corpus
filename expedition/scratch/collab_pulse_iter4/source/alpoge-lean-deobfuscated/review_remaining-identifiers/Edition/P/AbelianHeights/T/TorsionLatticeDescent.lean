/- Reading edition
Use symmetry and scaling of the period lattice together with the theta evaluation hypotheses to express
the target theta function field as the linearly disjoint compositum of the fixed subfields over ℚ̄.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Filter

namespace CompositumStatement

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem smul_remaining_condition_eq (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • remaining_condition τ q = remaining_condition τ fun j => c * q j := by
  simp only [remaining_condition, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem remaining_condition_neg (q : Fin g ⊕ Fin g → ℚ) : remaining_condition τ (fun j => -q j) = -remaining_condition τ q := by
  simp only [remaining_condition, ← Matrix.mulVec_neg]
  congr 1
  funext j
  simp

theorem lattice_neg {M : ℕ} {p : Fin g → ℂ} (h : IsComplexStructure τ M p) : IsComplexStructure τ M (-p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨-n, ?_⟩
  rw [← remaining_condition_neg]
  congr 1
  funext j
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem lattice_sub_comm {M : ℕ} {p q : Fin g → ℂ} : IsComplexStructure τ M (p - q) ↔ IsComplexStructure τ M (q - p) :=
  ⟨fun h => neg_sub p q ▸ lattice_neg h, fun h => neg_sub q p ▸ lattice_neg h⟩

theorem lattice_smul_iff {c : ℕ} (hc : 0 < c) {p : Fin g → ℂ} : IsComplexStructure τ c ((c : ℂ) • p) ↔ IsComplexStructure τ 1 p := by
  have key : ∀ n : Fin g ⊕ Fin g → ℤ, (c : ℂ) • remaining_condition τ (fun j => ((1 : ℕ) : ℚ) * n j) = remaining_condition τ fun j => (c : ℚ) * n j :=
    fun n => by
      have := smul_remaining_condition_eq (τ := τ) (c : ℚ) fun j => (n j : ℚ)
      simp only [Rat.cast_natCast] at this
      simpa only [Nat.cast_one, one_mul] using this
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, smul_right_injective (Fin g → ℂ) (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0) ?_⟩
    simp only
    rw [hn, key]
  · rintro ⟨n, rfl⟩
    exact ⟨n, key n⟩

end CompositumStatement

open CompositumStatement in
public theorem torsion_descent_holds : thetaTranslationAssemblyStep := by
  intro hGalois hPointBounds hLocal hRepr hThetaEvalProps hFixed
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ J _ Λ G F g' R hR W T Ψ _ _ x' hT hG hRange hREven hWAlg hx' hEval8
  obtain ⟨-, -, hExistsSymm, -⟩ := hPointBounds g M hM τ hEven hAlg
  obtain ⟨hReprFst, hReprSnd⟩ := hRepr g M hM τ hEven hAlg E x hx
  obtain ⟨hCountablePsi, hGenericEvalPsi⟩ := hRepr g' R hR W hREven hWAlg Ψ x' hx'
  haveI : Countable E := hReprFst
  haveI : Countable Ψ := hCountablePsi
  have hRNe : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  let T' : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ) := (R : ℂ) • T.toLinearMap
  have hT' : ∀ z, T' z = (R : ℂ) • T z := fun z => rfl
  have hLattice : ∀ j p, IsComplexStructure τ M p → Λ j p := by
    rintro j p ⟨n, hn⟩
    have hMNe : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine (hG j p).2 ⟨fun k => M * M * n k, ?_, ?_⟩
    · rw [hn]
      congr 1
      funext k
      push_cast
      field_simp
    · have h0 : (fun k => (((M * M * n k : ℤ)) : ZMod (M ^ 2))) = 0 := by
        funext k
        have : ((M ^ 2 : ℕ) : ZMod (M ^ 2)) = 0 := ZMod.natCast_self _
        rw [Pi.zero_apply]
        push_cast at this ⊢
        rw [← sq, this, zero_mul]
      rw [h0]
      exact zero_mem _
  have hMapTheta : ∀ z : J → Fin g → ℂ, (∀ j, IsComplexStructure τ M (z j)) → IsComplexStructure W R (T' z) := fun z hz => by
    rw [hT']
    exact (lattice_smul_iff hR).2 ((hEval8 z).2 fun j => hLattice j _ (hz j))
  let e : (J → Fin g → ℂ) ≃ₜ (Unit → Fin g' → ℂ) :=
    (T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.smulOfNeZero (R : ℂ) hRNe)).trans
      (Homeomorph.funUnique Unit (Fin g' → ℂ)).symm
  have he : ∀ z, e z () = T' z := fun z => rfl
  have hgen : ∀ᶠ z in residual (J → Fin g → ℂ), (∃ ev : J → E →ₐ[AlgebraicNumbers3] ℂ, (∀ j, IsScaledThetaEvaluation τ x (z j) (ev j)) ∧
      AreLinearlyDisjointEmbeddings (E := fun _ => E) ev) ∧ ∃ evalHom15 : Ψ →ₐ[AlgebraicNumbers3] ℂ, IsScaledThetaEvaluation W x' (T' z) evalHom15 := by
    refine (hReprSnd J).and ?_
    have hW' := hGenericEvalPsi Unit
    rw [← e.residual_map_eq] at hW'
    exact (Filter.eventually_map.1 hW').mono fun z ⟨ev, hWitness, _⟩ => ⟨ev (), he z ▸ hWitness ()⟩
  obtain ⟨z, ⟨ev, hWitness, hind⟩, evalHom15, hv'⟩ := (dense_of_mem_residual hgen).nonempty
  have hinj : Function.Injective evalHom15 := (evalHom15 : Ψ →+* ℂ).injective
  have key : ∀ σ : ℂ ≃ₐ[AlgebraicNumbers3] ℂ, (∀ y, σ (evalHom15 y) = evalHom15 y) ↔ ∀ j (f : F j), σ (ev j f) = ev j f := by
    intro σ
    choose w hw using fun j => hExistsSymm σ (z j)
    have hSymm4 : HasLabelSymmetry W R σ (T' z) (T' w) := hLocal g M hM τ hEven hAlg g' R W J T' hR hREven hWAlg hMapTheta σ z w hw
    obtain ⟨-, hVMem, hvp, -⟩ := hThetaEvalProps g' R hR W hREven hWAlg Ψ x' hx' (T' z) evalHom15 hv'
    have hq : IsScaledThetaEvaluation W x' (T' w) ((σ : ℂ →ₐ[AlgebraicNumbers3] ℂ).comp evalHom15) := (hVMem σ (T' w)).1 hSymm4
    have h1 : (∀ y, σ (evalHom15 y) = evalHom15 y) ↔ IsComplexStructure W R (T' w - T' z) := by
      constructor
      · intro h
        have hc : (σ : ℂ →ₐ[AlgebraicNumbers3] ℂ).comp evalHom15 = evalHom15 := AlgHom.ext h
        rw [hc] at hq
        exact lattice_sub_comm.1 ((hvp (T' w)).1 hq)
      · intro h y
        have hq' : IsScaledThetaEvaluation W x' (T' w) evalHom15 := (hvp (T' w)).2 (lattice_sub_comm.1 h)
        obtain ⟨huniq, -⟩ := hThetaEvalProps g' R hR W hREven hWAlg Ψ x' hx' (T' w) evalHom15 hq'
        exact AlgHom.congr_fun (huniq _ hq) y
    have h2 : IsComplexStructure W R (T' w - T' z) ↔ ∀ j, Λ j (w j - z j) := by
      rw [← map_sub, hT', lattice_smul_iff hR, hEval8]
      rfl
    refine h1.trans (h2.trans (forall_congr' fun j => ?_))
    refine (hFixed g M hM τ hEven hAlg E x hx Θ (Λ j) (G j) (z j) (ev j) σ (w j) hT (hG j) (hWitness j) (hw j)).symm.trans ?_
    constructor
    · intro h f
      exact h f ((hRange j f).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (hRange j y).2 hy
      exact h f
  have hEvRange : ∀ j (f : F j), ev j f ∈ evalHom15.range := fun j f =>
    (hGalois Ψ evalHom15).1 (ev j f) fun σ hσ => (key σ).1 hσ j f
  let i : ∀ j, F j →ₐ[AlgebraicNumbers3] Ψ := fun j =>
    (AlgEquiv.ofInjective evalHom15 hinj).symm.toAlgHom.comp (((ev j).comp (F j).val).codRestrict evalHom15.range (hEvRange j))
  have hi : ∀ j f, evalHom15 (i j f) = ev j f := fun j f => by
    rw [← AlgEquiv.ofInjective_apply evalHom15 hinj (i j f)]
    show ((AlgEquiv.ofInjective evalHom15 hinj) ((AlgEquiv.ofInjective evalHom15 hinj).symm ⟨ev j f, hEvRange j f⟩) : ℂ) = ev j f
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨i, ?_, ?_⟩
  · intro j n y hy
    have hLinIndep : LinearIndependent AlgebraicNumbers3 ((F j).val.toLinearMap ∘ y) :=
      hy.map' _ (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have hE := hind j n _ hLinIndep
    rw [linearIndependent_iff'] at hE ⊢
    intro s c hs k hk
    have hmem : ∀ b ∈ IntermediateField.adjoin AlgebraicNumbers3 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j')),
        evalHom15 b ∈ IntermediateField.adjoin AlgebraicNumbers3 (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) := by
      intro b hb
      have hb' : evalHom15 b ∈ (IntermediateField.adjoin AlgebraicNumbers3 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))).map evalHom15 :=
        ⟨b, hb, rfl⟩
      rw [IntermediateField.adjoin_map] at hb'
      refine IntermediateField.adjoin.mono _ _ _ ?_ hb'
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_range] at ha ⊢
      obtain ⟨j', hj', f, rfl⟩ := ha
      exact ⟨j', hj', f, (hi j' f).symm⟩
    have := hE s (fun k => ⟨evalHom15 (c k), hmem _ (c k).2⟩) (by
      have h := congrArg evalHom15 hs
      simp only [map_sum, map_zero, Function.comp_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, Algebra.smul_def, map_mul, hi]
      rfl) k hk
    have h0 := congrArg Subtype.val this
    exact Subtype.ext (hinj (by simpa using h0))
  · refine eq_top_iff.2 fun a _ => ?_
    set Φ := IntermediateField.adjoin AlgebraicNumbers3 (⋃ j, Set.range (i j))
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (hGalois Φ (evalHom15.comp Φ.val)).1 (evalHom15 a) fun σ hSigmaFix => by
      have hfix : ∀ j (f : F j), σ (ev j f) = ev j f := fun j f => by
        have := hSigmaFix ⟨i j f, IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, f, rfl⟩)⟩
        simpa only [AlgHom.comp_apply, IntermediateField.val_mk, hi] using this
      exact (key σ).2 hfix a
    have : (φ : Ψ) = a := hinj hφ
    exact this ▸ φ.2

end ArithmeticCore.AbelianHeights2.Dual
