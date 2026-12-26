/- Reading edition
Uses compatibility of polynomial evaluation with algebra maps and strict derivatives of
polynomial systems with identity auxiliary Jacobian to obtain local coordinate
homeomorphisms.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Set Topology

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open Hyperbolic2 (ComplexVec)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem val_coe_eq_apply2 {A : Subalgebra k K} (φ : ComplexPoint A) (a : A) :
    φ.val (a : K) = (show A →ₐ[k] ℂ from φ) a := by
  unfold ComplexPoint.val
  simp [a.2]

private theorem aeval_coordinates_eq_val {A : Subalgebra k K} {σ : Type} (x : σ → K) (hx : ∀ s, x s ∈ A)
    (φ : ComplexPoint A) (P : MvPolynomial σ k) :
    MvPolynomial.aeval (ComplexPoint.evalFamily x φ) P = φ.val (MvPolynomial.aeval x P) := by
  let xA : σ → A := fun s => ⟨x s, hx s⟩
  have h : MvPolynomial.aeval x P = ((MvPolynomial.aeval xA P : A) : K) := by
    rw [← A.val_apply, MvPolynomial.comp_aeval_apply]
    rfl
  rw [h, val_coe_eq_apply2, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun v => MvPolynomial.aeval v P) (funext fun s => val_coe_eq_apply2 φ (xA s))

private theorem hasStrictFDerivAt_mvPolynomial_aeval {σ : Type} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ k) (w : σ → ℂ) :
    HasStrictFDerivAt (fun u : σ → ℂ => MvPolynomial.aeval u P)
      (∑ s, MvPolynomial.aeval w (MvPolynomial.pderiv s P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) s) w := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using hasStrictFDerivAt_const (algebraMap k ℂ a) w
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hasStrictFDerivAt_apply i w)
    convert h using 1
    · funext u
      simp
    · ext v
      simp [Derivation.leibniz, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        apply_ite (MvPolynomial.aeval w), mul_left_comm, mul_comm]

private theorem local_homeomorph_of_identity_jacobian {A : Subalgebra k K} {n M : ℕ} (z : Fin n → K)
    (x : Fin M → K) (hA : ∀ s, Sum.elim z x s ∈ A) (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k)
    (g : MvPolynomial (Fin n ⊕ Fin M) k)
    (hf : ∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0)
    (hg : MvPolynomial.aeval (Sum.elim z x) g = 1)
    (hrel : ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f))
    (hEmbedding : IsEmbedding (ComplexPoint.evalFamily (Sum.elim z x) : ComplexPoint A → Fin n ⊕ Fin M → ℂ))
    (hrange : range (ComplexPoint.evalFamily (Sum.elim z x) : ComplexPoint A → Fin n ⊕ Fin M → ℂ) =
      {v | ∀ h : MvPolynomial (Fin n ⊕ Fin M) k, MvPolynomial.aeval (Sum.elim z x) h = 0 →
        MvPolynomial.aeval v h = 0}) :
    IsLocalHomeomorph (ComplexPoint.evalFamily z : ComplexPoint A → ComplexVec n) := by
  classical
  let e : ComplexPoint A → Fin n ⊕ Fin M → ℂ := ComplexPoint.evalFamily (Sum.elim z x)
  have hEvalChart : ∀ (φ : ComplexPoint A) (P : MvPolynomial (Fin n ⊕ Fin M) k),
      MvPolynomial.aeval (e φ) P = φ.val (MvPolynomial.aeval (Sum.elim z x) P) :=
    fun φ P => aeval_coordinates_eq_val _ hA φ P
  have hValZero : ∀ φ : ComplexPoint A, φ.val 0 = 0 := fun φ =>
    (val_coe_eq_apply2 φ 0).trans (map_zero (show A →ₐ[k] ℂ from φ))
  have hValOne : ∀ φ : ComplexPoint A, φ.val 1 = 1 := fun φ =>
    (val_coe_eq_apply2 φ 1).trans (map_one (show A →ₐ[k] ℂ from φ))
  have hmem : ∀ w : Fin n ⊕ Fin M → ℂ, (∀ j, MvPolynomial.aeval w (f j) = 0) →
      MvPolynomial.aeval w g ≠ 0 → w ∈ range e := by
    intro w hw hwEq
    rw [hrange]
    intro h hh
    have hSpanLeKer : Ideal.span (range f) ≤ RingHom.ker (MvPolynomial.aeval w : _ →ₐ[k] ℂ) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hw j
    have h0 := hSpanLeKer (hrel h hh)
    rw [RingHom.mem_ker, map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hwEq
  let F : (Fin n ⊕ Fin M → ℂ) → Fin n ⊕ Fin M → ℂ := fun u s =>
    Sum.elim (fun i => u (Sum.inl i)) (fun j => MvPolynomial.aeval u (f j)) s
  let ι : ComplexVec n → Fin n ⊕ Fin M → ℂ := fun ζ => Sum.elim ζ fun _ => 0
  have hι : Continuous ι := continuous_pi fun s => by
    rcases s with i | j
    · exact continuous_apply i
    · exact continuous_const
  have hFe : ∀ φ : ComplexPoint A, F (e φ) = ι (ComplexPoint.evalFamily z φ) := fun φ => by
    funext s
    rcases s with i | j
    · rfl
    · change MvPolynomial.aeval (e φ) (f j) = 0
      rw [hEvalChart, (hf j).1, hValZero]
  have hContEval : Continuous fun u : Fin n ⊕ Fin M → ℂ => MvPolynomial.aeval u g :=
    continuous_iff_continuousAt.2 fun u => (hasStrictFDerivAt_mvPolynomial_aeval g u).continuousAt
  refine IsLocalHomeomorph.mk _ fun p => ?_
  have : Nonempty (ComplexPoint A) := ⟨p⟩
  let L : Fin n ⊕ Fin M → (Fin n ⊕ Fin M → ℂ) →L[ℂ] ℂ := Sum.elim
    (fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) (Sum.inl i))
    (fun j => ∑ s, MvPolynomial.aeval (e p) (MvPolynomial.pderiv s (f j)) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ⊕ Fin M => ℂ) s)
  have hL : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (e p) := by
    refine hasStrictFDerivAt_pi.2 fun s => ?_
    rcases s with i | j
    · exact hasStrictFDerivAt_apply (Sum.inl i) (e p)
    · exact hasStrictFDerivAt_mvPolynomial_aeval (f j) (e p)
  have hPderivEval : ∀ j l, MvPolynomial.aeval (e p) (MvPolynomial.pderiv (Sum.inr l) (f j)) =
      if j = l then 1 else 0 := by
    intro j l
    rw [hEvalChart, (hf j).2 l]
    split_ifs
    · exact hValOne p
    · exact hValZero p
  have hinj : Function.Injective (ContinuousLinearMap.pi L) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have hl : ∀ i, h (Sum.inl i) = 0 := fun i => congrFun hh (Sum.inl i)
    funext s
    rcases s with i | j
    · exact hl i
    · have hj := congrFun hh (Sum.inr j)
      simpa [L, Fintype.sum_sum_type, hl, hPderivEval] using hj
  let Le := (LinearEquiv.ofInjectiveEndo (ContinuousLinearMap.pi L :
    (Fin n ⊕ Fin M → ℂ) →ₗ[ℂ] Fin n ⊕ Fin M → ℂ) hinj).toContinuousLinearEquiv
  have hLeEqPi : (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) = ContinuousLinearMap.pi L := by
    ext1 u
    rfl
  have hF : HasStrictFDerivAt F (Le : (Fin n ⊕ Fin M → ℂ) →L[ℂ] Fin n ⊕ Fin M → ℂ) (e p) :=
    hLeEqPi ▸ hL
  let Φ := hF.toOpenPartialHomeomorph F
  have hΦ : ∀ w, Φ w = F w := fun w => congrFun hF.toOpenPartialHomeomorph_coe w
  let S : Set (Fin n ⊕ Fin M → ℂ) := Φ.source ∩ {w | MvPolynomial.aeval w g ≠ 0}
  have hS : IsOpen S := Φ.open_source.inter (isOpen_ne_fun hContEval continuous_const)
  let W : Set (ComplexVec n) := ι ⁻¹' (Φ '' S)
  have hW : IsOpen W := (Φ.isOpen_image_of_subset_source hS inter_subset_left).preimage hι
  have hW' : ∀ ζ ∈ W, Φ.symm (ι ζ) ∈ S ∧ e (Function.invFun e (Φ.symm (ι ζ))) = Φ.symm (ι ζ) ∧
      F (Φ.symm (ι ζ)) = ι ζ := by
    rintro ζ ⟨w, hwMem, hImage21⟩
    have hFw : F w = ι ζ := by rw [← hΦ]; exact hImage21
    rw [← hImage21, Φ.left_inv hwMem.1]
    exact ⟨hwMem, Function.invFun_eq (hmem w (fun j => congrFun hFw (Sum.inr j)) hwMem.2), (hΦ w).symm⟩
  let E : OpenPartialHomeomorph (ComplexPoint A) (ComplexVec n) :=
    { toFun := ComplexPoint.evalFamily z
      invFun := fun ζ => Function.invFun e (Φ.symm (ι ζ))
      source := e ⁻¹' S
      target := W
      map_source' := fun φ hφ => ⟨e φ, hφ, by rw [hΦ, hFe]⟩
      map_target' := fun ζ hζ => by
        change e _ ∈ S
        rw [(hW' ζ hζ).2.1]
        exact (hW' ζ hζ).1
      left_inv' := fun φ hφ => by
        rw [← hFe, ← hΦ, Φ.left_inv hφ.1]
        exact Function.leftInverse_invFun hEmbedding.injective φ
      right_inv' := fun ζ hζ => by
        obtain ⟨-, h1, h2⟩ := hW' ζ hζ
        funext i
        change e (Function.invFun e (Φ.symm (ι ζ))) (Sum.inl i) = ζ i
        rw [h1]
        exact congrFun h2 (Sum.inl i)
      open_source := hS.preimage hEmbedding.continuous
      open_target := hW
      continuousOn_toFun :=
        (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp hEmbedding.continuous).continuousOn
      continuousOn_invFun := by
        rw [hEmbedding.isInducing.continuousOn_iff]
        refine ContinuousOn.congr (Φ.continuousOn_symm.comp hι.continuousOn ?_) fun ζ hζ =>
          (hW' ζ hζ).2.1
        rintro ζ ⟨w, hw, hImage21⟩
        rw [← hImage21]
        exact Φ.map_source hw.1 }
  refine ⟨E, ⟨hF.mem_toOpenPartialHomeomorph_source, ?_⟩, fun _ _ => rfl⟩
  change MvPolynomial.aeval (e p) g ≠ 0
  rw [hEvalChart, hg, hValOne]
  exact one_ne_zero

theorem coordinate_local_homeomorph_reduction : CoordinateLocalHomeomorphReduction := by
  intro hGridEval hSpace k K _ _ _ _ n d y A _ z a hfg hRecover hProdDenLe
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨t, ht⟩ := hfg
  let x : Fin t.card → K := fun j => (t.equivFin.symm j : K)
  have hrx : range x = (t : Set K) := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact (t.equivFin.symm j).2
    · intro hw
      exact ⟨t.equivFin ⟨w, hw⟩, by simp [x]⟩
  have hzMem : ∀ i, z i ∈ A := fun i => (hRecover.2.mem i).1
  have hxA : ∀ j, x j ∈ A := fun j => ht ▸ Algebra.subset_adjoin (t.equivFin.symm j).2
  have hadj : Algebra.adjoin k (range (Sum.elim z x)) = A := by
    rw [Set.Sum.elim_range, hrx]
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | hw)
      · exact hzMem i
      · exact ht ▸ Algebra.subset_adjoin hw
    · rw [← ht]
      exact Algebra.adjoin_mono subset_union_right
  obtain ⟨f, g, hf, hg, hrel⟩ :=
    hGridEval k K n t.card A z x hadj hRecover.1 hProdDenLe fun j => hRecover.2.span (x j) (hxA j)
  obtain ⟨hEmbedding, hrange⟩ := hSpace k K (Fin n ⊕ Fin t.card) A (Sum.elim z x) hadj
  exact local_homeomorph_of_identity_jacobian z x (fun s => s.rec hzMem hxA) f g hf hg hrel
    hEmbedding.isEmbedding hrange

end ArithmeticCore.MilnorWood2.ArithmeticModel
